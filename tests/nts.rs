use std::{
    collections::{HashMap, HashSet, VecDeque},
    io::{self, Read, Write},
    net::{SocketAddr, TcpListener, UdpSocket},
    sync::{Arc, mpsc},
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use aes_siv::{
    Aes128SivAead, KeyInit,
    aead::{Aead, Key, Nonce, Payload},
};
use bounded_clock::Clock;
use bounded_clock::{ManualTime, NtpClock, Servers};
use parking_lot::{Mutex, MutexGuard};
use rustls::{
    ServerConfig, ServerConnection, StreamOwned,
    pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer},
};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

fn background(run: impl FnOnce() -> TestResult + Send + 'static) {
    thread::spawn(move || {
        if let Err(failed) = run() {
            eprintln!("a test server stopped: {failed}");
        }
    });
}

const PRECISION: u8 = (-20i8).to_be_bytes()[0];

const EXPORTER: &[u8] = b"EXPORTER-network-time-security";
const UNIQUE_ID: u16 = 0x0104;
const COOKIE: u16 = 0x0204;
const PLACEHOLDER: u16 = 0x0304;
const AUTHENTICATOR: u16 = 0x0404;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Behavior {
    Honest,
    Tamper,
    WrongKey,
    Nak,
    NakWithoutId,
    Stray,
    Deny,
}

#[derive(Default)]
struct State {
    keys: Option<([u8; 32], [u8; 32])>,
    issued: HashSet<Vec<u8>>,
    spent: Vec<Vec<u8>>,
    exchanges: usize,
    requests: usize,
    behaviors: VecDeque<Behavior>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Exchange {
    Honest,
    Stalls,
    StallsTls,
    Flood,
    LargeCookies,
}

impl Exchange {
    fn cookie(self) -> TestResult<Vec<u8>> {
        Ok(match self {
            Self::LargeCookies => random::<1_000>()?.to_vec(),
            _ => random::<64>()?.to_vec(),
        })
    }
}

fn stall(until: &mpsc::Receiver<()>) {
    let _ = until.recv_timeout(Duration::from_secs(15));
}

struct Stalling<'s> {
    socket: std::net::TcpStream,
    stall: Option<&'s mpsc::Receiver<()>>,
    wrote: bool,
}

impl Read for Stalling<'_> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.socket.read(buffer)
    }
}

impl Write for Stalling<'_> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        match self.stall {
            Some(until) if self.wrote => {
                stall(until);
                self.stall = None;
            }
            Some(_) => {
                self.wrote = true;
                return self.socket.write(buffer.get(..1).unwrap_or(buffer));
            }
            None => {}
        }
        self.socket.write(buffer)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.socket.flush()
    }
}

struct NtsServer {
    host: &'static str,
    ke: SocketAddr,
    state: Arc<Mutex<State>>,
    _stalled: mpsc::Sender<()>,
}

impl NtsServer {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock()
    }
}

fn cipher(key: [u8; 32]) -> Aes128SivAead {
    Aes128SivAead::new(&Key::<Aes128SivAead>::from(key))
}

fn random<const N: usize>() -> TestResult<[u8; N]> {
    let mut bytes = [0; N];
    getrandom::fill(&mut bytes)?;
    Ok(bytes)
}

fn field(kind: u16, body: &[u8]) -> TestResult<Vec<u8>> {
    let padded = body.len().next_multiple_of(4);
    let mut field = kind.to_be_bytes().to_vec();
    field.extend_from_slice(&u16::try_from(4 + padded)?.to_be_bytes());
    field.extend_from_slice(body);
    field.resize(4 + padded, 0);
    Ok(field)
}

fn fields(bytes: &[u8]) -> Vec<(usize, u16, &[u8])> {
    let mut fields = Vec::new();
    let mut at = 0;
    while let Some(&[kind_high, kind_low, high, low]) =
        bytes.get(at..).and_then(<[u8]>::first_chunk)
    {
        let length = usize::from(u16::from_be_bytes([high, low]));
        let Some(body) = bytes.get(at + 4..at + length) else {
            break;
        };
        fields.push((at, u16::from_be_bytes([kind_high, kind_low]), body));
        at += length;
    }
    fields
}

fn seal(key: [u8; 32], before: &[u8], plaintext: &[u8]) -> TestResult<Vec<u8>> {
    let nonce: [u8; 16] = random()?;
    let sealed = cipher(key)
        .encrypt(
            &Nonce::<Aes128SivAead>::from(nonce),
            Payload {
                msg: plaintext,
                aad: before,
            },
        )
        .map_err(|_| "sealing failed")?;
    let mut body = 16u16.to_be_bytes().to_vec();
    body.extend_from_slice(&u16::try_from(sealed.len())?.to_be_bytes());
    body.extend_from_slice(&nonce);
    body.extend_from_slice(&sealed);
    field(AUTHENTICATOR, &body)
}

fn opens(key: [u8; 32], body: &[u8], before: &[u8]) -> bool {
    let opened = || {
        let &[_, _, high, low] = body.first_chunk()?;
        let sealed_length = usize::from(u16::from_be_bytes([high, low]));
        let nonce = Nonce::<Aes128SivAead>::try_from(body.get(4..20)?).ok()?;
        let payload = Payload {
            msg: body.get(20..20 + sealed_length)?,
            aad: before,
        };
        cipher(key).decrypt(&nonce, payload).ok()
    };
    opened().is_some()
}

fn record(kind: u16, body: &[u8]) -> TestResult<Vec<u8>> {
    let mut record = kind.to_be_bytes().to_vec();
    record.extend_from_slice(&u16::try_from(body.len())?.to_be_bytes());
    record.extend_from_slice(body);
    Ok(record)
}

fn certificate() -> TestResult<rcgen::CertifiedKey<rcgen::KeyPair>> {
    let hosts = ["a.test", "b.test", "c.test", "d.test"].map(str::to_owned);
    Ok(rcgen::generate_simple_self_signed(hosts.to_vec())?)
}

#[cfg(feature = "aws-lc-rs")]
fn provider() -> rustls::crypto::CryptoProvider {
    rustls::crypto::aws_lc_rs::default_provider()
}

#[cfg(all(feature = "ring", not(feature = "aws-lc-rs")))]
fn provider() -> rustls::crypto::CryptoProvider {
    #[allow(deprecated)]
    rustls::crypto::ring::default_provider()
}

fn tls(certified: &rcgen::CertifiedKey<rcgen::KeyPair>) -> TestResult<Arc<ServerConfig>> {
    let provider = Arc::new(provider());
    let key = PrivatePkcs8KeyDer::from(certified.signing_key.serialize_der());
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])?
        .with_no_client_auth()
        .with_single_cert(
            vec![certified.cert.der().clone()],
            PrivateKeyDer::Pkcs8(key),
        )?;
    config.alpn_protocols = vec![b"ntske/1".to_vec()];
    Ok(Arc::new(config))
}

fn serve(
    host: &'static str,
    config: Arc<ServerConfig>,
    behaviors: &[Behavior],
) -> TestResult<NtsServer> {
    serve_exchanging(host, config, behaviors, Exchange::Honest)
}

fn serve_exchanging(
    host: &'static str,
    config: Arc<ServerConfig>,
    behaviors: &[Behavior],
    exchange: Exchange,
) -> TestResult<NtsServer> {
    let state = Arc::new(Mutex::new(State {
        behaviors: behaviors.iter().copied().collect(),
        ..State::default()
    }));
    let ntp = UdpSocket::bind("127.0.0.1:0")?;
    let ntp_port = ntp.local_addr()?.port();
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let ke = listener.local_addr()?;
    let shared = state.clone();
    let (stalled, until) = mpsc::channel();
    background(move || {
        for tcp in listener.incoming() {
            let connection = ServerConnection::new(config.clone())?;
            let mut stream = StreamOwned::new(
                connection,
                Stalling {
                    socket: tcp?,
                    stall: (exchange == Exchange::StallsTls).then_some(&until),
                    wrote: false,
                },
            );
            let mut request = Vec::new();
            let mut byte = [0];
            while !request.ends_with(&[0x80, 0, 0, 0]) && stream.read_exact(&mut byte).is_ok() {
                request.push(byte[0]);
            }
            if !request.ends_with(&[0x80, 0, 0, 0]) {
                continue;
            }
            let export = |direction| {
                let context = [0, 0, 0, 15, direction];
                stream
                    .conn
                    .export_keying_material([0; 32], EXPORTER, Some(&context))
            };
            let keys = (export(0)?, export(1)?);
            let cookies = (0..8)
                .map(|_| exchange.cookie())
                .collect::<TestResult<Vec<_>>>()?;
            {
                let mut state = shared.lock();
                state.keys = Some(keys);
                state.issued.extend(cookies.iter().cloned());
                state.exchanges += 1;
            }
            let mut response = [
                record(0x8001, &[0, 0])?,
                record(4, &[0, 15])?,
                record(6, b"127.0.0.1")?,
                record(7, &ntp_port.to_be_bytes())?,
            ]
            .concat();
            for cookie in &cookies {
                response.extend(record(5, cookie)?);
            }
            if exchange == Exchange::Flood {
                for _ in 0..80 {
                    response.extend(record(5, &[0; 1_020])?);
                }
            }
            response.extend(record(0x8000, &[])?);
            if exchange == Exchange::Stalls {
                let (start, rest) = response.split_at(10);
                let _ = stream.write_all(start).and_then(|()| stream.flush());
                stall(&until);
                response = rest.to_vec();
            }
            let _ = stream.write_all(&response);
            stream.conn.send_close_notify();
            let _ = stream.flush();
        }
        Ok(())
    });
    let shared = state.clone();
    background(move || {
        let mut buffer = vec![0; usize::from(u16::MAX)];
        loop {
            let (length, client) = ntp.recv_from(&mut buffer)?;
            let mut state = shared.lock();
            state.requests += 1;
            let Some(request) = buffer.get(..length) else {
                continue;
            };
            let Some((sent, extensions)) = request.split_first_chunk::<48>() else {
                continue;
            };
            let found = fields(extensions);
            let find = |kind| found.iter().find(|field| field.1 == kind).copied();
            let (
                Some((to_server, to_client)),
                Some((_, _, unique)),
                Some((_, _, cookie)),
                Some((at, _, body)),
            ) = (
                state.keys,
                find(UNIQUE_ID),
                find(COOKIE),
                find(AUTHENTICATOR),
            )
            else {
                continue;
            };
            let behavior = state.behaviors.pop_front().unwrap_or(Behavior::Honest);
            let placeholders = found.iter().filter(|field| field.1 == PLACEHOLDER).count();
            let before = request.get(..48 + at).unwrap_or_default();
            if !opens(to_server, body, before) || !state.issued.remove(cookie) {
                continue;
            }
            state.spent.push(cookie.to_vec());
            let origin = &sent[40..48];
            let mut header = [0; 48];
            header[0] = 0x24;
            header[1] = 2;
            header[3] = PRECISION;
            header[8..12].copy_from_slice(&655u32.to_be_bytes());
            header[24..32].copy_from_slice(origin);
            header[32..40].copy_from_slice(origin);
            header[40..48].copy_from_slice(origin);
            if matches!(
                behavior,
                Behavior::Nak | Behavior::NakWithoutId | Behavior::Deny
            ) {
                header[0] = 0xe4;
                header[1] = 0;
                let code = if behavior == Behavior::Deny {
                    b"DENY"
                } else {
                    b"NTSN"
                };
                header[12..16].copy_from_slice(code);
            }
            match behavior {
                Behavior::Nak => {
                    let nak = [header.to_vec(), field(UNIQUE_ID, unique)?].concat();
                    ntp.send_to(&nak, client)?;
                    continue;
                }
                Behavior::NakWithoutId => {
                    ntp.send_to(&header, client)?;
                    continue;
                }
                Behavior::Stray => {
                    ntp.send_to(&[0x24; 48], client)?;
                }
                _ => {}
            }
            let mut packet = header.to_vec();
            packet.extend(field(UNIQUE_ID, unique)?);
            let mut plaintext = Vec::new();
            for _ in 0..=placeholders {
                let cookie = exchange.cookie()?;
                plaintext.extend(field(COOKIE, &cookie)?);
                state.issued.insert(cookie);
            }
            let key = if behavior == Behavior::WrongKey {
                to_server
            } else {
                to_client
            };
            let sealed = seal(key, &packet, &plaintext)?;
            packet.extend(sealed);
            if behavior == Behavior::Tamper
                && let Some(byte) = packet.get_mut(44)
            {
                *byte ^= 1;
            }
            ntp.send_to(&packet, client)?;
        }
    });
    Ok(NtsServer {
        host,
        ke,
        state,
        _stalled: stalled,
    })
}

fn servers(nts: &[&NtsServer], certificate: &[u8]) -> TestResult<Servers> {
    let unconnectable = "127.0.0.1:0".parse()?;
    servers_after(nts, certificate, Some(unconnectable), None)
}

fn servers_after(
    nts: &[&NtsServer],
    certificate: &[u8],
    ke_first: Option<SocketAddr>,
    ntp_first: Option<SocketAddr>,
) -> TestResult<Servers> {
    let addresses: HashMap<String, SocketAddr> = nts
        .iter()
        .map(|server| (format!("{}:4460", server.host), server.ke))
        .collect();
    let hosts: Vec<_> = nts.iter().map(|server| server.host).collect();
    Ok(Servers::nts(hosts)?
        .answering_within(Duration::from_secs(4))
        .trusting_only(certificate)?
        .resolving_with(move |name: &str| match addresses.get(name) {
            Some(address) => Ok(ke_first.into_iter().chain([*address]).collect()),
            None => name
                .parse()
                .map(|address| ntp_first.into_iter().chain([address]).collect())
                .map_err(|failed| io::Error::new(io::ErrorKind::InvalidInput, failed)),
        }))
}

fn wall() -> TestResult<u64> {
    let since = SystemTime::now().duration_since(UNIX_EPOCH)?;
    Ok(u64::try_from(since.as_nanos())?)
}

fn four(fourth: &[Behavior]) -> TestResult<([NtsServer; 4], Vec<u8>)> {
    four_exchanging(fourth, Exchange::Honest)
}

fn all(nts: &[NtsServer]) -> Vec<&NtsServer> {
    nts.iter().collect()
}

#[test]
fn a_key_exchange_gives_cookies_and_an_authenticated_sync() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    let (before, now, after) = (wall()?, clock.now()?, wall()?);
    assert!(now.earliest.0 <= after && before <= now.latest.0);
    for server in &nts {
        let state = server.state();
        assert_eq!((state.exchanges, state.requests), (1, 1));
    }
    Ok(())
}

#[test]
fn a_cookie_is_spent_once_and_each_reply_replaces_it() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    for _ in 0..9 {
        clock.resync()?;
    }
    for server in &nts {
        let state = server.state();
        assert_eq!(state.exchanges, 1);
        let spent: HashSet<_> = state.spent.iter().collect();
        assert_eq!(spent.len(), 10);
    }
    Ok(())
}

#[test]
fn an_altered_or_wrongly_sealed_reply_is_refused() -> TestResult {
    for behavior in [Behavior::Tamper, Behavior::WrongKey] {
        let (nts, certificate) = four(&[behavior])?;
        let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
        assert_eq!(
            clock.last_sync().unanswered,
            vec!["d.test".to_owned()],
            "{behavior:?}"
        );
    }
    Ok(())
}

#[test]
fn a_nak_exchanges_keys_again() -> TestResult {
    let (nts, certificate) = four(&[Behavior::Honest, Behavior::Nak])?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    clock.resync()?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    clock.resync()?;
    assert!(clock.last_sync().unanswered.is_empty());
    assert_eq!(nts[3].state().exchanges, 2);
    Ok(())
}

#[test]
fn a_nak_without_our_identifier_is_ignored() -> TestResult {
    let (nts, certificate) = four(&[Behavior::Honest, Behavior::NakWithoutId])?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    clock.resync()?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    clock.resync()?;
    assert_eq!(nts[3].state().exchanges, 1);
    Ok(())
}

#[test]
fn a_stray_packet_before_the_reply_is_skipped() -> TestResult {
    let (nts, certificate) = four(&[Behavior::Stray])?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    assert!(clock.last_sync().unanswered.is_empty());
    Ok(())
}

fn four_exchanging(
    fourth: &[Behavior],
    exchange: Exchange,
) -> TestResult<([NtsServer; 4], Vec<u8>)> {
    let certified = certificate()?;
    let config = tls(&certified)?;
    let servers = [
        serve("a.test", config.clone(), &[])?,
        serve("b.test", config.clone(), &[])?,
        serve("c.test", config.clone(), &[])?,
        serve_exchanging("d.test", config, fourth, exchange)?,
    ];
    Ok((servers, certified.cert.der().to_vec()))
}

#[test]
fn a_key_exchange_that_stalls_gives_up_at_its_deadline() -> TestResult {
    let (nts, certificate) = four_exchanging(&[], Exchange::Stalls)?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    Ok(())
}

#[test]
fn a_key_exchange_that_stalls_its_tls_handshake_gives_up_at_its_deadline() -> TestResult {
    let (nts, certificate) = four_exchanging(&[], Exchange::StallsTls)?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    Ok(())
}

#[test]
fn a_key_exchange_that_floods_is_refused() -> TestResult {
    let (nts, certificate) = four_exchanging(&[], Exchange::Flood)?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    Ok(())
}

#[test]
fn a_reply_refilling_large_cookies_is_heard() -> TestResult {
    let (nts, certificate) = four_exchanging(&[Behavior::Tamper], Exchange::LargeCookies)?;
    let clock = NtpClock::sync(servers(&all(&nts), &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    clock.resync()?;
    assert!(clock.last_sync().unanswered.is_empty());
    assert_eq!(nts[3].state().exchanges, 1);
    Ok(())
}

#[test]
#[ignore = "needs the internet"]
fn public_nts_servers_sync() -> TestResult {
    let hosts = [
        "time.cloudflare.com",
        "nts.netnod.se",
        "ptbtime1.ptb.de",
        "nts.time.nl",
    ];
    let clock = NtpClock::sync(Servers::nts(hosts)?)?;
    let report = clock.last_sync();
    let now = clock.now()?;
    println!("{report:?}");
    println!("bound: {} ms", now.width() / 2_000_000);
    let (before, after) = (wall()? - 2_000_000_000, wall()? + 2_000_000_000);
    assert!(now.earliest.0 <= after && before <= now.latest.0);
    clock.resync()?;
    println!("{:?}", clock.last_sync());
    Ok(())
}

#[test]
fn an_authenticated_deny_is_honored_for_good() -> TestResult {
    let (nts, certificate) = four(&[Behavior::Honest, Behavior::Deny])?;
    let time = Arc::new(ManualTime::new(wall()?));
    let clock = NtpClock::sync_with(servers(&all(&nts), &certificate)?, time.clone())?;
    clock.resync()?;
    let report = clock.last_sync();
    assert_eq!(report.kissed, vec![("d.test".to_owned(), *b"DENY")]);
    time.advance(Duration::from_secs(100_000));
    clock.resync()?;
    assert_eq!(nts[3].state().requests, 2);
    assert_eq!(clock.last_sync().denied, vec!["d.test".to_owned()]);
    assert!(clock.last_sync().overridden.is_empty());
    Ok(())
}

#[test]
fn a_failed_key_exchange_leaves_the_server_unanswered() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let gone = TcpListener::bind("127.0.0.1:0")?;
    let address = gone.local_addr()?;
    drop(gone);
    let [a, b, c, _] = &nts;
    let missing = NtsServer {
        host: "d.test",
        ke: address,
        state: Arc::default(),
        _stalled: mpsc::channel().0,
    };
    let clock = NtpClock::sync(servers(&[a, b, c, &missing], &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    let untrusted = certificate_of_another_authority()?;
    let refused = NtpClock::sync(servers(&[a, b, c], &untrusted)?)
        .err()
        .ok_or("a server with an untrusted certificate synced")?;
    assert!(refused.to_string().contains("certificate"), "{refused}");
    Ok(())
}

fn certificate_of_another_authority() -> TestResult<Vec<u8>> {
    Ok(certificate()?.cert.der().to_vec())
}

#[test]
fn an_address_that_drops_packets_gives_the_next_its_share_of_the_deadline() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let blackhole: SocketAddr = "192.0.2.1:4460".parse()?;
    let servers = servers_after(&all(&nts), &certificate, Some(blackhole), None)?;
    let clock = NtpClock::sync(servers)?;
    assert!(clock.last_sync().unanswered.is_empty());
    Ok(())
}

#[test]
fn each_address_gets_a_request_and_cookie_of_its_own() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let silent = UdpSocket::bind("127.0.0.1:0")?;
    silent.set_nonblocking(true)?;
    let hole = silent.local_addr()?;
    let servers = servers_after(&all(&nts), &certificate, None, Some(hole))?;
    let clock = NtpClock::sync(servers)?;
    assert!(clock.last_sync().unanswered.is_empty());
    let spent: HashSet<Vec<u8>> = nts
        .iter()
        .flat_map(|server| server.state().spent.clone())
        .collect();
    let mut dropped = 0;
    let mut packet = [0; 1_024];
    while let Ok(length) = silent.recv(&mut packet) {
        let (_, _, cookie) = *fields(packet.get(48..length).ok_or("a short request")?)
            .iter()
            .find(|(_, kind, _)| *kind == COOKIE)
            .ok_or("a request without a cookie")?;
        assert!(!spent.contains(cookie), "a cookie went to two addresses");
        dropped += 1;
    }
    assert_eq!(dropped, 4);
    Ok(())
}
