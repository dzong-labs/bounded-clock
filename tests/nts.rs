use std::{
    collections::{HashMap, HashSet, VecDeque},
    io::{self, Read, Write},
    net::{SocketAddr, TcpListener, UdpSocket},
    sync::Arc,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use aes_siv::{
    Aes128SivAead, KeyInit,
    aead::{Aead, Key, Nonce, Payload},
};
use bounded_clock::{Arrival, Clock, NtpClock, Peer, Servers};
use parking_lot::{Mutex, MutexGuard};
use rustls::{
    ServerConfig, ServerConnection,
    pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer},
};

mod common;
use common::{
    Answer, Hosts, START, TestResult, address, around, at_once, background, primed, reply, tcp,
    time, udp,
};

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
    stalls: usize,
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

// Past the key exchange's deadline.
const STALL: Duration = Duration::from_secs(15);

fn sent(mut bytes: Vec<u8>, before: Option<usize>) -> Vec<Arrival> {
    match before {
        Some(before) => {
            let rest = bytes.split_off(before.min(bytes.len()));
            vec![at_once(bytes), (STALL, Ok(rest))]
        }
        None if bytes.is_empty() => Vec::new(),
        None => vec![at_once(bytes)],
    }
}

struct NtsServer {
    host: &'static str,
    ke: SocketAddr,
    state: Arc<Mutex<State>>,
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

fn provider() -> rustls::crypto::CryptoProvider {
    #[cfg(feature = "aws-lc-rs")]
    {
        rustls::crypto::aws_lc_rs::default_provider()
    }
    #[cfg(not(feature = "aws-lc-rs"))]
    {
        #[allow(deprecated)]
        rustls::crypto::ring::default_provider()
    }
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

struct KeyExchange {
    connection: ServerConnection,
    state: Arc<Mutex<State>>,
    exchange: Exchange,
    ntp: SocketAddr,
    request: Vec<u8>,
    answered: bool,
    stalled: bool,
}

impl KeyExchange {
    fn receive(&mut self, mut bytes: &[u8]) -> TestResult<Vec<Arrival>> {
        while !bytes.is_empty() {
            self.connection.read_tls(&mut bytes)?;
            let plaintext = self.connection.process_new_packets()?;
            let mut read = vec![0; plaintext.plaintext_bytes_to_read()];
            self.connection.reader().read_exact(&mut read)?;
            self.request.extend(read);
        }
        let mut arrivals = Vec::new();
        if !self.answered && self.request.ends_with(&[0x80, 0, 0, 0]) {
            self.answered = true;
            let response = self.response()?;
            if self.exchange == Exchange::Stalls {
                let (start, rest) = response.split_at(10);
                self.connection.writer().write_all(start)?;
                arrivals = sent(self.output()?, None);
                self.connection.writer().write_all(rest)?;
                self.connection.send_close_notify();
                arrivals.push((STALL, Ok(self.output()?)));
                self.state.lock().stalls += 1;
                return Ok(arrivals);
            }
            self.connection.writer().write_all(&response)?;
            self.connection.send_close_notify();
        }
        let output = self.output()?;
        let stall = self.exchange == Exchange::StallsTls && !self.stalled && !output.is_empty();
        self.stalled |= stall;
        self.state.lock().stalls += usize::from(stall);
        arrivals.extend(sent(output, stall.then_some(1)));
        Ok(arrivals)
    }

    fn output(&mut self) -> TestResult<Vec<u8>> {
        let mut output = Vec::new();
        while self.connection.wants_write() {
            self.connection.write_tls(&mut output)?;
        }
        Ok(output)
    }

    fn response(&self) -> TestResult<Vec<u8>> {
        let export = |direction| {
            let context = [0, 0, 0, 15, direction];
            self.connection
                .export_keying_material([0; 32], EXPORTER, Some(&context))
        };
        let keys = (export(0)?, export(1)?);
        let cookies = (0..8)
            .map(|_| self.exchange.cookie())
            .collect::<TestResult<Vec<_>>>()?;
        {
            let mut state = self.state.lock();
            state.keys = Some(keys);
            state.issued.extend(cookies.iter().cloned());
            state.exchanges += 1;
        }
        let mut response = [
            record(0x8001, &[0, 0])?,
            record(4, &[0, 15])?,
            record(6, self.ntp.ip().to_string().as_bytes())?,
            record(7, &self.ntp.port().to_be_bytes())?,
        ]
        .concat();
        for cookie in &cookies {
            response.extend(record(5, cookie)?);
        }
        if self.exchange == Exchange::Flood {
            for _ in 0..80 {
                response.extend(record(5, &[0; 1_020])?);
            }
        }
        response.extend(record(0x8000, &[])?);
        Ok(response)
    }
}

fn connector(
    config: Arc<ServerConfig>,
    state: Arc<Mutex<State>>,
    exchange: Exchange,
    ntp: SocketAddr,
) -> impl Fn() -> io::Result<Peer> + Send + Sync + 'static {
    move || {
        let mut server = KeyExchange {
            connection: ServerConnection::new(config.clone()).map_err(io::Error::other)?,
            state: state.clone(),
            exchange,
            ntp,
            request: Vec::new(),
            answered: false,
            stalled: false,
        };
        Ok(Box::new(move |bytes: &[u8]| {
            server.receive(bytes).map_err(io::Error::other)
        }))
    }
}

fn answer(state: &Mutex<State>, exchange: Exchange, request: &[u8]) -> TestResult<Vec<Vec<u8>>> {
    let mut state = state.lock();
    state.requests += 1;
    let Some((sent, extensions)) = request.split_first_chunk::<48>() else {
        return Ok(Vec::new());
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
        return Ok(Vec::new());
    };
    let behavior = state.behaviors.pop_front().unwrap_or(Behavior::Honest);
    let placeholders = found.iter().filter(|field| field.1 == PLACEHOLDER).count();
    let before = request.get(..48 + at).unwrap_or_default();
    if !opens(to_server, body, before) || !state.issued.remove(cookie) {
        return Ok(Vec::new());
    }
    state.spent.push(cookie.to_vec());
    let header = reply(
        sent,
        match behavior {
            Behavior::Deny => Answer::Kiss(b"DENY"),
            Behavior::Nak | Behavior::NakWithoutId => Answer::Kiss(b"NTSN"),
            _ => Answer::Ahead(0),
        },
    );
    let mut datagrams = Vec::new();
    match behavior {
        Behavior::Nak => return Ok(vec![[header.to_vec(), field(UNIQUE_ID, unique)?].concat()]),
        Behavior::NakWithoutId => return Ok(vec![header.to_vec()]),
        Behavior::Stray => datagrams.push(vec![0x24; 48]),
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
    datagrams.push(packet);
    Ok(datagrams)
}

fn state(behaviors: &[Behavior]) -> Arc<Mutex<State>> {
    Arc::new(Mutex::new(State {
        behaviors: behaviors.iter().copied().collect(),
        ..State::default()
    }))
}

fn serve(host: &'static str, config: Arc<ServerConfig>, behaviors: &[Behavior]) -> NtsServer {
    serve_exchanging(host, config, behaviors, Exchange::Honest)
}

fn serve_exchanging(
    host: &'static str,
    config: Arc<ServerConfig>,
    behaviors: &[Behavior],
    exchange: Exchange,
) -> NtsServer {
    let state = state(behaviors);
    let shared = state.clone();
    let ntp = udp(move |request| {
        let datagrams = answer(&shared, exchange, request).map_err(io::Error::other)?;
        Ok(datagrams.into_iter().map(at_once).collect())
    });
    let ke = tcp(connector(config, state.clone(), exchange, ntp));
    NtsServer { host, ke, state }
}

fn listen(host: &'static str, config: Arc<ServerConfig>) -> TestResult<NtsServer> {
    let state = state(&[]);
    let socket = UdpSocket::bind("127.0.0.1:0")?;
    let ntp = socket.local_addr()?;
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let ke = listener.local_addr()?;
    let connect = connector(config, state.clone(), Exchange::Honest, ntp);
    background(move || {
        for tcp in listener.incoming() {
            let (mut tcp, mut peer) = (tcp?, connect()?);
            let mut buffer = [0; 4_096];
            while let Ok(length @ 1..) = tcp.read(&mut buffer) {
                for (_, bytes) in peer(buffer.get(..length).unwrap_or_default())? {
                    tcp.write_all(&bytes?)?;
                }
            }
        }
        Ok(())
    });
    let shared = state.clone();
    background(move || {
        let mut buffer = vec![0; usize::from(u16::MAX)];
        loop {
            let (length, client) = socket.recv_from(&mut buffer)?;
            let request = buffer.get(..length).unwrap_or_default();
            for datagram in answer(&shared, Exchange::Honest, request)? {
                socket.send_to(&datagram, client)?;
            }
        }
    });
    Ok(NtsServer { host, ke, state })
}

fn servers(nts: &[&NtsServer], certificate: &[u8]) -> TestResult<Servers> {
    let unconnectable = address();
    servers_after(nts, certificate, Some(unconnectable), None)
}

fn servers_after(
    nts: &[&NtsServer],
    certificate: &[u8],
    ke_first: Option<SocketAddr>,
    ntp_first: Option<SocketAddr>,
) -> TestResult<Servers> {
    Ok(listed(nts, certificate, ke_first, ntp_first)?.on_network(Hosts::default()))
}

fn listed(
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
        .trusting_only(certificate)?
        .resolving_with(move |name: &str| resolve(&addresses, name, ke_first, ntp_first)))
}

fn resolve(
    addresses: &HashMap<String, SocketAddr>,
    name: &str,
    ke_first: Option<SocketAddr>,
    ntp_first: Option<SocketAddr>,
) -> io::Result<Vec<SocketAddr>> {
    match addresses.get(name) {
        Some(address) => Ok(ke_first.into_iter().chain([*address]).collect()),
        None => name
            .parse()
            .map(|address| ntp_first.into_iter().chain([address]).collect())
            .map_err(|failed| io::Error::new(io::ErrorKind::InvalidInput, failed)),
    }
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

// Over real sockets, unlike the rest.
#[test]
fn a_key_exchange_gives_cookies_and_an_authenticated_sync() -> TestResult {
    let certified = certificate()?;
    let config = tls(&certified)?;
    let nts = [
        listen("a.test", config.clone())?,
        listen("b.test", config.clone())?,
        listen("c.test", config.clone())?,
        listen("d.test", config)?,
    ];
    let certificate = certified.cert.der().to_vec();
    // The default network is the host's. Real time passes on it, so this waits
    // far longer than the default second.
    let unconnectable = "127.0.0.1:0".parse()?;
    let servers = listed(&all(&nts), &certificate, Some(unconnectable), None)?
        .answering_within(Duration::from_secs(10));
    let clock = primed(servers)?;
    assert_eq!(clock.now()?, around(START));
    for server in &nts {
        let state = server.state();
        assert_eq!((state.exchanges, state.requests), (1, 1));
    }
    Ok(())
}

#[test]
fn a_cookie_is_spent_once_and_each_reply_replaces_it() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let clock = primed(servers(&all(&nts), &certificate)?)?;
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
        let clock = primed(servers(&all(&nts), &certificate)?)?;
        assert_eq!(
            clock.last_sync().unanswered,
            vec!["d.test".to_owned()],
            "{behavior:?}"
        );
        let state = nts[3].state();
        let seen = (state.exchanges, state.requests, state.spent.len());
        assert_eq!(seen, (1, 1, 1), "{behavior:?}");
    }
    Ok(())
}

#[test]
fn a_nak_exchanges_keys_again() -> TestResult {
    let (nts, certificate) = four(&[Behavior::Honest, Behavior::Nak])?;
    let clock = primed(servers(&all(&nts), &certificate)?)?;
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
    let clock = primed(servers(&all(&nts), &certificate)?)?;
    clock.resync()?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    clock.resync()?;
    assert!(clock.last_sync().unanswered.is_empty());
    assert_eq!(nts[3].state().exchanges, 1);
    Ok(())
}

#[test]
fn a_stray_packet_before_the_reply_is_skipped() -> TestResult {
    let (nts, certificate) = four(&[Behavior::Stray])?;
    let clock = primed(servers(&all(&nts), &certificate)?)?;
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
        serve("a.test", config.clone(), &[]),
        serve("b.test", config.clone(), &[]),
        serve("c.test", config.clone(), &[]),
        serve_exchanging("d.test", config, fourth, exchange),
    ];
    Ok((servers, certified.cert.der().to_vec()))
}

fn a_key_exchange_goes_unanswered(
    exchange: Exchange,
    keys_issued: usize,
    stalls: usize,
) -> TestResult {
    let (nts, certificate) = four_exchanging(&[], exchange)?;
    let clock = primed(servers(&all(&nts), &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    let state = nts[3].state();
    let seen = (state.exchanges, state.stalls, state.requests);
    assert_eq!(seen, (keys_issued, stalls, 0));
    Ok(())
}

#[test]
fn a_key_exchange_that_stalls_gives_up_at_its_deadline() -> TestResult {
    a_key_exchange_goes_unanswered(Exchange::Stalls, 1, 1)
}

#[test]
fn a_key_exchange_that_stalls_its_tls_handshake_gives_up_at_its_deadline() -> TestResult {
    a_key_exchange_goes_unanswered(Exchange::StallsTls, 0, 1)
}

#[test]
fn a_key_exchange_that_floods_is_refused() -> TestResult {
    a_key_exchange_goes_unanswered(Exchange::Flood, 1, 0)
}

#[test]
fn a_reply_refilling_large_cookies_is_heard() -> TestResult {
    let (nts, certificate) = four_exchanging(&[Behavior::Tamper], Exchange::LargeCookies)?;
    let clock = primed(servers(&all(&nts), &certificate)?)?;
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
    let clock = NtpClock::prime(Servers::nts(hosts)?)?;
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
    let time = time();
    let clock = NtpClock::prime_with(servers(&all(&nts), &certificate)?, time.clone())?;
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
    let [a, b, c, _] = &nts;
    let missing = NtsServer {
        host: "d.test",
        ke: address(),
        state: Arc::default(),
    };
    let clock = primed(servers(&[a, b, c, &missing], &certificate)?)?;
    assert_eq!(clock.last_sync().unanswered, vec!["d.test".to_owned()]);
    let untrusted = certificate_of_another_authority()?;
    let refused = primed(servers(&[a, b, c], &untrusted)?)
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
    let blackhole = tcp(|| Err(io::ErrorKind::TimedOut.into()));
    let servers = servers_after(&all(&nts), &certificate, Some(blackhole), None)?;
    let clock = primed(servers)?;
    assert!(clock.last_sync().unanswered.is_empty());
    Ok(())
}

#[test]
fn each_address_gets_a_request_and_cookie_of_its_own() -> TestResult {
    let (nts, certificate) = four(&[])?;
    let received = Arc::new(Mutex::new(Vec::new()));
    let holding = received.clone();
    let hole = udp(move |request| {
        holding.lock().push(request.to_vec());
        Ok(Vec::new())
    });
    let servers = servers_after(&all(&nts), &certificate, None, Some(hole))?;
    let clock = primed(servers)?;
    assert!(clock.last_sync().unanswered.is_empty());
    let spent: HashSet<Vec<u8>> = nts
        .iter()
        .flat_map(|server| server.state().spent.clone())
        .collect();
    let received = received.lock();
    for packet in received.iter() {
        let (_, _, cookie) = *fields(packet.get(48..).ok_or("a short request")?)
            .iter()
            .find(|(_, kind, _)| *kind == COOKIE)
            .ok_or("a request without a cookie")?;
        assert!(!spent.contains(cookie), "a cookie went to two addresses");
    }
    assert_eq!(received.len(), 4);
    Ok(())
}
