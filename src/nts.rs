use std::{
    io::{self, Read, Write},
    net::{SocketAddr, TcpStream},
    sync::Arc,
    time::{Duration, Instant},
};

use aes_siv::{
    Aes128SivAead, KeyInit,
    aead::{Aead, Key, Nonce, Payload},
};
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned, pki_types::ServerName};

use crate::{
    ClockError, NtsError,
    ntp::{PACKET, share},
    servers::Lookups,
};

pub(crate) const KE_PORT: u16 = 4460;
pub(crate) const KE_DEADLINE: Duration = Duration::from_secs(5);

const KE_LIMIT: usize = 64 * 1024;
const ALPN: &[u8] = b"ntske/1";
const EXPORTER: &[u8] = b"EXPORTER-network-time-security";

const NTPV4: u16 = 0;
const AES_SIV: u16 = 15;

const END: u16 = 0;
const NEXT_PROTOCOL: u16 = 1;
const ERROR: u16 = 2;
const WARNING: u16 = 3;
const AEAD: u16 = 4;
const NEW_COOKIE: u16 = 5;
const SERVER: u16 = 6;
const PORT: u16 = 7;
const CRITICAL: u16 = 0x8000;

pub(crate) const UNIQUE_ID: u16 = 0x0104;
pub(crate) const COOKIE: u16 = 0x0204;
pub(crate) const PLACEHOLDER: u16 = 0x0304;
pub(crate) const AUTHENTICATOR: u16 = 0x0404;

const COOKIES: usize = 8;
const MOST_COOKIE_FIELD: usize = 1_024;

pub(crate) fn tls(roots: RootCertStore) -> Result<Arc<ClientConfig>, NtsError> {
    let provider = Arc::new(provider());
    let mut config = ClientConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])?
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.alpn_protocols = vec![ALPN.to_vec()];
    Ok(Arc::new(config))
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

#[cfg(not(any(feature = "aws-lc-rs", feature = "ring")))]
compile_error!(
    "bounded-clock needs a crypto provider: enable the `aws-lc-rs` or the `ring` feature"
);

pub(crate) fn public_roots() -> RootCertStore {
    RootCertStore {
        roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
    }
}

pub(crate) struct Association {
    c2s: Aes128SivAead,
    s2c: Aes128SivAead,
    pub(crate) cookies: Vec<Cookie>,
    pub(crate) server: String,
}

impl std::fmt::Debug for Association {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Association")
            .field("cookies", &self.cookies.len())
            .field("server", &self.server)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Cookie {
    pub(crate) bytes: Vec<u8>,
    length: u16,
}

impl Cookie {
    pub(crate) fn new(bytes: Vec<u8>) -> Option<Self> {
        let length =
            length(bytes.len()).filter(|&length| usize::from(length) <= MOST_COOKIE_FIELD)?;
        Some(Self { bytes, length })
    }
}

fn record<const N: usize>(kind: u16, body: &[u8; N]) -> Vec<u8> {
    let length = const {
        assert!(N <= u16::MAX as usize, "a record body fits 64 KiB");
        N as u16
    };
    let mut record = Vec::with_capacity(4 + N);
    record.extend_from_slice(&kind.to_be_bytes());
    record.extend_from_slice(&length.to_be_bytes());
    record.extend_from_slice(body);
    record
}

pub(crate) fn ke_request() -> Vec<u8> {
    [
        record(CRITICAL | NEXT_PROTOCOL, &NTPV4.to_be_bytes()),
        record(AEAD, &AES_SIV.to_be_bytes()),
        record(CRITICAL | END, &[]),
    ]
    .concat()
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Negotiated {
    pub(crate) cookies: Vec<Cookie>,
    pub(crate) server: Option<String>,
    pub(crate) port: Option<u16>,
}

pub(crate) fn ke_response(stream: &mut impl Read) -> Result<Negotiated, ClockError> {
    let mut negotiated = Negotiated::default();
    let (mut protocol, mut aead, mut oversized) = (false, false, false);
    let mut read = 0;
    loop {
        let mut header = [0; 4];
        stream.read_exact(&mut header)?;
        let kind = u16::from_be_bytes([header[0], header[1]]);
        let mut body = vec![0; usize::from(u16::from_be_bytes([header[2], header[3]]))];
        read += header.len() + body.len();
        if read > KE_LIMIT {
            return Err(NtsError::ResponseTooLong.into());
        }
        stream.read_exact(&mut body)?;
        let pairs = || {
            body.as_chunks::<2>()
                .0
                .iter()
                .map(|pair| u16::from_be_bytes(*pair))
        };
        match kind & !CRITICAL {
            END => break,
            NEXT_PROTOCOL => protocol = pairs().eq([NTPV4]),
            AEAD => aead = pairs().eq([AES_SIV]),
            ERROR => {
                let code = pairs().next();
                return Err(NtsError::Refused { code }.into());
            }
            NEW_COOKIE => {
                if negotiated.cookies.len() < COOKIES {
                    match Cookie::new(body) {
                        Some(cookie) => negotiated.cookies.push(cookie),
                        None => oversized = true,
                    }
                }
            }
            SERVER => {
                let host = String::from_utf8(body).map_err(|_| NtsError::ServerName)?;
                negotiated.server = Some(host);
            }
            PORT => negotiated.port = pairs().next(),
            WARNING => {}
            other if kind & CRITICAL != 0 => return Err(NtsError::UnknownCritical(other).into()),
            _ => {}
        }
    }
    if !protocol || !aead {
        return Err(NtsError::Disagreed.into());
    }
    if negotiated.cookies.is_empty() {
        return Err(if oversized {
            NtsError::CookiesTooLarge
        } else {
            NtsError::NoCookies
        }
        .into());
    }
    Ok(negotiated)
}

#[derive(Clone, Copy)]
pub(crate) enum Direction {
    ToServer = 0,
    ToClient = 1,
}

pub(crate) fn exported(
    export: impl FnOnce(&mut [u8], &[u8], &[u8]) -> Result<(), rustls::Error>,
    direction: Direction,
) -> Result<Aes128SivAead, ClockError> {
    let [protocol_high, protocol_low] = NTPV4.to_be_bytes();
    let [aead_high, aead_low] = AES_SIV.to_be_bytes();
    let context = [
        protocol_high,
        protocol_low,
        aead_high,
        aead_low,
        direction as u8,
    ];
    let mut key = Key::<Aes128SivAead>::default();
    export(key.as_mut_slice(), EXPORTER, &context).map_err(NtsError::Tls)?;
    Ok(Aes128SivAead::new(&key))
}

trait Timeouts: Read + Write {
    fn set_timeouts(&self, timeout: Duration) -> io::Result<()>;
}

impl Timeouts for TcpStream {
    fn set_timeouts(&self, timeout: Duration) -> io::Result<()> {
        self.set_read_timeout(Some(timeout))?;
        self.set_write_timeout(Some(timeout))
    }
}

struct Deadline<S, N> {
    socket: S,
    until: Instant,
    now: N,
}

impl<S: Timeouts, N: Fn() -> Instant> Deadline<S, N> {
    fn remaining(&self) -> io::Result<()> {
        let left = self.until.saturating_duration_since((self.now)());
        if left.is_zero() {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "the key exchange took too long",
            ));
        }
        self.socket.set_timeouts(left)
    }
}

impl<S: Timeouts, N: Fn() -> Instant> Read for Deadline<S, N> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.remaining()?;
        self.socket.read(buffer)
    }
}

impl<S: Timeouts, N: Fn() -> Instant> Write for Deadline<S, N> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        self.remaining()?;
        self.socket.write(buffer)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.remaining()?;
        self.socket.flush()
    }
}

fn connect(addresses: &[SocketAddr], deadline: Instant) -> Result<TcpStream, ClockError> {
    first(
        addresses,
        deadline,
        Instant::now,
        TcpStream::connect_timeout,
    )
}

fn first<T>(
    addresses: &[SocketAddr],
    deadline: Instant,
    now: impl Fn() -> Instant,
    mut attempt: impl FnMut(&SocketAddr, Duration) -> io::Result<T>,
) -> Result<T, ClockError> {
    let mut failed = ClockError::NoServers;
    for (at, address) in addresses.iter().enumerate() {
        let left = deadline.saturating_duration_since(now());
        if left.is_zero() {
            break;
        }
        match attempt(address, share(left, addresses.len() - at)) {
            Ok(connected) => return Ok(connected),
            Err(error) => failed = error.into(),
        }
    }
    Err(failed)
}

pub(crate) fn exchange(
    host: &str,
    lookups: &Lookups,
    tls: &Arc<ClientConfig>,
) -> Result<Association, ClockError> {
    let name =
        ServerName::try_from(host.to_owned()).map_err(|_| NtsError::HostName(host.to_owned()))?;
    let deadline = Instant::now() + KE_DEADLINE;
    let addresses = lookups.resolve_by(&format!("{host}:{KE_PORT}"), deadline)?;
    let socket = connect(&addresses, deadline)?;
    let connection = ClientConnection::new(tls.clone(), name).map_err(NtsError::Tls)?;
    let timed = Deadline {
        socket,
        until: deadline,
        now: Instant::now,
    };
    let mut stream = StreamOwned::new(connection, timed);
    let negotiated = negotiate(&mut stream).map_err(tls_failure)?;
    let export = |direction| {
        exported(
            |key, label, context| {
                stream
                    .conn
                    .export_keying_material(key, label, Some(context))
                    .map(|_| ())
            },
            direction,
        )
    };
    let (c2s, s2c) = (export(Direction::ToServer)?, export(Direction::ToClient)?);
    let server = negotiated.server.unwrap_or_else(|| host.to_owned());
    let port = negotiated.port.unwrap_or(123);
    Ok(Association {
        c2s,
        s2c,
        cookies: negotiated.cookies,
        server: format!("{server}:{port}"),
    })
}

fn negotiate(stream: &mut (impl Read + Write)) -> Result<Negotiated, ClockError> {
    stream.write_all(&ke_request())?;
    stream.flush()?;
    ke_response(stream)
}

fn tls_failure(failed: ClockError) -> ClockError {
    if let ClockError::Io(io) = &failed
        && let Some(tls) = io
            .get_ref()
            .and_then(|inner| inner.downcast_ref::<rustls::Error>())
    {
        return NtsError::Tls(tls.clone()).into();
    }
    failed
}

fn length(body: usize) -> Option<u16> {
    u16::try_from(body.checked_next_multiple_of(4)?.checked_add(4)?).ok()
}

pub(crate) fn field(kind: u16, body: &[u8]) -> Option<Vec<u8>> {
    Some(encode(kind, length(body.len())?, body))
}

fn encode(kind: u16, length: u16, body: &[u8]) -> Vec<u8> {
    let mut field = Vec::with_capacity(usize::from(length));
    field.extend_from_slice(&kind.to_be_bytes());
    field.extend_from_slice(&length.to_be_bytes());
    field.extend_from_slice(body);
    field.resize(usize::from(length), 0);
    field
}

pub(crate) fn fields(bytes: &[u8]) -> Option<Vec<(usize, u16, &[u8])>> {
    let mut fields = Vec::new();
    let mut rest = bytes;
    while let Some(header) = rest.first_chunk::<4>() {
        let kind = u16::from_be_bytes([header[0], header[1]]);
        let length = usize::from(u16::from_be_bytes([header[2], header[3]]));
        if length < 4 || length % 4 != 0 {
            return None;
        }
        let (field, after) = rest.split_at_checked(length)?;
        fields.push((bytes.len() - rest.len(), kind, field.get(4..)?));
        rest = after;
    }
    rest.is_empty().then_some(fields)
}

pub(crate) fn authenticator(
    cipher: &Aes128SivAead,
    nonce: [u8; 16],
    before: &[u8],
    plaintext: &[u8],
) -> Result<Vec<u8>, NtsError> {
    let sealed = cipher
        .encrypt(
            &Nonce::<Aes128SivAead>::from(nonce),
            Payload {
                msg: plaintext,
                aad: before,
            },
        )
        .map_err(|_| NtsError::Seal)?;
    let sealed_length = u16::try_from(sealed.len()).map_err(|_| NtsError::Seal)?;
    let mut body = Vec::new();
    body.extend_from_slice(&16u16.to_be_bytes());
    body.extend_from_slice(&sealed_length.to_be_bytes());
    body.extend_from_slice(&nonce);
    body.extend_from_slice(&sealed);
    field(AUTHENTICATOR, &body).ok_or(NtsError::Seal)
}

pub(crate) fn open(cipher: &Aes128SivAead, body: &[u8], before: &[u8]) -> Option<Vec<u8>> {
    let nonce_length = usize::from(u16::from_be_bytes([*body.first()?, *body.get(1)?]));
    let sealed_length = usize::from(u16::from_be_bytes([*body.get(2)?, *body.get(3)?]));
    let nonce = body.get(4..4 + nonce_length)?;
    let sealed_at = 4 + nonce_length.next_multiple_of(4);
    let sealed = body.get(sealed_at..sealed_at + sealed_length)?;
    let nonce = Nonce::<Aes128SivAead>::try_from(nonce).ok()?;
    cipher
        .decrypt(
            &nonce,
            Payload {
                msg: sealed,
                aad: before,
            },
        )
        .ok()
}

pub(crate) fn unique_id(unique: &[u8; 32]) -> Vec<u8> {
    encode(UNIQUE_ID, 4 + 32, unique)
}

pub(crate) fn random<const N: usize>() -> Result<[u8; N], NtsError> {
    let mut bytes = [0; N];
    getrandom::fill(&mut bytes).map_err(NtsError::Randomness)?;
    Ok(bytes)
}

impl Association {
    pub(crate) fn request(
        &mut self,
        header: [u8; PACKET],
        unique: [u8; 32],
        nonce: [u8; 16],
    ) -> Result<Vec<u8>, NtsError> {
        let cookie = self.cookies.last().ok_or(NtsError::NoCookieLeft)?;
        let mut packet = header.to_vec();
        packet.extend(unique_id(&unique));
        packet.extend(encode(COOKIE, cookie.length, &cookie.bytes));
        for _ in self.cookies.len()..COOKIES {
            packet.extend(encode(PLACEHOLDER, cookie.length, &[]));
        }
        packet.extend(authenticator(&self.c2s, nonce, &packet, &[])?);
        self.cookies.pop();
        Ok(packet)
    }

    pub(crate) fn verify<'a>(&mut self, reply: &'a [u8], unique: &[u8; 32]) -> Option<&'a [u8]> {
        let (header, extensions) = reply.split_at_checked(PACKET)?;
        let found = fields(extensions)?;
        let (at, _, body) = *found.iter().find(|(_, kind, _)| *kind == AUTHENTICATOR)?;
        let echoed = found
            .iter()
            .take_while(|&&(_, kind, _)| kind != AUTHENTICATOR)
            .any(|&(_, kind, body)| kind == UNIQUE_ID && body == unique);
        if !echoed {
            return None;
        }
        let plaintext = open(&self.s2c, body, reply.get(..PACKET + at)?)?;
        for (_, kind, cookie) in fields(&plaintext)? {
            if kind == COOKIE
                && let Some(cookie) = Cookie::new(cookie.to_vec())
            {
                self.cookies.push(cookie);
            }
        }
        self.cookies.truncate(COOKIES);
        Some(header)
    }
}

#[cfg(fuzzing)]
pub fn fuzz_ke_response(data: &[u8]) {
    let mut stream = data;
    if let Ok(negotiated) = ke_response(&mut stream) {
        assert!(negotiated.cookies.len() <= COOKIES);
    }
}

#[cfg(fuzzing)]
pub fn fuzz_fields(data: &[u8]) {
    if let Some(found) = fields(data) {
        let read: usize = found.iter().map(|(_, _, body)| 4 + body.len()).sum();
        assert_eq!(read, data.len());
    }
}

#[cfg(fuzzing)]
pub fn fuzz_verify(data: &[u8]) {
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    let key = |byte| Aes128SivAead::new(&Key::<Aes128SivAead>::from([byte; 32]));
    let mut association = Association {
        c2s: key(1),
        s2c: key(2),
        cookies: Cookie::new(vec![7; 8]).into_iter().collect(),
        server: "fuzz.test:123".to_owned(),
    };
    let unique = [4; 32];
    let reply = if mode % 2 == 1 {
        let mut reply = vec![0x24; 48];
        reply.extend(unique_id(&unique));
        let plaintext = rest.get(..60_000).unwrap_or(rest);
        let Ok(sealed) = authenticator(&association.s2c, [0; 16], &reply, plaintext) else {
            return;
        };
        reply.extend(sealed);
        reply
    } else {
        rest.to_vec()
    };
    let _ = association.verify(&reply, &unique);
    assert!(association.cookies.len() <= COOKIES);
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};

    use super::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    fn cipher(byte: u8) -> Aes128SivAead {
        Aes128SivAead::new(&Key::<Aes128SivAead>::from([byte; 32]))
    }

    fn cookie(bytes: &[u8]) -> TestResult<Cookie> {
        Ok(Cookie::new(bytes.to_vec()).ok_or("a cookie fits a field")?)
    }

    fn association() -> TestResult<Association> {
        Ok(Association {
            c2s: cipher(1),
            s2c: cipher(2),
            cookies: vec![cookie(&[7; 8])?, cookie(&[9; 8])?],
            server: "ntp.test:123".to_owned(),
        })
    }

    fn padded(kind: u16, body: &[u8]) -> TestResult<Vec<u8>> {
        Ok(field(kind, body).ok_or("too long for a field")?)
    }

    fn sealed_body(field: &[u8]) -> TestResult<&[u8]> {
        Ok(field.get(4..).ok_or("a field has a header")?)
    }

    #[test]
    fn a_request_asks_for_ntpv4_with_aes_siv() {
        assert_eq!(
            ke_request(),
            [0x80, 1, 0, 2, 0, 0, 0, 4, 0, 2, 0, 15, 0x80, 0, 0, 0]
        );
    }

    fn response(records: &[Vec<u8>]) -> Result<Negotiated, ClockError> {
        ke_response(&mut records.concat().as_slice())
    }

    fn agreed() -> Vec<Vec<u8>> {
        vec![
            record(CRITICAL | NEXT_PROTOCOL, &[0, 0]),
            record(AEAD, &[0, 15]),
        ]
    }

    #[test]
    fn a_response_gives_cookies_and_the_server_to_ask() -> TestResult {
        let mut records = agreed();
        records.extend([
            record(CRITICAL | WARNING, &[0, 1]),
            record(99, b"ignored"),
            record(NEW_COOKIE, b"one"),
            record(NEW_COOKIE, b"two"),
            record(SERVER, b"ntp.test"),
            record(PORT, &[0x30, 0x39]),
            record(CRITICAL | END, &[]),
        ]);
        assert_eq!(
            response(&records)?,
            Negotiated {
                cookies: vec![cookie(b"one")?, cookie(b"two")?],
                server: Some("ntp.test".to_owned()),
                port: Some(12_345),
            }
        );
        Ok(())
    }

    #[test]
    fn a_response_that_doesnt_agree_is_refused() {
        let end = record(CRITICAL | END, &[]);
        let cookie = record(NEW_COOKIE, b"c");
        let refused = |records: Vec<Vec<u8>>, why: NtsError| {
            let response = response(&records);
            assert!(
                matches!(&response, Err(ClockError::Nts(reason)) if *reason == why),
                "{response:?}"
            );
        };
        let disagreed = NtsError::Disagreed;
        refused(
            vec![record(AEAD, &[0, 15]), cookie.clone(), end.clone()],
            disagreed.clone(),
        );
        refused(
            vec![record(NEXT_PROTOCOL, &[0, 0]), cookie.clone(), end.clone()],
            disagreed.clone(),
        );
        let other_aead = vec![
            record(NEXT_PROTOCOL, &[0, 0]),
            record(AEAD, &[0, 16]),
            cookie.clone(),
            end.clone(),
        ];
        refused(other_aead, disagreed);
        refused([agreed(), vec![end.clone()]].concat(), NtsError::NoCookies);
        let oversized = record(NEW_COOKIE, &[0; MOST_COOKIE_FIELD - 3]);
        refused(
            [agreed(), vec![oversized, end.clone()]].concat(),
            NtsError::CookiesTooLarge,
        );
        refused(
            vec![record(CRITICAL | ERROR, &[0, 1])],
            NtsError::Refused { code: Some(1) },
        );
        refused(
            vec![record(CRITICAL | ERROR, &[0])],
            NtsError::Refused { code: None },
        );
        refused(
            vec![record(CRITICAL | 99, &[])],
            NtsError::UnknownCritical(99),
        );
        refused(vec![record(SERVER, &[0xff])], NtsError::ServerName);
        assert!(matches!(
            response(&[record(NEW_COOKIE, b"c")]),
            Err(ClockError::Io(_))
        ));
    }

    #[test]
    fn a_response_keeps_eight_cookies_and_stops_at_64_kib() -> TestResult {
        let mut records = agreed();
        records.extend((0..12).map(|n| record(NEW_COOKIE, &[n])));
        records.push(record(CRITICAL | NEW_COOKIE, &[12]));
        records.push(record(CRITICAL | END, &[]));
        let negotiated = response(&records)?;
        assert_eq!(
            negotiated.cookies,
            (0..8)
                .map(|n| cookie(&[n]))
                .collect::<TestResult<Vec<_>>>()?
        );
        let mut flood = agreed();
        flood.extend((0..64).map(|_| record(NEW_COOKIE, &[0; 1_020])));
        flood.push(record(CRITICAL | END, &[]));
        let flooded = response(&flood);
        assert!(
            matches!(flooded, Err(ClockError::Nts(NtsError::ResponseTooLong))),
            "{flooded:?}"
        );
        let mut full = agreed();
        full.extend((0..63).map(|_| record(NEW_COOKIE, &[0; 1_020])));
        full.push(record(NEW_COOKIE, &[0; 1_024 - 16 - 4]));
        full.push(record(CRITICAL | END, &[]));
        assert_eq!(full.iter().map(Vec::len).sum::<usize>(), KE_LIMIT);
        assert!(response(&full).is_ok());
        Ok(())
    }

    #[test]
    fn keys_are_exported_for_each_direction() -> TestResult {
        let seen = std::cell::RefCell::new(Vec::new());
        let export = |key: &mut [u8], label: &[u8], context: &[u8]| {
            seen.borrow_mut().push((label.to_vec(), context.to_vec()));
            key.fill(context.last().copied().unwrap_or_default());
            Ok(())
        };
        let to_server = exported(export, Direction::ToServer)?;
        let to_client = exported(export, Direction::ToClient)?;
        assert_eq!(
            *seen.borrow(),
            [
                (EXPORTER.to_vec(), vec![0, 0, 0, 15, 0]),
                (EXPORTER.to_vec(), vec![0, 0, 0, 15, 1]),
            ]
        );
        let sealed = authenticator(&to_server, random()?, b"ad", b"")?;
        assert!(open(&cipher(0), sealed_body(&sealed)?, b"ad").is_some());
        assert!(open(&to_client, sealed_body(&sealed)?, b"ad").is_none());
        let failed = exported(
            |_, _, _| Err(rustls::Error::HandshakeNotComplete),
            Direction::ToServer,
        );
        assert!(matches!(
            failed,
            Err(ClockError::Nts(NtsError::Tls(
                rustls::Error::HandshakeNotComplete
            )))
        ));
        Ok(())
    }

    #[test]
    fn a_tls_failure_the_stream_wraps_is_a_tls_error() {
        let wrapped = io::Error::new(
            io::ErrorKind::InvalidData,
            rustls::Error::HandshakeNotComplete,
        );
        assert!(matches!(
            tls_failure(wrapped.into()),
            ClockError::Nts(NtsError::Tls(rustls::Error::HandshakeNotComplete))
        ));
        let plain = io::Error::from(io::ErrorKind::ConnectionReset);
        assert!(matches!(tls_failure(plain.into()), ClockError::Io(_)));
        assert!(matches!(
            tls_failure(NtsError::NoCookies.into()),
            ClockError::Nts(NtsError::NoCookies)
        ));
    }

    #[test]
    fn an_invalid_host_name_fails_before_a_lookup() -> TestResult {
        let lookups = Lookups::new(|_: &str| -> io::Result<Vec<SocketAddr>> {
            Err(io::Error::other("a lookup"))
        });
        let tls = tls(public_roots())?;
        assert!(matches!(
            exchange("bad host!", &lookups, &tls),
            Err(ClockError::Nts(NtsError::HostName(host))) if host == "bad host!"
        ));
        Ok(())
    }

    #[test]
    fn an_association_shows_its_cookies_and_server_but_not_its_keys() -> TestResult {
        assert_eq!(
            format!("{:?}", association()?),
            r#"Association { cookies: 2, server: "ntp.test:123", .. }"#
        );
        Ok(())
    }

    #[test]
    fn a_field_is_padded_to_four_bytes() -> TestResult {
        assert_eq!(padded(0x0104, &[1, 2, 3])?, [1, 4, 0, 8, 1, 2, 3, 0]);
        assert_eq!(padded(0x0204, &[1, 2, 3, 4])?, [2, 4, 0, 8, 1, 2, 3, 4]);
        assert_eq!(padded(0x0304, &[])?, [3, 4, 0, 4]);
        Ok(())
    }

    #[test]
    fn a_body_past_64_kib_has_no_field() -> TestResult {
        assert_eq!(length(65_528), Some(65_532));
        assert_eq!(length(65_529), None);
        assert_eq!(length(usize::MAX), None);
        assert!(field(1, &vec![0; 65_529]).is_none());
        assert!(Cookie::new(vec![0; 65_529]).is_none());
        assert_eq!(
            authenticator(&cipher(1), random()?, b"", &vec![0; 65_500]),
            Err(NtsError::Seal)
        );
        Ok(())
    }

    #[test]
    fn fields_are_read_until_one_is_malformed() -> TestResult {
        let bytes = [padded(1, &[5; 4])?, padded(2, &[])?].concat();
        assert_eq!(
            fields(&bytes),
            Some(vec![(0, 1, &[5u8; 4][..]), (8, 2, &[][..])])
        );
        assert_eq!(fields(&[]), Some(vec![]));
        assert_eq!(fields(&[0, 1, 0, 3]), None);
        assert_eq!(fields(&[0, 1, 0, 6, 0, 0]), None);
        assert_eq!(fields(&[0, 1, 0, 12, 0, 0, 0, 0]), None);
        assert_eq!(fields(&[0, 1, 0]), None);
        Ok(())
    }

    #[test]
    fn a_sealed_message_opens_only_unaltered() -> TestResult {
        let sealed = authenticator(&cipher(1), random()?, b"before", b"secret")?;
        let body = sealed_body(&sealed)?;
        assert_eq!(open(&cipher(1), body, b"before"), Some(b"secret".to_vec()));
        assert_eq!(open(&cipher(1), body, b"altered"), None);
        assert_eq!(open(&cipher(2), body, b"before"), None);
        let mut flipped = body.to_vec();
        *flipped.get_mut(20).ok_or("a sealed body past its nonce")? ^= 1;
        assert_eq!(open(&cipher(1), &flipped, b"before"), None);
        assert_eq!(
            open(&cipher(1), body.get(..3).unwrap_or(body), b"before"),
            None
        );
        let short_nonce = [0, 8, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8];
        assert_eq!(open(&cipher(1), &short_nonce, b""), None);
        Ok(())
    }

    #[test]
    fn a_request_asking_for_seven_of_the_largest_cookies_fits_a_macos_datagram() -> TestResult {
        assert!(Cookie::new(vec![0; MOST_COOKIE_FIELD - 4]).is_some());
        assert!(Cookie::new(vec![0; MOST_COOKIE_FIELD - 3]).is_none());
        let mut association = association()?;
        let largest = Cookie::new(vec![0; MOST_COOKIE_FIELD - 4]).ok_or("the largest cookie")?;
        association.cookies = vec![largest];
        let packet = association.request([0; PACKET], [4; 32], random()?)?;
        assert!(packet.len() <= 9_216, "{}", packet.len());
        Ok(())
    }

    #[test]
    fn a_request_spends_a_cookie_and_asks_for_the_rest() -> TestResult {
        let request =
            |association: &mut Association| association.request([0; PACKET], [4; 32], random()?);
        let mut association = association()?;
        let packet = request(&mut association)?;
        assert_eq!(association.cookies, [cookie(&[7; 8])?]);
        let extensions = packet.get(PACKET..).ok_or("a short request")?;
        let fields = fields(extensions).ok_or("malformed fields")?;
        let kinds: Vec<_> = fields.iter().map(|&(_, kind, _)| kind).collect();
        let mut expected = vec![UNIQUE_ID, COOKIE];
        expected.extend([PLACEHOLDER; 6]);
        expected.push(AUTHENTICATOR);
        assert_eq!(kinds, expected);
        let &[_, (_, _, cookie), (_, _, placeholder), .., (at, _, body)] = fields.as_slice() else {
            return Err("nine fields".into());
        };
        assert_eq!(cookie, [9; 8]);
        assert_eq!(placeholder, [0; 8]);
        let before = packet.get(..PACKET + at).ok_or("a short request")?;
        assert_eq!(open(&cipher(1), body, before), Some(vec![]));
        request(&mut association)?;
        assert_eq!(request(&mut association), Err(NtsError::NoCookieLeft));
        Ok(())
    }

    fn reply(unique: [u8; 32], key: &Aes128SivAead, cookies: &[&[u8]]) -> TestResult<Vec<u8>> {
        let mut packet = vec![0x24; 48];
        packet.extend(unique_id(&unique));
        let mut plaintext = Vec::new();
        for cookie in cookies {
            plaintext.extend(padded(COOKIE, cookie)?);
        }
        let sealed = authenticator(key, random()?, &packet, &plaintext)?;
        packet.extend(sealed);
        Ok(packet)
    }

    #[test]
    fn a_verified_reply_gives_its_header_and_its_cookies() -> TestResult {
        let mut association = association()?;
        let packet = reply([4; 32], &cipher(2), &[b"new1", b"new2"])?;
        assert_eq!(association.verify(&packet, &[4; 32]), packet.get(..48));
        assert_eq!(association.cookies.len(), 4);
        assert_eq!(
            association
                .cookies
                .last()
                .map(|cookie| cookie.bytes.as_slice()),
            Some(&b"new2"[..])
        );
        Ok(())
    }

    #[test]
    fn a_reply_with_more_cookies_than_asked_keeps_eight() -> TestResult {
        let mut association = association()?;
        let cookies: Vec<[u8; 4]> = (0..20).map(|n| [n; 4]).collect();
        let cookies: Vec<&[u8]> = cookies.iter().map(|cookie| &cookie[..]).collect();
        let packet = reply([4; 32], &cipher(2), &cookies)?;
        assert!(association.verify(&packet, &[4; 32]).is_some());
        assert_eq!(association.cookies.len(), 8);
        Ok(())
    }

    #[test]
    fn a_reply_that_isnt_ours_or_isnt_authentic_is_refused() -> TestResult {
        let mut association = association()?;
        let refused = |packet: &[u8], association: &mut Association| {
            assert_eq!(association.verify(packet, &[4; 32]), None);
            assert_eq!(association.cookies.len(), 2);
        };
        refused(&reply([6; 32], &cipher(2), &[b"c"])?, &mut association);
        refused(&reply([4; 32], &cipher(1), &[b"c"])?, &mut association);
        let mut altered = reply([4; 32], &cipher(2), &[b"c"])?;
        *altered.get_mut(10).ok_or("a short reply")? ^= 1;
        refused(&altered, &mut association);
        refused(&[0x24; 48], &mut association);
        refused(&[0x24; 47], &mut association);
        let mut malformed = vec![0x24; 48];
        malformed.extend([0, 1, 0, 3]);
        refused(&malformed, &mut association);
        let mut late = vec![0x24; 48];
        let sealed = authenticator(&cipher(2), random()?, &late, &[])?;
        late.extend(sealed);
        late.extend(unique_id(&[4; 32]));
        refused(&late, &mut association);
        let mut garbled = vec![0x24; 48];
        garbled.extend(unique_id(&[4; 32]));
        let sealed = authenticator(&cipher(2), random()?, &garbled, &[0, 1, 0, 3])?;
        garbled.extend(sealed);
        refused(&garbled, &mut association);
        Ok(())
    }

    #[test]
    fn the_last_address_gets_all_the_time_left() -> TestResult {
        let addresses: Vec<SocketAddr> = vec!["192.0.2.1:4460".parse()?, "192.0.2.2:4460".parse()?];
        let mut given = Vec::new();
        let now = Instant::now();
        let failed = first(
            &addresses,
            now + Duration::from_secs(10),
            || now,
            |_, share| {
                given.push(share);
                Err::<(), _>(io::ErrorKind::ConnectionRefused.into())
            },
        );
        assert!(failed.is_err());
        assert_eq!(given, [Duration::from_secs(5), Duration::from_secs(10)]);
        let late = first(&addresses, now, || now, |_, _| Ok(()));
        assert!(matches!(late, Err(ClockError::NoServers)));
        Ok(())
    }

    struct Trickle {
        start: Instant,
        passed: Cell<Duration>,
        timeouts: RefCell<Vec<Duration>>,
    }

    impl Trickle {
        fn now(&self) -> Instant {
            self.start + self.passed.get()
        }

        fn tick(&self) {
            self.passed.set(self.passed.get() + Duration::from_secs(1));
        }
    }

    impl Timeouts for &Trickle {
        fn set_timeouts(&self, timeout: Duration) -> io::Result<()> {
            self.timeouts.borrow_mut().push(timeout);
            Ok(())
        }
    }

    impl Read for &Trickle {
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            self.tick();
            let Some(byte) = buffer.first_mut() else {
                return Ok(0);
            };
            *byte = 7;
            Ok(1)
        }
    }

    impl Write for &Trickle {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            self.tick();
            Ok(1)
        }

        fn flush(&mut self) -> io::Result<()> {
            self.tick();
            Ok(())
        }
    }

    #[test]
    fn a_key_exchange_that_trickles_gives_up_at_its_deadline() -> TestResult {
        let trickle = Trickle {
            start: Instant::now(),
            passed: Cell::new(Duration::ZERO),
            timeouts: RefCell::default(),
        };
        let mut timed = Deadline {
            socket: &trickle,
            until: trickle.start + KE_DEADLINE,
            now: || trickle.now(),
        };
        let mut byte = [0];
        assert_eq!(timed.read(&mut byte)?, 1);
        assert_eq!(byte, [7]);
        assert_eq!(timed.write(&[1])?, 1);
        timed.flush()?;
        assert_eq!(timed.read(&mut byte)?, 1);
        timed.flush()?;
        let seconds: Vec<_> = trickle
            .timeouts
            .borrow()
            .iter()
            .map(Duration::as_secs)
            .collect();
        assert_eq!(seconds, [5, 4, 3, 2, 1]);
        let timed_out = |failed: io::Error| failed.kind() == io::ErrorKind::TimedOut;
        assert!(timed.read(&mut byte).is_err_and(timed_out));
        assert!(timed.write(&[1]).is_err_and(timed_out));
        assert!(timed.flush().is_err_and(timed_out));
        assert_eq!(trickle.timeouts.borrow().len(), 5);
        Ok(())
    }

    #[test]
    fn random_bytes_differ() -> TestResult {
        assert_ne!(random::<16>()?, random::<16>()?);
        Ok(())
    }
}
