use std::{
    io,
    net::{Ipv4Addr, Ipv6Addr, SocketAddr, UdpSocket},
    sync::atomic::{AtomicU32, Ordering},
    time::Duration,
};

use crate::ntp::connected;

const PORT: u16 = 323;
const VERSION: u8 = 6;
const REQUEST: u8 = 1;
const REPLY: u8 = 2;
const REQUEST_HEADER: usize = 20;
const REPLY_HEADER: usize = 28;
const SUCCESS: u16 = 0;
const TIMEOUT: Duration = Duration::from_millis(100);
const MAX_SOURCES: u32 = 256;
const SELECTED: u16 = 0;
const UNSPECIFIED: u16 = 0;
const INET4: u16 = 1;
const RACED: ChronyError = ChronyError::Malformed("the sources changed while read");

// A request is padded to its reply's length, so both share `len`.
#[derive(Clone, Copy)]
struct Command {
    request: u16,
    reply: u16,
    len: usize,
}

const N_SOURCES: Command = Command {
    request: 14,
    reply: 2,
    len: 32,
};
const SOURCE_DATA: Command = Command {
    request: 15,
    reply: 3,
    len: 76,
};
const TRACKING: Command = Command {
    request: 33,
    reply: 5,
    len: 104,
};
const SOURCESTATS: Command = Command {
    request: 34,
    reply: 6,
    len: 84,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug, thiserror::Error)]
pub enum ChronyError {
    #[error("{0}")]
    Io(io::ErrorKind),
    #[error("chronyd refused the request with status {0}")]
    Refused(u16),
    #[error("chronyd's reply is malformed: {0}")]
    Malformed(&'static str),
}

impl From<io::Error> for ChronyError {
    fn from(error: io::Error) -> Self {
        Self::Io(error.kind())
    }
}

// `tracking`'s Last offset, RMS offset and Update interval, which chrony
// sets only at a reference update. Ref time is no mark of one: chrony
// fuzzes it by up to a second, and moves it on any change of frequency or
// offset, with or without a measurement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Update([u32; 3]);

#[cfg(test)]
impl Update {
    pub(crate) fn at(interval: u32) -> Self {
        Self([0, 0, interval])
    }
}

pub(crate) type Address = [u8; 18];

#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Source {
    pub(crate) address: Address,
    pub(crate) oldest: u64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Report {
    pub(crate) update: Update,
    pub(crate) synced: bool,
    pub(crate) sources: Vec<Source>,
}

#[derive(Debug)]
pub(crate) struct Chrony {
    addresses: Vec<SocketAddr>,
    sequence: AtomicU32,
}

impl Chrony {
    pub(crate) fn local() -> Self {
        Self::at(vec![
            SocketAddr::from((Ipv4Addr::LOCALHOST, PORT)),
            SocketAddr::from((Ipv6Addr::LOCALHOST, PORT)),
        ])
    }

    pub(crate) fn at(addresses: Vec<SocketAddr>) -> Self {
        let mut seed = [0; 4];
        let seed = getrandom::fill(&mut seed).map_or(1, |()| u32::from_be_bytes(seed));
        Self {
            addresses,
            sequence: AtomicU32::new(seed),
        }
    }

    pub(crate) fn tracking(&self) -> Result<Update, ChronyError> {
        self.first(TRACKING).and_then(|(_, data)| update(&data))
    }

    pub(crate) fn report(&self) -> Result<Report, ChronyError> {
        let (socket, data) = self.first(TRACKING)?;
        let marked = update(&data)?;
        let count = u32_at(&self.ask(&socket, N_SOURCES, None)?, 0)?;
        if count > MAX_SOURCES {
            return Err(ChronyError::Malformed("too many sources"));
        }
        let mut walked = Vec::new();
        let mut synced = false;
        let mut sources = Vec::new();
        for index in 0..count {
            let data = self.ask(&socket, SOURCE_DATA, Some(index))?;
            let address = address_at(&data, 0)?;
            walked.push(address);
            let state = u16_at(&data, 24)?;
            synced |= state == SELECTED;
            let since_sample = u32_at(&data, 32)?;
            let stats = self.ask(&socket, SOURCESTATS, Some(index))?;
            if stats_address(&stats)? != address {
                return Err(RACED);
            }
            // chrony keeps an offline source's samples, and can combine them
            // once it answers, whatever it makes of the source until then. A
            // negative age reads like the mark of no sample, so count them.
            if u32_at(&stats, 24)? == 0 {
                continue;
            }
            sources.push(Source {
                address,
                oldest: u64::from(since_sample) + u64::from(u32_at(&stats, 32)?),
            });
        }
        // chronyd shifts later sources down when it drops one, so a walk
        // that raced a change can skip a source.
        let again = update(&self.ask(&socket, TRACKING, None)?)?;
        let recount = u32_at(&self.ask(&socket, N_SOURCES, None)?, 0)?;
        if again != marked || recount != count {
            return Err(RACED);
        }
        let rewalked = (0..count)
            .map(|index| address_at(&self.ask(&socket, SOURCE_DATA, Some(index))?, 0))
            .collect::<Result<Vec<_>, _>>()?;
        if rewalked != walked {
            return Err(RACED);
        }
        Ok(Report {
            update: marked,
            synced,
            sources,
        })
    }

    fn first(&self, command: Command) -> Result<(UdpSocket, Vec<u8>), ChronyError> {
        let mut failed = ChronyError::Io(io::ErrorKind::NotFound);
        for address in &self.addresses {
            let asked = connect(*address).and_then(|socket| {
                let data = self.ask(&socket, command, None)?;
                Ok((socket, data))
            });
            match asked {
                Ok(answered) => return Ok(answered),
                Err(error) => failed = error,
            }
        }
        Err(failed)
    }

    fn ask(
        &self,
        socket: &UdpSocket,
        command: Command,
        index: Option<u32>,
    ) -> Result<Vec<u8>, ChronyError> {
        let sequence = self.sequence.fetch_add(1, Ordering::Relaxed);
        socket.send(&request(command, sequence, index))?;
        let mut buffer = [0; 512];
        let length = socket.recv(&mut buffer)?;
        let reply = buffer
            .get(..length)
            .ok_or(ChronyError::Malformed("too long"))?;
        decode(reply, command, sequence).map(<[u8]>::to_vec)
    }
}

fn connect(address: SocketAddr) -> Result<UdpSocket, ChronyError> {
    let socket = connected(address)?;
    socket.set_read_timeout(Some(TIMEOUT))?;
    Ok(socket)
}

fn put(packet: &mut [u8], at: usize, bytes: &[u8]) {
    if let Some(field) = packet.get_mut(at..at + bytes.len()) {
        field.copy_from_slice(bytes);
    }
}

fn request(command: Command, sequence: u32, index: Option<u32>) -> Vec<u8> {
    let mut packet = vec![0; command.len];
    put(&mut packet, 0, &[VERSION, REQUEST]);
    put(&mut packet, 4, &command.request.to_be_bytes());
    put(&mut packet, 8, &sequence.to_be_bytes());
    if let Some(index) = index {
        put(&mut packet, REQUEST_HEADER, &index.to_be_bytes());
    }
    packet
}

fn decode(reply: &[u8], command: Command, sequence: u32) -> Result<&[u8], ChronyError> {
    let header = reply
        .get(..REPLY_HEADER)
        .ok_or(ChronyError::Malformed("too short"))?;
    if header.get(..2) != Some(&[VERSION, REPLY]) {
        return Err(ChronyError::Malformed("not a version 6 reply"));
    }
    if u16_at(header, 4)? != command.request || u32_at(header, 16)? != sequence {
        return Err(ChronyError::Malformed("not the reply to this request"));
    }
    let status = u16_at(header, 8)?;
    if status != SUCCESS {
        return Err(ChronyError::Refused(status));
    }
    if u16_at(header, 6)? != command.reply {
        return Err(ChronyError::Malformed("a reply of another kind"));
    }
    reply
        .get(REPLY_HEADER..command.len)
        .ok_or(ChronyError::Malformed("too short"))
}

fn update(data: &[u8]) -> Result<Update, ChronyError> {
    Ok(Update([
        u32_at(data, 44)?,
        u32_at(data, 48)?,
        u32_at(data, 72)?,
    ]))
}

fn field<const N: usize>(data: &[u8], at: usize) -> Result<[u8; N], ChronyError> {
    data.get(at..at + N)
        .and_then(|bytes| bytes.try_into().ok())
        .ok_or(ChronyError::Malformed("too short"))
}

fn u16_at(data: &[u8], at: usize) -> Result<u16, ChronyError> {
    field(data, at).map(u16::from_be_bytes)
}

fn u32_at(data: &[u8], at: usize) -> Result<u32, ChronyError> {
    field(data, at).map(u32::from_be_bytes)
}

fn address_at(data: &[u8], at: usize) -> Result<Address, ChronyError> {
    field(data, at)
}

// The sources report names a reference clock by its refid as an IPv4
// address; sourcestats leaves the address unspecified beside the refid.
fn stats_address(data: &[u8]) -> Result<Address, ChronyError> {
    let address = address_at(data, 4)?;
    if u16_at(&address, 16)? != UNSPECIFIED {
        return Ok(address);
    }
    let [a, b, c, d] = field(data, 0)?;
    let [high, low] = INET4.to_be_bytes();
    Ok([a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, high, low])
}

#[cfg(fuzzing)]
pub fn fuzz_reply(data: &[u8]) {
    let Some((&kind, reply)) = data.split_first() else {
        return;
    };
    let command = match kind % 4 {
        0 => N_SOURCES,
        1 => SOURCE_DATA,
        2 => TRACKING,
        _ => SOURCESTATS,
    };
    let sequence = u32_at(reply, 16).unwrap_or(0);
    if let Ok(data) = decode(reply, command, sequence) {
        let _ = (update(data), u32_at(data, 32), stats_address(data));
    }
}

#[cfg(test)]
pub(crate) mod fake {
    use std::{
        net::{SocketAddr, UdpSocket},
        sync::{Arc, Mutex},
        thread,
    };

    use super::{
        Address, Chrony, Command, N_SOURCES, REPLY, REPLY_HEADER, SOURCE_DATA, SOURCESTATS,
        TRACKING, VERSION, put, u16_at, u32_at,
    };

    #[derive(Clone, Default, Debug)]
    pub(crate) struct Source {
        pub(crate) address: Address,
        pub(crate) state: u16,
        pub(crate) since_sample: u32,
        pub(crate) span: u32,
        pub(crate) refclock: bool,
        pub(crate) unsampled: bool,
    }

    #[derive(Clone, Default, Debug)]
    pub(crate) struct Chronyd {
        pub(crate) update: [u32; 3],
        pub(crate) sources: Vec<Source>,
        pub(crate) status: u16,
        pub(crate) version: u8,
        pub(crate) silent: bool,
        pub(crate) replace_first_after: Option<u32>,
        pub(crate) add_after: Option<u32>,
    }

    pub(crate) fn address(last: u8) -> Address {
        [0, 0, 0, last, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    }

    pub(crate) fn chronyd(state: Chronyd) -> std::io::Result<(Chrony, Arc<Mutex<Chronyd>>)> {
        let state = Arc::new(Mutex::new(state));
        let address = serve(state.clone())?;
        Ok((Chrony::at(vec![address]), state))
    }

    fn serve(state: Arc<Mutex<Chronyd>>) -> std::io::Result<SocketAddr> {
        let socket = UdpSocket::bind("127.0.0.1:0")?;
        let address = socket.local_addr()?;
        thread::spawn(move || {
            let mut buffer = [0; 512];
            let mut asked = 0;
            while let Ok((length, from)) = socket.recv_from(&mut buffer) {
                let Some(request) = buffer.get(..length) else {
                    continue;
                };
                let Ok(chronyd) = state.lock().map(|mut chronyd| {
                    let answered = chronyd.clone();
                    asked += 1;
                    if chronyd.replace_first_after == Some(asked) && !chronyd.sources.is_empty() {
                        chronyd.sources.remove(0);
                        chronyd.sources.push(Source::default());
                    }
                    if chronyd.add_after == Some(asked) {
                        chronyd.sources.push(Source::default());
                    }
                    answered
                }) else {
                    return;
                };
                if chronyd.silent {
                    continue;
                }
                if let Some(reply) = reply(&chronyd, request) {
                    let _ = socket.send_to(&reply, from);
                }
            }
        });
        Ok(address)
    }

    fn reply(chronyd: &Chronyd, request: &[u8]) -> Option<Vec<u8>> {
        let command = u16_at(request, 4).ok()?;
        let index = u32_at(request, 20).unwrap_or(0);
        let kind: Command = [N_SOURCES, SOURCE_DATA, TRACKING, SOURCESTATS]
            .into_iter()
            .find(|kind| kind.request == command)?;
        let mut packet = vec![0; kind.len];
        let mut set = |at, bytes: &[u8]| put(&mut packet, at, bytes);
        let version = if chronyd.version == 0 {
            VERSION
        } else {
            chronyd.version
        };
        set(0, &[version, REPLY]);
        set(4, &command.to_be_bytes());
        set(6, &kind.reply.to_be_bytes());
        set(8, &chronyd.status.to_be_bytes());
        set(16, request.get(8..12)?);
        let data = REPLY_HEADER;
        let source = chronyd.sources.get(usize::try_from(index).ok()?);
        match command {
            _ if command == N_SOURCES.request => {
                let count = u32::try_from(chronyd.sources.len()).ok()?;
                set(data, &count.to_be_bytes());
            }
            _ if command == SOURCE_DATA.request => {
                let source = source?;
                set(data, &source.address);
                set(data + 24, &source.state.to_be_bytes());
                set(data + 32, &source.since_sample.to_be_bytes());
            }
            _ if command == TRACKING.request => {
                let [offset, rms, interval] = chronyd.update;
                set(data + 44, &offset.to_be_bytes());
                set(data + 48, &rms.to_be_bytes());
                set(data + 72, &interval.to_be_bytes());
            }
            _ => {
                let source = source?;
                if source.refclock {
                    set(data, source.address.get(..4)?);
                } else {
                    set(data + 4, &source.address);
                }
                set(data + 24, &u32::from(!source.unsampled).to_be_bytes());
                set(data + 32, &source.span.to_be_bytes());
            }
        }
        Some(packet)
    }
}

#[cfg(test)]
mod tests {
    use super::fake::{Chronyd, Source, address, chronyd};
    use super::*;

    const COMBINED: u16 = 4;
    const SELECTABLE: u16 = 5;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    #[test]
    fn a_request_is_padded_to_its_reply_and_carries_its_index() {
        let packet = request(SOURCESTATS, 0x0102_0304, Some(7));
        assert_eq!(packet.len(), 84);
        assert_eq!(
            packet.get(..12),
            Some(&[6, 1, 0, 0, 0, 34, 0, 0, 1, 2, 3, 4][..])
        );
        assert_eq!(packet.get(20..24), Some(&[0, 0, 0, 7][..]));
        assert!(packet.iter().skip(24).all(|&byte| byte == 0));
        assert_eq!(request(TRACKING, 0, None).len(), 104);
        assert_eq!(request(N_SOURCES, 0, None).len(), 32);
        assert_eq!(request(SOURCE_DATA, 0, Some(0)).len(), 76);
    }

    fn tracking_reply(sequence: u32) -> Vec<u8> {
        let mut reply = vec![0; 104];
        reply.splice(..10, [6, 2, 0, 0, 0, 33, 0, 5, 0, 0]);
        reply.splice(16..20, sequence.to_be_bytes());
        reply.splice(72..80, [0, 0, 0, 1, 0, 0, 0, 2]);
        reply.splice(100..104, [0, 0, 0, 3]);
        reply
    }

    #[test]
    fn a_tracking_reply_marks_an_update_by_what_only_an_update_sets() -> TestResult {
        let reply = tracking_reply(9);
        let marked = update(decode(&reply, TRACKING, 9)?)?;
        assert_eq!(marked, Update([1, 2, 3]));
        let mut moved = tracking_reply(9);
        moved.splice(56..68, [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3]);
        moved.splice(84..88, [0, 0, 0, 4]);
        assert_eq!(update(decode(&moved, TRACKING, 9)?)?, marked);
        Ok(())
    }

    #[test]
    fn a_reply_that_is_not_the_answer_is_refused() {
        let reply = tracking_reply(9);
        let malformed = |reply: &[u8], sequence| {
            matches!(
                decode(reply, TRACKING, sequence),
                Err(ChronyError::Malformed(_))
            )
        };
        assert!(malformed(&reply, 8));
        assert!(malformed(reply.get(..103).unwrap_or_default(), 9));
        assert!(malformed(reply.get(..27).unwrap_or_default(), 9));
        let mut other = reply.clone();
        other.splice(..1, [5]);
        assert!(malformed(&other, 9));
        let mut other = reply.clone();
        other.splice(5..6, [34]);
        assert!(malformed(&other, 9));
        let mut other = reply.clone();
        other.splice(7..8, [6]);
        assert!(malformed(&other, 9));
        let mut refused = reply.clone();
        refused.splice(8..10, [0, 18]);
        assert_eq!(decode(&refused, TRACKING, 9), Err(ChronyError::Refused(18)));
        assert!(decode(&reply, TRACKING, 9).is_ok());
    }

    #[test]
    fn a_report_names_every_source_with_samples_and_the_age_of_their_oldest() -> TestResult {
        let source = |last, state, since_sample, span| Source {
            address: address(last),
            state,
            since_sample,
            span,
            refclock: last == 3,
            unsampled: last == 7,
        };
        let (chrony, state) = chronyd(Chronyd {
            update: [1, 2, 3],
            sources: vec![
                source(1, SELECTED, 10, 300),
                source(2, 1, 5, 9_000),
                source(3, COMBINED, 30, 200),
                source(4, SELECTABLE, 40, 50),
                source(5, 2, 1, 2),
                source(6, 3, 1, 2),
                source(7, SELECTABLE, u32::MAX, 0),
            ],
            ..Chronyd::default()
        })?;
        let report = chrony.report()?;
        assert_eq!(report.update, Update([1, 2, 3]));
        assert!(report.synced);
        let named: Vec<(Address, u64)> = report
            .sources
            .iter()
            .map(|source| (source.address, source.oldest))
            .collect();
        assert_eq!(
            named,
            vec![
                (address(1), 310),
                (address(2), 9_005),
                (address(3), 230),
                (address(4), 90),
                (address(5), 3),
                (address(6), 3)
            ]
        );
        if let Ok(mut chronyd) = state.lock() {
            chronyd.sources.retain(|source| source.state != SELECTED);
        }
        assert!(!chrony.report()?.synced);
        assert_eq!(chrony.tracking()?, report.update);
        Ok(())
    }

    #[test]
    fn a_report_that_raced_a_replaced_source_is_refused() -> TestResult {
        let source = |last, state| Source {
            address: address(last),
            state,
            ..Source::default()
        };
        let (chrony, _) = chronyd(Chronyd {
            sources: vec![
                source(1, COMBINED),
                source(2, SELECTED),
                source(3, COMBINED),
            ],
            replace_first_after: Some(4),
            ..Chronyd::default()
        })?;
        assert!(matches!(
            chrony.report(),
            Err(ChronyError::Malformed("the sources changed while read"))
        ));
        Ok(())
    }

    #[test]
    fn a_report_that_raced_a_new_source_is_refused() -> TestResult {
        let (chrony, _) = chronyd(Chronyd {
            sources: vec![Source {
                address: address(1),
                state: SELECTED,
                ..Source::default()
            }],
            add_after: Some(4),
            ..Chronyd::default()
        })?;
        assert!(matches!(
            chrony.report(),
            Err(ChronyError::Malformed("the sources changed while read"))
        ));
        Ok(())
    }

    #[test]
    fn a_chronyd_that_refuses_or_is_silent_is_unreachable() -> TestResult {
        let (chrony, state) = chronyd(Chronyd {
            status: 18,
            ..Chronyd::default()
        })?;
        assert_eq!(chrony.tracking(), Err(ChronyError::Refused(18)));
        if let Ok(mut chronyd) = state.lock() {
            *chronyd = Chronyd {
                version: 5,
                ..Chronyd::default()
            };
        }
        assert!(matches!(chrony.report(), Err(ChronyError::Malformed(_))));
        if let Ok(mut chronyd) = state.lock() {
            chronyd.silent = true;
        }
        assert!(matches!(chrony.tracking(), Err(ChronyError::Io(_))));
        Ok(())
    }

    #[test]
    fn a_chronyd_may_report_as_many_sources_as_the_client_reads() -> TestResult {
        let (chrony, _) = chronyd(Chronyd {
            sources: vec![
                Source {
                    address: address(1),
                    ..Source::default()
                };
                256
            ],
            ..Chronyd::default()
        })?;
        assert_eq!(chrony.report()?.sources.len(), 256);
        Ok(())
    }

    #[test]
    fn too_many_sources_is_malformed() -> TestResult {
        let (chrony, _) = chronyd(Chronyd {
            sources: vec![Source::default(); 257],
            ..Chronyd::default()
        })?;
        assert_eq!(
            chrony.report(),
            Err(ChronyError::Malformed("too many sources"))
        );
        Ok(())
    }

    #[test]
    fn the_local_chronyd_is_asked_on_both_loopback_addresses() {
        let chrony = Chrony::local();
        assert_eq!(
            chrony.addresses,
            vec![
                SocketAddr::from((Ipv4Addr::LOCALHOST, 323)),
                SocketAddr::from((Ipv6Addr::LOCALHOST, 323)),
            ]
        );
    }

    #[test]
    #[ignore = "needs chrony synced"]
    fn a_synced_chronyd_reports_the_sources_it_could_combine() -> TestResult {
        let report = Chrony::local().report()?;
        println!("{report:?}");
        assert!(report.synced && !report.sources.is_empty());
        Ok(())
    }

    #[test]
    fn a_closed_port_is_unreachable() -> TestResult {
        let deaf = UdpSocket::bind("127.0.0.1:0")?;
        assert!(matches!(
            Chrony::at(vec![deaf.local_addr()?]).tracking(),
            Err(ChronyError::Io(_))
        ));
        assert_eq!(
            Chrony::at(Vec::new()).tracking(),
            Err(ChronyError::Io(io::ErrorKind::NotFound))
        );
        Ok(())
    }
}
