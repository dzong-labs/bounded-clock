use std::{
    cell::{Cell, RefCell},
    collections::VecDeque,
    io::{self, Read, Write},
    net::SocketAddr,
    rc::Rc,
    sync::Arc,
    time::Duration,
};

use super::{Datagrams, Link, Timeouts};

/// What reaches the clock, and how long after the send that asked for it: a
/// datagram or bytes of a stream, or the error a receive fails with.
pub type Arrival = (Duration, io::Result<Vec<u8>>);

/// The far end of a TCP connection: what arrives for the bytes just written.
pub type Peer = Box<dyn FnMut(&[u8]) -> io::Result<Vec<Arrival>> + Send>;

/// The servers of [`Servers::on_network`](crate::Servers::on_network), with no
/// sockets. Each query has its own time, from zero, which only the delays and
/// timeouts of its own exchanges pass, so no real time does.
pub trait Network: Send + Sync + 'static {
    /// What arrives for a request sent to `server`; nothing is a lost packet.
    fn datagram(&self, server: SocketAddr, request: &[u8]) -> io::Result<Vec<Arrival>>;

    /// A connection to `server`. One refused as `TimedOut` takes all the time
    /// it was given.
    fn connect(&self, _server: SocketAddr) -> io::Result<Peer> {
        Err(io::ErrorKind::ConnectionRefused.into())
    }

    /// Whether the lookup of `name` outlasts its deadline. The resolver must
    /// not have returned for such a name, and the name must keep hanging until
    /// it does: a later query waits on the same lookup, without a limit if
    /// this then says it doesn't hang.
    fn hangs(&self, _name: &str) -> bool {
        false
    }
}

pub(crate) struct Virtual {
    network: Arc<dyn Network>,
    passed: Rc<Cell<Duration>>,
}

impl Virtual {
    pub(crate) fn new(network: Arc<dyn Network>) -> Self {
        Self {
            network,
            passed: Rc::default(),
        }
    }

    fn pass(&self, by: Duration) {
        self.passed.set(self.passed.get().saturating_add(by));
    }

    fn wire(&self, peer: Peer) -> Wire {
        Wire {
            passed: self.passed.clone(),
            peer: RefCell::new(peer),
            coming: RefCell::default(),
            wait: Cell::default(),
        }
    }
}

impl Link for Virtual {
    fn now(&self) -> Duration {
        self.passed.get()
    }

    fn udp(&self, server: SocketAddr) -> io::Result<Box<dyn Datagrams + '_>> {
        let network = self.network.clone();
        let peer = Box::new(move |request: &[u8]| network.datagram(server, request));
        Ok(Box::new(self.wire(peer)))
    }

    fn tcp(&self, server: SocketAddr, timeout: Duration) -> io::Result<Box<dyn Timeouts>> {
        match self.network.connect(server) {
            Ok(peer) => Ok(Box::new(self.wire(peer))),
            Err(failed) => {
                if failed.kind() == io::ErrorKind::TimedOut {
                    self.pass(timeout);
                }
                Err(failed)
            }
        }
    }

    fn patience(&self, name: &str, left: Duration) -> Option<Duration> {
        self.network.hangs(name).then(|| {
            self.pass(left);
            Duration::ZERO
        })
    }
}

struct Wire {
    passed: Rc<Cell<Duration>>,
    peer: RefCell<Peer>,
    coming: RefCell<VecDeque<Arrival>>,
    wait: Cell<Duration>,
}

impl Wire {
    fn put(&self, sent: &[u8]) -> io::Result<usize> {
        let arrivals = (self.peer.borrow_mut())(sent)?;
        let now = self.passed.get();
        let mut coming = self.coming.borrow_mut();
        coming.extend(
            arrivals
                .into_iter()
                .map(|(after, bytes)| (now.saturating_add(after), bytes)),
        );
        Ok(sent.len())
    }

    fn arrive(&self, wait: Duration) -> io::Result<Vec<u8>> {
        let now = self.passed.get();
        let until = now.saturating_add(wait);
        let mut coming = self.coming.borrow_mut();
        if let Some((at, bytes)) = coming.pop_front_if(|(at, _)| *at <= until) {
            self.passed.set(at.max(now));
            return bytes;
        }
        self.passed.set(until);
        Err(io::ErrorKind::TimedOut.into())
    }
}

fn fill(buffer: &mut [u8], bytes: &[u8]) -> usize {
    let length = bytes.len().min(buffer.len());
    for (to, from) in buffer.iter_mut().zip(bytes) {
        *to = *from;
    }
    length
}

impl Datagrams for Wire {
    fn send(&self, packet: &[u8]) -> io::Result<usize> {
        let sent = self.put(packet)?;
        let mut coming = self.coming.borrow_mut();
        coming.make_contiguous().sort_by_key(|&(at, _)| at);
        Ok(sent)
    }

    fn recv_within(&self, reply: &mut [u8], wait: Duration) -> io::Result<usize> {
        Ok(fill(reply, &self.arrive(wait)?))
    }
}

impl Timeouts for Wire {
    fn set_timeouts(&self, timeout: Duration) -> io::Result<()> {
        self.wait.set(timeout);
        Ok(())
    }
}

impl Read for Wire {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let mut bytes = self.arrive(self.wait.get())?;
        let length = fill(buffer, &bytes);
        if length < bytes.len() {
            let rest = bytes.split_off(length);
            self.coming
                .borrow_mut()
                .push_front((self.passed.get(), Ok(rest)));
        }
        Ok(length)
    }
}

impl Write for Wire {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        let written = self.put(buffer)?;
        let mut last = Duration::ZERO;
        for (at, _) in self.coming.borrow_mut().iter_mut() {
            last = last.max(*at);
            *at = last;
        }
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TIMES_OUT: u16 = 1;
    const REFUSES: u16 = 2;
    const ECHOES: u16 = 3;
    const DELAYS_THE_FIRST_BYTE: u16 = 4;

    fn ms(millis: u64) -> Duration {
        Duration::from_millis(millis)
    }

    fn server(port: u16) -> SocketAddr {
        SocketAddr::from(([192, 0, 2, 1], port))
    }

    struct Scripted;

    impl Network for Scripted {
        fn datagram(&self, _: SocketAddr, request: &[u8]) -> io::Result<Vec<Arrival>> {
            Ok(vec![
                (ms(30), Ok(vec![2])),
                (ms(10), Ok(request.to_vec())),
                (ms(40), Ok(vec![9, 8])),
            ])
        }

        fn connect(&self, to: SocketAddr) -> io::Result<Peer> {
            match to.port() {
                TIMES_OUT => Err(io::ErrorKind::TimedOut.into()),
                REFUSES => Err(io::ErrorKind::ConnectionRefused.into()),
                DELAYS_THE_FIRST_BYTE => Ok(Box::new(|sent| {
                    let (first, rest) = sent.split_at(1);
                    Ok(vec![
                        (ms(30), Ok(first.to_vec())),
                        (ms(10), Ok(rest.to_vec())),
                    ])
                })),
                _ => Ok(Box::new(|sent| Ok(vec![(ms(10), Ok(sent.to_vec()))]))),
            }
        }

        fn hangs(&self, name: &str) -> bool {
            name == "slow.test:123"
        }
    }

    fn timed_out<T>(result: io::Result<T>) -> bool {
        result.is_err_and(|failed| failed.kind() == io::ErrorKind::TimedOut)
    }

    #[test]
    fn datagrams_arrive_after_their_delays_and_a_wait_passes_no_more() -> io::Result<()> {
        let link = Virtual::new(Arc::new(Scripted));
        let socket = link.udp(server(ECHOES))?;
        socket.send(&[1])?;
        let mut reply = [0; 1];
        assert!(timed_out(socket.recv_within(&mut reply, ms(5))));
        assert_eq!(link.now(), ms(5));
        for (byte, at) in [(1, 10), (2, 30), (9, 40)] {
            assert_eq!(socket.recv_within(&mut reply, ms(100))?, 1);
            assert_eq!((reply, link.now()), ([byte], ms(at)));
        }
        Ok(())
    }

    #[test]
    fn a_stream_is_read_in_parts_and_waits_the_timeout_set() -> io::Result<()> {
        let link = Virtual::new(Arc::new(Scripted));
        let mut stream = link.tcp(server(ECHOES), ms(1_000))?;
        stream.write_all(&[1, 2, 3])?;
        stream.flush()?;
        let mut read = [0; 2];
        stream.set_timeouts(ms(5))?;
        assert!(timed_out(stream.read(&mut read)));
        stream.set_timeouts(ms(100))?;
        assert_eq!((stream.read(&mut read)?, read), (2, [1, 2]));
        assert_eq!((stream.read(&mut read)?, read), (1, [3, 2]));
        assert_eq!(link.now(), ms(10));
        assert!(timed_out(stream.read(&mut read)));
        assert_eq!(link.now(), ms(110));
        Ok(())
    }

    #[test]
    fn a_streams_bytes_arrive_in_the_order_sent() -> io::Result<()> {
        let link = Virtual::new(Arc::new(Scripted));
        let mut stream = link.tcp(server(DELAYS_THE_FIRST_BYTE), ms(1_000))?;
        stream.write_all(&[1, 2])?;
        stream.set_timeouts(ms(100))?;
        let mut read = [0; 1];
        for byte in [1, 2] {
            assert_eq!(stream.read(&mut read)?, 1);
            assert_eq!((read, link.now()), ([byte], ms(30)));
        }
        Ok(())
    }

    #[test]
    fn a_connect_or_lookup_that_times_out_takes_all_its_time() {
        let link = Virtual::new(Arc::new(Scripted));
        assert!(link.tcp(server(REFUSES), ms(100)).is_err());
        assert_eq!(link.now(), Duration::ZERO);
        assert!(link.tcp(server(TIMES_OUT), ms(100)).is_err());
        assert_eq!(link.now(), ms(100));
        assert_eq!(link.patience("fine.test:123", ms(7)), None);
        assert_eq!(link.patience("slow.test:123", ms(7)), Some(Duration::ZERO));
        assert_eq!(link.now(), ms(107));
    }
}
