#[cfg(feature = "test-util")]
pub(crate) mod fake;

use std::{
    io::{self, Read, Write},
    net::{Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream, UdpSocket},
    time::Duration,
};

pub(crate) trait Datagrams {
    fn send(&self, packet: &[u8]) -> io::Result<usize>;

    fn recv_within(&self, reply: &mut [u8], wait: Duration) -> io::Result<usize>;
}

impl Datagrams for UdpSocket {
    fn send(&self, packet: &[u8]) -> io::Result<usize> {
        UdpSocket::send(self, packet)
    }

    fn recv_within(&self, reply: &mut [u8], wait: Duration) -> io::Result<usize> {
        self.set_read_timeout(Some(wait))?;
        self.recv(reply)
    }
}

pub(crate) trait Timeouts: Read + Write {
    fn set_timeouts(&self, timeout: Duration) -> io::Result<()>;
}

impl Timeouts for TcpStream {
    fn set_timeouts(&self, timeout: Duration) -> io::Result<()> {
        self.set_read_timeout(Some(timeout))?;
        self.set_write_timeout(Some(timeout))
    }
}

impl<S: Timeouts + ?Sized> Timeouts for Box<S> {
    fn set_timeouts(&self, timeout: Duration) -> io::Result<()> {
        (**self).set_timeouts(timeout)
    }
}

/// The network one query uses, and the clock its deadlines run on.
pub(crate) trait Link {
    fn now(&self) -> Duration;

    fn udp(&self, server: SocketAddr) -> io::Result<Box<dyn Datagrams + '_>>;

    fn tcp(&self, server: SocketAddr, timeout: Duration) -> io::Result<Box<dyn Timeouts>>;

    /// How long to block on a lookup with `left` to go; `None` is until it ends.
    fn patience(&self, name: &str, left: Duration) -> Option<Duration>;
}

pub(crate) struct Host;

impl Link for Host {
    fn now(&self) -> Duration {
        crate::time::elapsed()
    }

    fn udp(&self, server: SocketAddr) -> io::Result<Box<dyn Datagrams + '_>> {
        let local: SocketAddr = match server {
            SocketAddr::V4(_) => (Ipv4Addr::UNSPECIFIED, 0).into(),
            SocketAddr::V6(_) => (Ipv6Addr::UNSPECIFIED, 0).into(),
        };
        let socket = UdpSocket::bind(local)?;
        socket.connect(server)?;
        Ok(Box::new(socket))
    }

    fn tcp(&self, server: SocketAddr, timeout: Duration) -> io::Result<Box<dyn Timeouts>> {
        Ok(Box::new(TcpStream::connect_timeout(&server, timeout)?))
    }

    fn patience(&self, _: &str, left: Duration) -> Option<Duration> {
        Some(left)
    }
}

#[cfg(test)]
mod tests {
    use std::net::TcpListener;

    use super::*;
    use crate::time::host::{Source, scripted};

    #[test]
    fn a_connections_reads_and_writes_get_the_timeout() -> io::Result<()> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let stream = Box::new(TcpStream::connect(listener.local_addr()?)?);
        let second = Some(Duration::from_secs(1));
        stream.set_timeouts(Duration::from_secs(1))?;
        assert_eq!(
            (stream.read_timeout()?, stream.write_timeout()?),
            (second, second)
        );
        Ok(())
    }

    #[test]
    fn the_hosts_link_reads_instant_and_waits_the_time_left() {
        let reads = [3_000_000_005, 4_001_000_012];
        let (now, asked) = scripted(&reads, || [Host.now(), Host.now()]);
        assert_eq!(now, reads.map(Duration::from_nanos));
        assert_eq!(asked, [Source::Instant; 2]);
        let left = Duration::from_millis(1);
        assert_eq!(Host.patience("a.test:123", left), Some(left));
    }
}
