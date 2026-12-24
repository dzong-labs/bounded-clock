use std::{
    collections::HashMap,
    fmt, io,
    net::{SocketAddr, ToSocketAddrs},
    sync::Arc,
    thread,
    time::{Duration, Instant},
};

use parking_lot::{Condvar, Mutex};

use rustls::{ClientConfig, RootCertStore, pki_types::CertificateDer};

use crate::{ClockError, NtsError, POLL, nts};

pub trait Resolve: Send + Sync {
    fn resolve(&self, server: &str) -> io::Result<Vec<SocketAddr>>;
}

impl<F: Fn(&str) -> io::Result<Vec<SocketAddr>> + Send + Sync> Resolve for F {
    fn resolve(&self, server: &str) -> io::Result<Vec<SocketAddr>> {
        self(server)
    }
}

#[derive(Clone, Copy, Debug)]
struct Dns;

impl Resolve for Dns {
    fn resolve(&self, server: &str) -> io::Result<Vec<SocketAddr>> {
        let addresses: Vec<_> = server.to_socket_addrs()?.collect();
        if addresses.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!("{server} has no address"),
            ));
        }
        Ok(addresses)
    }
}

type Found = Result<Vec<SocketAddr>, (io::ErrorKind, String)>;

const STALE: Duration = POLL;

const MOST: usize = 3;

struct Lookup {
    started: Instant,
    found: Mutex<Option<Found>>,
    finished: Condvar,
}

#[derive(Default)]
struct Running {
    current: Option<Arc<Lookup>>,
    threads: usize,
}

type Names = Arc<Mutex<HashMap<String, Running>>>;

#[derive(Clone)]
pub(crate) struct Lookups {
    pub(crate) resolver: Arc<dyn Resolve>,
    running: Names,
    now: Arc<dyn Fn() -> Instant + Send + Sync>,
}

impl Lookups {
    pub(crate) fn new(resolver: impl Resolve + 'static) -> Self {
        Self {
            resolver: Arc::new(resolver),
            running: Arc::default(),
            now: Arc::new(Instant::now),
        }
    }

    pub(crate) fn resolve_by(
        &self,
        server: &str,
        deadline: Instant,
    ) -> Result<Vec<SocketAddr>, ClockError> {
        let lookup = self.start(server)?;
        Self::wait(&lookup, server, deadline)
    }

    fn wait(
        lookup: &Lookup,
        server: &str,
        deadline: Instant,
    ) -> Result<Vec<SocketAddr>, ClockError> {
        let mut found = lookup.found.lock();
        let left = deadline.saturating_duration_since(Instant::now());
        lookup
            .finished
            .wait_while_for(&mut found, |found| found.is_none(), left);
        match &*found {
            Some(Ok(addresses)) => Ok(addresses.clone()),
            Some(Err((kind, message))) => Err(io::Error::new(*kind, message.clone()).into()),
            None => Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("resolving {server} took too long"),
            )
            .into()),
        }
    }

    fn start(&self, server: &str) -> io::Result<Arc<Lookup>> {
        let now = (self.now)();
        let lookup = {
            let mut running = self.running.lock();
            if let Some(entry) = running.get(server)
                && let Some(lookup) = &entry.current
                && (now.saturating_duration_since(lookup.started) < STALE || entry.threads >= MOST)
            {
                return Ok(lookup.clone());
            }
            let lookup = Arc::new(Lookup {
                started: now,
                found: Mutex::new(None),
                finished: Condvar::new(),
            });
            let entry = running.entry(server.to_owned()).or_default();
            entry.current = Some(lookup.clone());
            entry.threads += 1;
            lookup
        };
        let finish = Finish {
            lookup: lookup.clone(),
            names: self.running.clone(),
            name: server.to_owned(),
            found: None,
        };
        let resolver = self.resolver.clone();
        thread::Builder::new()
            .name("clock-dns".to_owned())
            .spawn(move || {
                let mut finish = finish;
                let found = resolver.resolve(&finish.name);
                finish.found = Some(found.map_err(|failed| (failed.kind(), failed.to_string())));
            })?;
        Ok(lookup)
    }
}

struct Finish {
    lookup: Arc<Lookup>,
    names: Names,
    name: String,
    found: Option<Found>,
}

impl Drop for Finish {
    fn drop(&mut self) {
        let found = self.found.take().unwrap_or_else(|| {
            let reason = if thread::panicking() {
                "the resolver stopped without an answer"
            } else {
                "no thread could be started for the lookup"
            };
            Err((io::ErrorKind::Other, reason.to_owned()))
        });
        *self.lookup.found.lock() = Some(found);
        self.lookup.finished.notify_all();
        let mut names = self.names.lock();
        if let Some(running) = names.get_mut(&self.name) {
            running.threads = running.threads.saturating_sub(1);
            if running
                .current
                .as_ref()
                .is_some_and(|current| Arc::ptr_eq(current, &self.lookup))
            {
                running.current = None;
            }
            if running.threads == 0 {
                names.remove(&self.name);
            }
        }
    }
}

const TIMEOUT: Duration = Duration::from_secs(1);

#[derive(Clone)]
pub(crate) struct Server {
    pub(crate) name: String,
    pub(crate) tls: Option<Arc<ClientConfig>>,
    pub(crate) lookups: Lookups,
    pub(crate) timeout: Duration,
}

#[derive(Clone)]
pub struct Servers {
    pub(crate) list: Vec<Server>,
}

impl Servers {
    pub fn new<S: ToString>(names: impl IntoIterator<Item = S>) -> Self {
        let lookups = Lookups::new(Dns);
        let list = names
            .into_iter()
            .map(|name| Server {
                name: name.to_string(),
                tls: None,
                lookups: lookups.clone(),
                timeout: TIMEOUT,
            })
            .collect();
        Self { list }
    }

    pub fn nts<S: ToString>(hosts: impl IntoIterator<Item = S>) -> Result<Self, ClockError> {
        let mut servers = Self::new(hosts);
        let tls = nts::tls(nts::public_roots())?;
        for server in &mut servers.list {
            server.tls = Some(tls.clone());
        }
        Ok(servers)
    }

    #[cfg(test)]
    pub(crate) fn none() -> Self {
        Self::new(Vec::<String>::new())
    }

    #[must_use]
    pub fn and(mut self, others: Self) -> Self {
        self.list.extend(others.list);
        self
    }

    pub fn trusting_only(mut self, certificate: &[u8]) -> Result<Self, ClockError> {
        let mut roots = RootCertStore::empty();
        roots
            .add(CertificateDer::from(certificate.to_vec()))
            .map_err(NtsError::Certificate)?;
        let pinned = nts::tls(roots)?;
        for tls in self
            .list
            .iter_mut()
            .filter_map(|server| server.tls.as_mut())
        {
            *tls = pinned.clone();
        }
        Ok(self)
    }

    #[must_use]
    pub fn resolving_with(mut self, resolver: impl Resolve + 'static) -> Self {
        let lookups = Lookups::new(resolver);
        for server in &mut self.list {
            server.lookups = lookups.clone();
        }
        self
    }

    #[cfg(feature = "test-util")]
    #[must_use]
    pub fn answering_within(mut self, timeout: Duration) -> Self {
        for server in &mut self.list {
            server.timeout = timeout;
        }
        self
    }
}

impl fmt::Debug for Servers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<&String> = self.list.iter().map(|server| &server.name).collect();
        let nts: Vec<bool> = self
            .list
            .iter()
            .map(|server| server.tls.is_some())
            .collect();
        f.debug_struct("Servers")
            .field("names", &names)
            .field("nts", &nts)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use std::{
        sync::{
            atomic::{AtomicUsize, Ordering},
            mpsc,
        },
        time::Duration,
    };

    use super::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    #[test]
    fn a_name_resolves_to_its_addresses() -> TestResult {
        let addresses = Dns.resolve("127.0.0.1:123")?;
        assert_eq!(addresses, ["127.0.0.1:123".parse()?]);
        assert!(Dns.resolve("no port").is_err());
        Ok(())
    }

    fn timed_out(resolved: Result<Vec<SocketAddr>, ClockError>) -> bool {
        matches!(resolved, Err(ClockError::Io(failed)) if failed.kind() == io::ErrorKind::TimedOut)
    }

    fn hanging(address: SocketAddr) -> (Lookups, Arc<AtomicUsize>, mpsc::Sender<()>) {
        let calls = Arc::new(AtomicUsize::new(0));
        let (release, released) = mpsc::channel::<()>();
        let released = Mutex::new(released);
        let counted = calls.clone();
        let lookups = Lookups::new(move |_: &str| {
            counted.fetch_add(1, Ordering::SeqCst);
            let _ = released.lock().recv();
            Ok(vec![address])
        });
        (lookups, calls, release)
    }

    fn threads(lookups: &Lookups, name: &str) -> usize {
        lookups
            .running
            .lock()
            .get(name)
            .map_or(0, |entry| entry.threads)
    }

    fn settled(lookups: &Lookups) -> bool {
        let gone = Instant::now() + Duration::from_secs(10);
        while !lookups.running.lock().is_empty() && Instant::now() < gone {
            thread::yield_now();
        }
        lookups.running.lock().is_empty()
    }

    #[test]
    fn a_slow_resolver_is_given_up_at_the_deadline() -> TestResult {
        let (slow, _, release) = hanging("10.0.0.4:123".parse()?);
        assert!(timed_out(slow.resolve_by("slow.test:123", Instant::now())));
        drop(release);
        assert!(settled(&slow));
        let fine = Lookups::new(Dns);
        let later = Instant::now() + Duration::from_secs(5);
        assert_eq!(fine.resolve_by("127.0.0.1:9", later)?.len(), 1);
        assert!(matches!(
            fine.resolve_by("no port", later),
            Err(ClockError::Io(_))
        ));
        Ok(())
    }

    #[test]
    fn a_name_has_one_lookup_at_a_time() -> TestResult {
        let address: SocketAddr = "10.0.0.1:123".parse()?;
        let (hung, calls, release) = hanging(address);
        let first = hung.start("hung.test:123")?;
        for _ in 0..3 {
            assert!(Arc::ptr_eq(&first, &hung.start("hung.test:123")?));
        }
        assert_eq!(threads(&hung, "hung.test:123"), 1);
        assert!(!Arc::ptr_eq(&first, &hung.start("other.test:123")?));
        assert_eq!(threads(&hung, "other.test:123"), 1);
        drop(release);
        let later = Instant::now() + Duration::from_secs(10);
        assert_eq!(Lookups::wait(&first, "hung.test:123", later)?, [address]);
        assert!(settled(&hung));
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        Ok(())
    }

    #[test]
    fn a_stuck_lookup_makes_way_for_another_up_to_three() -> TestResult {
        let address: SocketAddr = "10.0.0.3:123".parse()?;
        let (mut hung, calls, release) = hanging(address);
        let time = Arc::new(Mutex::new(Instant::now()));
        let read = time.clone();
        hung.now = Arc::new(move || *read.lock());
        let pass = |by: Duration| *time.lock() += by;
        let name = "hung.test:123";
        let first = hung.start(name)?;
        pass(STALE - Duration::from_nanos(1));
        assert!(Arc::ptr_eq(&first, &hung.start(name)?));
        assert_eq!(threads(&hung, name), 1);
        pass(Duration::from_nanos(1));
        let second = hung.start(name)?;
        assert!(!Arc::ptr_eq(&first, &second));
        assert_eq!(threads(&hung, name), 2);
        pass(STALE);
        let third = hung.start(name)?;
        assert!(!Arc::ptr_eq(&second, &third));
        assert_eq!(threads(&hung, name), 3);
        pass(STALE);
        assert!(Arc::ptr_eq(&third, &hung.start(name)?));
        assert_eq!(threads(&hung, name), 3);
        drop(release);
        let later = Instant::now() + Duration::from_secs(10);
        assert_eq!(Lookups::wait(&third, name, later)?, [address]);
        assert!(settled(&hung));
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic,
        reason = "a resolver that panics must not poison later lookups"
    )]
    fn a_finished_lookup_makes_way_for_a_fresh_one() -> TestResult {
        let calls = Arc::new(AtomicUsize::new(0));
        let counted = calls.clone();
        let lookups = Lookups::new(move |_: &str| {
            if counted.fetch_add(1, Ordering::SeqCst) == 0 {
                panic!("the first lookup");
            }
            Ok(vec![SocketAddr::from(([10, 0, 0, 2], 123))])
        });
        let later = || Instant::now() + Duration::from_secs(5);
        let panicked = lookups.resolve_by("a.test:123", later());
        assert!(
            matches!(panicked, Err(ClockError::Io(failed)) if failed.to_string() == "the resolver stopped without an answer")
        );
        assert!(settled(&lookups));
        assert_eq!(lookups.resolve_by("a.test:123", later())?.len(), 1);
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        Ok(())
    }

    #[test]
    fn a_joined_list_keeps_each_lists_resolver() -> TestResult {
        let elsewhere: SocketAddr = "10.0.0.1:123".parse()?;
        let injected =
            Servers::new(["b.test:123"]).resolving_with(move |_: &str| Ok(vec![elsewhere]));
        let servers = Servers::new(["a.test:123"]).and(injected);
        let local: SocketAddr = "127.0.0.1:123".parse()?;
        for (server, resolved) in servers.list.iter().zip([local, elsewhere]) {
            assert_eq!(
                server.lookups.resolver.resolve("127.0.0.1:123")?,
                [resolved]
            );
        }
        Ok(())
    }

    #[test]
    fn a_resolver_can_be_injected() -> TestResult {
        let elsewhere: SocketAddr = "10.0.0.1:123".parse()?;
        let servers =
            Servers::new(["a.test:123"]).resolving_with(move |_: &str| Ok(vec![elsewhere]));
        let [server] = servers.list.as_slice() else {
            return Err("one server".into());
        };
        assert_eq!(server.lookups.resolver.resolve("a.test:123")?, [elsewhere]);
        assert_eq!(
            format!("{servers:?}"),
            r#"Servers { names: ["a.test:123"], nts: [false], .. }"#
        );
        Ok(())
    }

    #[test]
    fn each_list_keeps_its_own_trust_when_joined() -> TestResult {
        let certificate = rcgen::generate_simple_self_signed(vec!["p.test".to_owned()])?
            .cert
            .der()
            .to_vec();
        let private = Servers::nts(["p.test"])?.trusting_only(&certificate)?;
        let servers = Servers::new(["a:123"])
            .and(private)
            .and(Servers::nts(["q.test"])?);
        let tls: Vec<_> = servers
            .list
            .iter()
            .map(|server| server.tls.as_ref())
            .collect();
        let [plain, Some(pinned), Some(public)] = tls.as_slice() else {
            return Err("a plain server, then two NTS servers".into());
        };
        assert!(plain.is_none());
        assert!(!Arc::ptr_eq(pinned, public));
        let pinned = Servers::new(["a:123"])
            .and(Servers::nts(["q.test"])?)
            .trusting_only(&certificate)?;
        let tls: Vec<_> = pinned
            .list
            .iter()
            .map(|server| server.tls.as_ref())
            .collect();
        let [plain, Some(nts)] = tls.as_slice() else {
            return Err("a plain server, then an NTS server".into());
        };
        assert!(plain.is_none());
        assert!(!Arc::ptr_eq(nts, public));
        Ok(())
    }

    #[test]
    fn nts_servers_join_plain_ones_and_bring_their_tls() -> TestResult {
        let servers = Servers::new(["a:123"]).and(Servers::nts(["b", "c"])?);
        let names: Vec<&str> = servers
            .list
            .iter()
            .map(|server| server.name.as_str())
            .collect();
        assert_eq!(names, ["a:123", "b", "c"]);
        let nts: Vec<bool> = servers
            .list
            .iter()
            .map(|server| server.tls.is_some())
            .collect();
        assert_eq!(nts, [false, true, true]);
        assert!(
            Servers::new(["a:123"])
                .list
                .iter()
                .all(|server| server.tls.is_none())
        );
        assert!(
            Servers::nts(["b"])?
                .trusting_only(b"not a certificate")
                .is_err()
        );
        Ok(())
    }
}
