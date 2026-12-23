//! Read bounded IPFS blocks over HTTPS. Only immutable blocks are cached, and every read checks the CID.
use crate::{
    cache,
    content::{Codec, cid, link_target, valid},
    error::Result,
    http, invalid, need, sys,
};
use std::{
    panic::{AssertUnwindSafe, catch_unwind, resume_unwind},
    sync::{Arc, Mutex, Once, mpsc},
    thread,
    time::Duration,
};

const OURS: &str = "ipfs.winterlock.app";
const DEFAULT: &str = "https://ipfs.winterlock.app,https://ipfs.filebase.io,\
                       https://gateway.pinata.cloud,https://trustless-gateway.link";
/// Before a slow gateway gets company.
const HEAD_START: Duration = Duration::from_secs(1);
/// Blocks that one command keeps in memory.
const REMEMBERED: usize = 16;

/// The verified bytes of a block and their codec.
type Block = (Vec<u8>, Codec);
/// Asks one gateway.
type Fetch = dyn Fn(&str) -> Result<Block> + Send + Sync;

/// Hosts with an optional port, in order.
fn origins(setting: &str) -> Result<Vec<String>> {
    let values: Vec<_> = setting.split(',').collect();
    need!(values.len() <= 4, "ETHOTYPE_GATEWAYS accepts up to four HTTPS origins");
    let mut hosts = Vec::new();
    for value in values {
        let origin = value.strip_prefix("https://").map(|rest| rest.strip_suffix('/').unwrap_or(rest)).unwrap_or("");
        let (host, port) = origin.split_once(':').map_or((origin, None), |(host, port)| (host, Some(port)));
        need!(
            !host.is_empty()
                && host.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'.' || c == b'-')
                && port.is_none_or(|port| (1..=5).contains(&port.len()) && port.bytes().all(|c| c.is_ascii_digit())),
            "Use comma-separated HTTPS origins in ETHOTYPE_GATEWAYS, e.g. https://ipfs.winterlock.app"
        );
        need!(
            port.is_none_or(|port| port.parse::<u16>().is_ok_and(|port| port > 0)),
            "Invalid ETHOTYPE_GATEWAYS origin"
        );
        if !hosts.iter().any(|known| known == origin) {
            hosts.push(origin.to_string());
        }
    }
    Ok(hosts)
}

fn fetch(host: &str, key: &str, codec: Option<Codec>, limit: usize) -> Result<Block> {
    let folder = if codec.is_none() { "ipns" } else { "ipfs" };
    let headers = [("Accept", "application/vnd.ipld.raw"), ("Accept-Encoding", "identity")];
    let (data, root) =
        http::get(&format!("https://{host}/{folder}/{key}?format=raw"), &headers, "X-Ipfs-Roots", limit)?;
    verified(data, &root, key, codec)
}

/// A name supplies only an untrusted index hint. Never use a response header to replace an expected CID,
/// including for the proof itself.
fn verified(data: Vec<u8>, root: &str, key: &str, codec: Option<Codec>) -> Result<Block> {
    let (expected, codec) = match codec {
        Some(codec) => (key, codec),
        None => {
            let codec = [Codec::Dag, Codec::Pb].into_iter().find(|&codec| valid(root, codec));
            (root, codec.ok_or_else(|| invalid!("missing index CID"))?)
        }
    };
    need!(cid(&data, codec) == expected, "CID mismatch");
    Ok((data, codec))
}

/// Say it once per command. The other gateways still deliver the verdict.
fn over_limit() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        sys::progress(&format!(
            "The request limit of {OURS} is reached. For regular use, see Ethotype Cloud at \
             https://ethotype.winterlock.app"
        ))
    });
}

/// Ask gateways in order. A failed or slow one brings in the next. First verified answer wins.
fn race(hosts: &[String], key: &str, head_start: Duration, fetch: Arc<Fetch>, over_limit: &dyn Fn()) -> Result<Block> {
    let (sender, results) = mpsc::channel();
    let mut waiting = hosts.iter().enumerate();
    let (mut running, mut errors) = (0, vec![String::new(); hosts.len()]);
    loop {
        if let Some((index, host)) = waiting.next() {
            let (sender, fetch, host) = (sender.clone(), fetch.clone(), host.clone());
            // Nobody waits for this thread. The command can end while a slow gateway is still answering.
            thread::spawn(move || {
                // The reader below must hear about every outcome.
                let result = catch_unwind(AssertUnwindSafe(|| fetch(&host)));
                let _ = sender.send((index, result));
            });
            running += 1;
        }
        if running == 0 {
            break;
        }
        let result = if waiting.len() > 0 { results.recv_timeout(head_start).ok() } else { results.recv().ok() };
        let Some((index, result)) = result else { continue };
        running -= 1;
        match result.unwrap_or_else(|bug| resume_unwind(bug)) {
            Ok(found) => return Ok(found),
            Err(err) => {
                if hosts[index] == OURS && err.text == "HTTP 429" {
                    over_limit();
                }
                errors[index] = format!("{} ({})", hosts[index], http::escaped(&err.text, 100));
            }
        }
    }
    Err(invalid!(
        "Could not retrieve {key}. {}. Retry, configure ETHOTYPE_GATEWAYS, or set IPFS_PATH for Kubo.",
        errors.join(", ")
    ))
}

/// The blocks that this command used last, by key, codec and limit.
struct Memory(Vec<((String, Codec, usize), Vec<u8>)>);

impl Memory {
    fn get(&mut self, key: &(String, Codec, usize)) -> Option<Vec<u8>> {
        let found = self.0.iter().position(|(known, _)| known == key)?;
        let entry = self.0.remove(found);
        self.0.push(entry);
        self.0.last().map(|(_, data)| data.clone())
    }

    fn put(&mut self, key: (String, Codec, usize), data: Vec<u8>) {
        self.0.push((key, data));
        if self.0.len() > REMEMBERED {
            self.0.remove(0);
        }
    }
}

static MEMORY: Mutex<Memory> = Mutex::new(Memory(Vec::new()));

/// Read one verified block. Without a codec, key is an IPNS name of an index.
pub fn read(key: &str, codec: Option<Codec>, limit: usize) -> Result<(Vec<u8>, Codec)> {
    let hosts = origins(&sys::setting("GATEWAYS").unwrap_or_else(|| DEFAULT.into()))?;
    let ask = || {
        let wanted = key.to_string();
        race(&hosts, key, HEAD_START, Arc::new(move |host| fetch(host, &wanted, codec, limit)), &over_limit)
    };
    match codec {
        Some(codec) if sys::setting("NO_CACHE").as_deref() != Some("1") => {
            let load = || cache::load_block(key, limit);
            Ok((cached(&MEMORY, key, codec, limit, load, |data| cache::save_block(key, data), || Ok(ask()?.0))?, codec))
        }
        _ => ask(),
    }
}

/// Look on the disk, then in memory, then ask. The bytes on the disk are checked before every use.
fn cached(
    memory: &Mutex<Memory>,
    key: &str,
    codec: Codec,
    limit: usize,
    load: impl FnOnce() -> Option<Vec<u8>>,
    save: impl FnOnce(&[u8]),
    ask: impl FnOnce() -> Result<Vec<u8>>,
) -> Result<Vec<u8>> {
    if let Some(data) = load().filter(|data| cid(data, codec) == key) {
        return Ok(data);
    }
    let memory = || memory.lock().unwrap_or_else(|broken| broken.into_inner());
    let entry = (key.to_string(), codec, limit);
    let found = memory().get(&entry);
    let data = match found {
        Some(data) => data,
        None => {
            let data = ask()?;
            memory().put(entry, data.clone());
            data
        }
    };
    save(&data);
    Ok(data)
}

/// Only direct proof links in Ethotype's canonical map or a flat Kubo directory. Names and binary CIDs.
fn records(data: &[u8], codec: Codec) -> Result<Vec<(&[u8], &[u8])>> {
    if codec == Codec::Dag {
        const PREFIX: &[u8] = b"\x66format\x6cpcc-index-v1";
        const SIZE: usize = 102;
        let count = data.len().checked_sub(PREFIX.len() + 1).map_or(0, |rest| rest / SIZE + 1);
        let head = match count {
            1..=23 => vec![0xa0 + count as u8],
            24..=255 => vec![0xb8, count as u8],
            256..=8193 => vec![0xb9, (count >> 8) as u8, count as u8],
            _ => return Err(invalid!("Invalid proof index size")),
        };
        let entries = data
            .strip_prefix(&head[..])
            .and_then(|rest| rest.strip_prefix(PREFIX))
            .filter(|rest| rest.len() == (count - 1) * SIZE)
            .ok_or_else(|| invalid!("Invalid Ethotype proof index"))?;
        return entries
            .chunks(SIZE)
            .map(|entry| map_entry(entry).ok_or_else(|| invalid!("Invalid proof link")))
            .collect();
    }
    // The final Data field is UnixFS Directory. Sharded directories need Kubo.
    let (mut rest, mut found) = (data, Vec::new());
    while let Some(after) = rest.strip_prefix(b"\x12") {
        let (&size, after) = after
            .split_first()
            .filter(|(size, _)| (101..=110).contains(*size))
            .ok_or_else(|| invalid!("Unsupported UnixFS link"))?;
        let (link, after) = after.split_at_checked(size.into()).ok_or_else(|| invalid!("Invalid UnixFS proof link"))?;
        found.push(directory_entry(link).ok_or_else(|| invalid!("Invalid UnixFS proof link"))?);
        rest = after;
    }
    need!(rest == b"\x0a\x02\x08\x01", "Expected a flat UnixFS directory");
    Ok(found)
}

/// Every key is a 59-byte CID string. Every value is a tag-42 link.
fn map_entry(entry: &[u8]) -> Option<(&[u8], &[u8])> {
    let (name, link) = entry.strip_prefix(b"\x78\x3b")?.split_at_checked(59)?;
    Some((name, link.strip_prefix(b"\xd8\x2a\x58\x25\x00")?))
}

/// DAG-PB Links contain Hash, Name, and a varint Tsize.
fn directory_entry(link: &[u8]) -> Option<(&[u8], &[u8])> {
    let (hash, rest) = link.strip_prefix(b"\x0a\x24")?.split_at_checked(36)?;
    let (name, rest) = rest.strip_prefix(b"\x12\x3b")?.split_at_checked(59)?;
    let (last, more) = rest.strip_prefix(b"\x18")?.split_last()?;
    (*last < 0x80 && more.iter().all(|&c| c >= 0x80)).then_some((name, hash))
}

/// Find the proof for key in a proof index.
pub fn lookup(source: &str, codec: Option<Codec>, key: &str, limit: usize) -> Result<Option<String>> {
    let (data, codec) = read(source, codec, limit)?;
    search(&data, codec, key)
}

/// Check the whole index, also after a match.
fn search(data: &[u8], codec: Codec, key: &str) -> Result<Option<String>> {
    let (mut previous, mut result) = (&b""[..], None);
    for (name, binary) in records(data, codec)? {
        need!(
            name > previous && std::str::from_utf8(name).is_ok_and(|name| valid(name, Codec::Raw)),
            "Invalid proof index key"
        );
        previous = name;
        let proof = link_target(binary)?;
        need!(valid(&proof, Codec::Raw), "Expected a raw proof CID");
        if name == key.as_bytes() {
            result = Some(proof);
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::identity::link;
    use std::{cell::Cell, sync::mpsc::Sender, time::Instant};

    const BLOCK: &[u8] = b"block";

    fn hosts(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// Race one.test and two.test. Returns the result and who was asked.
    fn run(
        names: &[&str],
        fetch: impl Fn(&str) -> Result<Vec<u8>> + Send + Sync + 'static,
    ) -> (Result<Block>, Vec<String>, usize) {
        let (asked, order): (Sender<String>, _) = mpsc::channel();
        let key = cid(BLOCK, Codec::Raw);
        let wanted = key.clone();
        let ask = move |host: &str| {
            asked.send(host.to_string()).unwrap();
            verified(fetch(host)?, "", &wanted, Some(Codec::Raw))
        };
        let notices = Cell::new(0);
        let result =
            race(&hosts(names), &key, Duration::from_millis(50), Arc::new(ask), &|| notices.set(notices.get() + 1));
        (result, order.try_iter().collect(), notices.get())
    }

    #[test]
    fn a_slow_gateway_gets_company() {
        let both = ["one.test", "two.test"];
        let slow = |time: u64, other: &'static [u8]| {
            move |host: &str| {
                if host == "two.test" {
                    return Ok(other.to_vec());
                }
                thread::sleep(Duration::from_millis(time));
                Ok(BLOCK.to_vec())
            }
        };
        let start = Instant::now();
        let (found, asked, _) = run(&both, slow(30_000, BLOCK));
        assert_eq!((found.unwrap().0, asked), (BLOCK.to_vec(), hosts(&both)));
        assert!(start.elapsed() < Duration::from_secs(10));
        // A fast wrong answer never beats a slow right one.
        let (found, asked, _) = run(&both, slow(200, b"tampered"));
        assert_eq!((found.unwrap().0, asked), (BLOCK.to_vec(), hosts(&both)));
        // The preferred gateway is the only one asked when it answers in time.
        let (found, asked, _) = run(&both, slow(0, b"tampered"));
        assert_eq!((found.unwrap().0, asked), (BLOCK.to_vec(), hosts(&both[..1])));
    }

    #[test]
    fn errors_name_each_gateway() {
        let (result, asked, notices) = run(&["one.test", "two.test"], |host| match host {
            "one.test" => Err(invalid!("HTTP 429")),
            _ => Err(invalid!("\x1b[2J\n{}", "x".repeat(200))),
        });
        let text = result.unwrap_err().text;
        assert!(text.starts_with(&format!(
            "Could not retrieve {}. one.test (HTTP 429), two.test (\\x1b[2J\\nx",
            cid(BLOCK, Codec::Raw)
        )));
        assert!(text.ends_with("x). Retry, configure ETHOTYPE_GATEWAYS, or set IPFS_PATH for Kubo."));
        assert!(text.len() < 320 && !text.contains(['\x1b', '\n']));
        assert_eq!((asked.len(), notices), (2, 0));
        // Only our own request limit is worth a notice.
        for (status, expected) in [("HTTP 429", 1), ("HTTP 503", 0)] {
            let (found, _, notices) = run(&[OURS, "two.test"], move |host| match host {
                OURS => Err(invalid!("{status}")),
                _ => Ok(BLOCK.to_vec()),
            });
            assert_eq!((found.unwrap().0, notices), (BLOCK.to_vec(), expected));
        }
    }

    #[test]
    #[should_panic(expected = "a bug")]
    fn a_bug_is_reported_instead_of_waiting_forever() {
        let _ = run(&["one.test"], |_| panic!("a bug"));
    }

    #[test]
    fn settings() {
        assert_eq!(origins(DEFAULT).unwrap().len(), 4);
        assert_eq!(origins("https://a.b/,https://a.b,https://c:8443").unwrap(), ["a.b", "c:8443"]);
        for bad in [
            "",
            "http://host",
            "https://",
            "https:///",
            "https://alice@host",
            "https://host/path",
            "https://host//",
            "https://host:99999",
            "https://host:0",
            "https://host:",
            "https://host:+1",
            "https://host:1:2",
            "https://host?key=value",
            "https://host, https://other",
            "https://a\r\nb",
            &["https://one.test"; 5].join(","),
        ] {
            assert!(origins(bad).unwrap_err().text.contains("ETHOTYPE_GATEWAYS"), "{bad}");
        }
    }

    #[test]
    fn every_copy_is_checked() {
        let key = cid(BLOCK, Codec::Dag);
        let memory = Mutex::new(Memory(Vec::new()));
        let read = |disk: Option<&[u8]>, limit, answer: Option<&[u8]>| {
            let (mut asked, mut saved) = (false, false);
            let ask = || {
                asked = true;
                answer.map(<[u8]>::to_vec).ok_or_else(|| invalid!("offline"))
            };
            let load = || disk.map(<[u8]>::to_vec);
            let found = cached(&memory, &key, Codec::Dag, limit, load, |_| saved = true, ask).ok();
            (found.is_some_and(|data| data == BLOCK), asked, saved)
        };
        assert_eq!(read(Some(BLOCK), 9, None), (true, false, false));
        for bad in [Some(&b"tampered"[..]), Some(b""), Some(b"blockx"), None] {
            memory.lock().unwrap().0.clear();
            assert_eq!(read(bad, 9, Some(BLOCK)), (true, true, true));
            assert_eq!(read(bad, 9, None), (true, false, true)); // From memory.
        }
        // A smaller budget is another question.
        assert_eq!(read(None, 8, None), (false, true, false));
        for limit in 10..10 + REMEMBERED {
            assert!(read(None, limit, Some(BLOCK)).0);
        }
        assert_eq!(memory.lock().unwrap().0.len(), REMEMBERED);
        assert_eq!(read(None, 9, None), (false, true, false));
    }

    #[test]
    fn a_mutable_name_is_only_a_hint() {
        for codec in [Codec::Dag, Codec::Pb] {
            assert_eq!(verified(BLOCK.to_vec(), &cid(BLOCK, codec), "k51", None).unwrap().1, codec);
        }
        for (root, reason) in [
            ("", "missing index CID"),
            (&cid(BLOCK, Codec::Raw), "missing index CID"),
            (&[cid(BLOCK, Codec::Dag), cid(BLOCK, Codec::Dag)].join(", "), "missing index CID"),
            (&cid(b"other", Codec::Dag), "CID mismatch"),
        ] {
            assert_eq!(verified(BLOCK.to_vec(), root, "k51", None).unwrap_err().text, reason);
        }
        // The header never replaces an expected CID.
        let key = cid(b"other", Codec::Raw);
        assert!(verified(BLOCK.to_vec(), &cid(BLOCK, Codec::Raw), &key, Some(Codec::Raw)).is_err());
    }

    /// Sorted keys with the links that they point to.
    fn index(entries: &[(String, Vec<u8>)]) -> Vec<u8> {
        let count = entries.len() + 1;
        let mut out = match count {
            ..24 => vec![0xa0 + count as u8],
            24..256 => vec![0xb8, count as u8],
            _ => vec![0xb9, (count >> 8) as u8, count as u8],
        };
        out.extend(b"\x66format\x6cpcc-index-v1");
        for (key, link) in entries {
            out.extend([&b"\x78\x3b"[..], key.as_bytes(), link].concat());
        }
        out
    }

    fn directory(entries: &[(String, Vec<u8>)], size: &[u8]) -> Vec<u8> {
        let mut out = vec![];
        for (key, link) in entries {
            let entry = [&b"\x0a\x24"[..], &link[5..], b"\x12\x3b", key.as_bytes(), b"\x18", size].concat();
            out.extend([&[0x12, entry.len() as u8][..], &entry].concat());
        }
        out.extend(b"\x0a\x02\x08\x01");
        out
    }

    #[test]
    fn indexes() {
        let proof = cid(b"proof", Codec::Raw);
        let mut entries: Vec<_> = (0..8193).map(|n: u32| (cid(&n.to_be_bytes(), Codec::Raw), link(&proof))).collect();
        entries.sort();
        for count in [1, 22, 23, 254, 255, 256, 8192] {
            let data = index(&entries[..count]);
            assert_eq!(search(&data, Codec::Dag, &entries[count - 1].0).unwrap(), Some(proof.clone()), "{count}");
            assert_eq!(search(&data, Codec::Dag, &entries[count].0).unwrap(), None);
        }
        assert_eq!(search(&index(&[]), Codec::Dag, &proof).unwrap(), None);
        assert_eq!(search(&index(&entries), Codec::Dag, &proof).unwrap_err().text, "Invalid proof index size");
        for size in [&b"\x05"[..], b"\x80\x01", b"\xff\xff\xff\xff\x01"] {
            let data = directory(&entries[..3], size);
            assert_eq!(search(&data, Codec::Pb, &entries[1].0).unwrap(), Some(proof.clone()));
        }
        assert_eq!(search(&directory(&[], b""), Codec::Pb, &proof).unwrap(), None);
    }

    #[test]
    fn malformed_indexes() {
        let (key, proof) = (cid(b"key", Codec::Raw), cid(b"proof", Codec::Raw));
        let entry = |key: &str, target: &str| (key.to_string(), link(target));
        let good = index(&[entry(&key, &proof)]);
        assert!(search(&good, Codec::Dag, &key).is_ok());
        let mut wrong_count = good.clone();
        wrong_count[0] = 0xa3;
        let mut wrong_tag = good.clone();
        let tag = good.len() - 41;
        wrong_tag[tag] = 0xd9;
        for bad in [
            good[..good.len() - 1].to_vec(),
            [&good[..], b"x"].concat(),
            [b"x", &good[..]].concat(),
            replaced(&good, b"v1", b"v2"),
            wrong_count,
            wrong_tag,
            index(&[entry(&key, &proof), entry(&key, &proof)]),
            index(&[entry(&key, &cid(b"rule", Codec::Dag))]),
            index(&[entry(&cid(b"key", Codec::Dag), &proof)]),
            index(&[entry(&"x".repeat(59), &proof)]),
            vec![],
            vec![0xa1],
        ] {
            assert!(search(&bad, Codec::Dag, &key).is_err());
        }
        let good = directory(&[entry(&key, &proof)], b"\x05");
        for cut in 0..good.len() {
            assert!(search(&good[..cut], Codec::Pb, &key).is_err());
        }
        for bad in [
            [&good[..], b"x"].concat(),
            directory(&[entry(&key, &proof)], b""),
            directory(&[entry(&key, &proof)], b"\x05\x05"),
            directory(&[entry(&key, &proof)], b"\x80"),
            directory(&[entry(&key, &proof)], &[0x80; 11]),
            directory(&[entry(&key, &proof), entry(&key, &proof)], b"\x05"),
            replaced(&good, b"\x08\x01", b"\x08\x02"),
        ] {
            assert!(search(&bad, Codec::Pb, &key).is_err());
        }
    }

    fn replaced(data: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
        let at = data.windows(from.len()).position(|part| part == from).unwrap();
        [&data[..at], to, &data[at + from.len()..]].concat()
    }
}
