//! Validate one TXT record from the DNS root down, for systems without a working BIND delv.
//!
//! Only a positive answer with an unbroken chain of signatures counts. Anything else, including an
//! algorithm or a layout this file does not know, is refused. The resolver is never trusted.
use crate::{content, error::Result, invalid, need};
use ring::{
    digest, rand,
    rand::SecureRandom,
    signature::{self, RsaParameters, RsaPublicKeyComponents, UnparsedPublicKey, VerificationAlgorithm},
};
use std::{
    collections::BTreeSet,
    io::{Read, Write},
    net::{TcpStream, ToSocketAddrs},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

const TXT: u16 = 16;
const DS: u16 = 43;
const RRSIG: u16 = 46;
const DNSKEY: u16 = 48;
/// SHA-256 of the root zone's keys, https://data.iana.org/root-anchors/root-anchors.xml
const ROOT: [(u16, &str); 2] = [
    (20326, "e06d44b80b8f1d39a95c0b0d7c65d08458e880409bbc683457104237c7f8ec8d"),
    (38696, "683d2d0acb8c9b712a1948b27f741219298d0a450d612c483af444a4c0fb2b16"),
];
const TIMEOUT: Duration = Duration::from_secs(12);
/// Many routers never answer over TCP. Move on to the next resolver.
const CONNECT: Duration = Duration::from_secs(3);
const MAX_KEYS: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Validated,
    /// Without any signature. Nothing proves that the domain has none.
    Unsigned,
    /// Not proved either.
    Missing,
}

/// Lowercase labels. The root has none.
type Name = Vec<Vec<u8>>;

struct Signature {
    covers: u16,
    algorithm: u8,
    labels: u8,
    ttl: [u8; 4],
    expires: u32,
    starts: u32,
    tag: u16,
    signer: Name,
    value: Vec<u8>,
    /// Everything before the value. The signature covers it.
    head: Vec<u8>,
}

/// The requested records in their canonical order, and their signatures.
#[derive(Default)]
struct Reply {
    records: BTreeSet<Vec<u8>>,
    signatures: Vec<Signature>,
}

/// The digest of a trusted key, from the parent zone or this file.
struct Anchor {
    tag: u16,
    algorithm: u8,
    digest_type: u8,
    digest: Vec<u8>,
}

fn roots() -> Vec<Anchor> {
    let anchor = |&(tag, digest): &(u16, &str)| {
        Some(Anchor { tag, algorithm: 8, digest_type: 2, digest: content::unhex(digest.as_bytes())? })
    };
    ROOT.iter().filter_map(anchor).collect()
}

fn labels(text: &str) -> Result<Name> {
    let name: Name = text.trim_end_matches('.').split('.').map(|label| label.to_ascii_lowercase().into()).collect();
    need!(
        text.is_ascii() && name.iter().all(|label| (1..=63).contains(&label.len())) && wire(&name).len() <= 255,
        "Invalid name"
    );
    Ok(name)
}

fn wire(name: &[Vec<u8>]) -> Vec<u8> {
    let mut out: Vec<u8> = name.iter().flat_map(|label| [&[label.len() as u8], &label[..]].concat()).collect();
    out.push(0);
    out
}

/// The next bytes of a message.
fn take<'a>(data: &'a [u8], pos: &mut usize, size: usize) -> Result<&'a [u8]> {
    let part = data.get(*pos..).and_then(|rest| rest.get(..size)).ok_or_else(|| invalid!("Truncated record"))?;
    *pos += size;
    Ok(part)
}

fn short(data: &[u8], pos: &mut usize) -> Result<u16> {
    Ok(take(data, pos, 2)?.iter().fold(0, |sum, &byte| sum << 8 | u16::from(byte)))
}

fn long(data: &[u8], pos: &mut usize) -> Result<u32> {
    Ok(take(data, pos, 4)?.iter().fold(0, |sum, &byte| sum << 8 | u32::from(byte)))
}

/// Read a name. Pointers may only go backwards, and no honest name needs many.
fn read_name(data: &[u8], pos: &mut usize, compressed: bool) -> Result<Name> {
    let (mut name, mut at, mut limit, mut end) = (Name::new(), *pos, *pos, None);
    for _ in 0..256 {
        let size = take(data, &mut at, 1)?[0];
        if size >= 0xc0 && compressed {
            let target = usize::from(size & 0x3f) << 8 | usize::from(take(data, &mut at, 1)?[0]);
            need!(target < limit, "Invalid name pointer");
            end = end.or(Some(at));
            (at, limit) = (target, target);
            continue;
        }
        need!(size <= 63, "Invalid name");
        let label = take(data, &mut at, size.into())?;
        if size == 0 {
            need!(wire(&name).len() <= 255, "Name too long");
            *pos = end.unwrap_or(at);
            return Ok(name);
        }
        name.push(label.to_ascii_lowercase());
    }
    Err(invalid!("Too many steps in one name"))
}

/// Return the requested records and their signatures from one reply.
fn parse(message: &[u8], ident: u16, name: &[Vec<u8>], kind: u16) -> Result<Reply> {
    let mut pos = 0;
    let (got, flags) = (short(message, &mut pos)?, short(message, &mut pos)?);
    let (questions, answers) = (short(message, &mut pos)?, short(message, &mut pos)?);
    take(message, &mut pos, 4)?;
    need!(got == ident && flags & 0x8000 != 0 && flags & 0x7a00 == 0 && questions == 1, "Unexpected reply");
    need!([0, 3].contains(&(flags & 15)), "The resolver reported an error");
    let asked = read_name(message, &mut pos, true)?;
    need!(
        asked == name && short(message, &mut pos)? == kind && short(message, &mut pos)? == 1,
        "Reply to another question"
    );
    let mut reply = Reply::default();
    for _ in 0..answers {
        let owner = read_name(message, &mut pos, true)?;
        let (rtype, class) = (short(message, &mut pos)?, short(message, &mut pos)?);
        take(message, &mut pos, 4)?;
        let size = short(message, &mut pos)?;
        let data = take(message, &mut pos, size.into())?;
        if owner != name || class != 1 {
            continue;
        }
        if rtype == kind {
            reply.records.insert(data.to_vec());
        } else if rtype == RRSIG && size > 18 && data.starts_with(&kind.to_be_bytes()) {
            reply.signatures.push(signature(data)?);
        }
    }
    Ok(reply)
}

fn signature(data: &[u8]) -> Result<Signature> {
    let mut pos = 0;
    let covers = short(data, &mut pos)?;
    let [algorithm, labels] = short(data, &mut pos)?.to_be_bytes();
    let ttl = long(data, &mut pos)?.to_be_bytes();
    let (expires, starts, tag) = (long(data, &mut pos)?, long(data, &mut pos)?, short(data, &mut pos)?);
    let fixed = &data[..pos];
    let signer = read_name(data, &mut pos, false)?;
    let head = [fixed, &wire(&signer)].concat();
    Ok(Signature { covers, algorithm, labels, ttl, expires, starts, tag, signer, value: data[pos..].to_vec(), head })
}

fn tag(key: &[u8]) -> u16 {
    let total: u32 =
        key.iter().enumerate().map(|(i, &byte)| if i % 2 == 0 { u32::from(byte) << 8 } else { byte.into() }).sum();
    (total + (total >> 16)) as u16
}

/// key and value as they appear in DNSKEY and RRSIG records.
fn verify(algorithm: u8, key: &[u8], message: &[u8], value: &[u8]) -> bool {
    match algorithm {
        8 => rsa(&signature::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY, key, message, value),
        10 => rsa(&signature::RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY, key, message, value),
        13 => ecdsa(&signature::ECDSA_P256_SHA256_FIXED, key, message, value),
        14 => ecdsa(&signature::ECDSA_P384_SHA384_FIXED, key, message, value),
        _ => false,
    }
}

/// Real zones still sign with keys of 1024 bits, also under algorithm 10.
fn rsa(kind: &RsaParameters, key: &[u8], message: &[u8], value: &[u8]) -> bool {
    let (size, rest) = match key {
        [0, high, low, rest @ ..] => (u16::from_be_bytes([*high, *low]).into(), rest),
        [size, rest @ ..] => (usize::from(*size), rest),
        [] => return false,
    };
    let Some((e, n)) = rest.split_at_checked(size) else { return false };
    let plain = |number: &[u8]| number.iter().skip_while(|&&byte| byte == 0).copied().collect::<Vec<u8>>();
    let (e, n) = (plain(e), plain(n));
    let bits = 8 * n.len() - n.first().map_or(0, |byte| byte.leading_zeros() as usize);
    (1024..=4096).contains(&bits) && RsaPublicKeyComponents { n, e }.verify(kind, message, value).is_ok()
}

fn ecdsa(kind: &'static dyn VerificationAlgorithm, key: &[u8], message: &[u8], value: &[u8]) -> bool {
    // 4 marks an uncompressed point.
    UnparsedPublicKey::new(kind, [&[4], key].concat()).verify(message, value).is_ok()
}

type Ask<'a> = dyn Fn(&[Vec<u8>], u16) -> Result<Reply> + 'a;

/// How to reach the resolver, the time and the keys to start from.
struct Chain<'a> {
    ask: &'a Ask<'a>,
    now: u64,
    roots: Vec<Anchor>,
}

impl Chain<'_> {
    /// Does a key of this zone sign exactly these records?
    fn signed(
        &self,
        name: &[Vec<u8>],
        kind: u16,
        reply: &Reply,
        zone: &Name,
        keys: &BTreeSet<Vec<u8>>,
    ) -> Result<bool> {
        let mut attempts = 0;
        for sig in &reply.signatures {
            // A label count below the name's would be a wildcard, which needs a second proof. Refuse it.
            if sig.signer != *zone
                || sig.covers != kind
                || usize::from(sig.labels) != name.len()
                || !(u64::from(sig.starts)..=u64::from(sig.expires)).contains(&self.now)
            {
                continue;
            }
            let owner = [&wire(name)[..], &kind.to_be_bytes(), &[0, 1], &sig.ttl].concat();
            let mut message = sig.head.clone();
            for data in &reply.records {
                message.extend([&owner[..], &(data.len() as u16).to_be_bytes(), data].concat());
            }
            for key in keys {
                let [high, low, protocol, algorithm, value @ ..] = &key[..] else { continue };
                let flags = u16::from_be_bytes([*high, *low]);
                // Zone key, not revoked.
                if flags & 0x100 == 0
                    || flags & 0x80 != 0
                    || *protocol != 3
                    || *algorithm != sig.algorithm
                    || tag(key) != sig.tag
                {
                    continue;
                }
                attempts += 1;
                need!(attempts <= 8, "Too many signatures");
                if verify(*algorithm, value, &message, &sig.value) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Return the zone's keys after checking every delegation from the root.
    fn keys(&self, zone: &Name) -> Result<BTreeSet<Vec<u8>>> {
        let delegated: Vec<Anchor>;
        let trusted = if zone.is_empty() {
            &self.roots
        } else {
            let reply = (self.ask)(zone, DS)?;
            let parent = above(zone, &reply.signatures, true)?;
            need!((1..=MAX_KEYS).contains(&reply.records.len()), "No delegation or too many records");
            need!(self.signed(zone, DS, &reply, &parent, &self.keys(&parent)?)?, "Broken delegation");
            let anchor = |data: &Vec<u8>| match &data[..] {
                [high, low, algorithm, digest_type, digest @ ..] if !digest.is_empty() => Some(Anchor {
                    tag: u16::from_be_bytes([*high, *low]),
                    algorithm: *algorithm,
                    digest_type: *digest_type,
                    digest: digest.to_vec(),
                }),
                _ => None,
            };
            delegated = reply.records.iter().filter_map(anchor).collect();
            &delegated
        };
        let mut reply = (self.ask)(zone, DNSKEY)?;
        reply.records.retain(|key| key.len() > 4);
        need!(reply.records.len() <= MAX_KEYS, "Too many keys");
        let matches = |key: &&Vec<u8>| {
            trusted.iter().any(|anchor| {
                let kind = match anchor.digest_type {
                    2 => &digest::SHA256,
                    4 => &digest::SHA384,
                    _ => return false,
                };
                key.get(3) == Some(&anchor.algorithm)
                    && tag(key) == anchor.tag
                    && digest::digest(kind, &[&wire(zone), &key[..]].concat()).as_ref() == anchor.digest
            })
        };
        let entry = reply.records.iter().filter(matches).cloned().collect();
        need!(self.signed(zone, DNSKEY, &reply, zone, &entry)?, "Unverified zone keys");
        Ok(reply.records)
    }

    fn lookup(&self, query: &str) -> Result<(Status, Vec<String>)> {
        let name = labels(query)?;
        let reply = (self.ask)(&name, TXT)?;
        if reply.records.is_empty() {
            return Ok((Status::Missing, vec![]));
        }
        let lines = reply.records.iter().map(|data| text(query, data)).collect::<Result<_>>()?;
        if reply.signatures.is_empty() {
            return Ok((Status::Unsigned, lines));
        }
        let zone = above(&name, &reply.signatures, false)?;
        need!(self.signed(&name, TXT, &reply, &zone, &self.keys(&zone)?)?, "Invalid signature");
        Ok((Status::Validated, lines))
    }
}

/// The zone that signed for this name.
fn above(name: &[Vec<u8>], signatures: &[Signature], strict: bool) -> Result<Name> {
    let zone = &signatures.first().ok_or_else(|| invalid!("Missing signature"))?.signer;
    need!(name.ends_with(zone) && !(strict && zone.len() == name.len()), "Signed by an unrelated zone");
    Ok(zone.clone())
}

fn left(deadline: Instant) -> Result<Duration> {
    let left = deadline.saturating_duration_since(Instant::now());
    need!(!left.is_zero(), "Timed out");
    Ok(left)
}

fn connect(server: &str, deadline: Instant) -> Result<TcpStream> {
    let mut stream = Err(invalid!("No address"));
    for address in (server, 53).to_socket_addrs()? {
        stream = TcpStream::connect_timeout(&address, left(deadline)?.min(CONNECT)).map_err(Into::into);
        if stream.is_ok() {
            break;
        }
    }
    stream
}

fn exchange(mut stream: TcpStream, deadline: Instant, name: &[Vec<u8>], kind: u16) -> Result<Reply> {
    let mut ident = [0; 2];
    rand::SystemRandom::new().fill(&mut ident).map_err(|_| invalid!("No random numbers"))?;
    // Recursion desired, plus an EDNS record that requests signatures.
    let start = [&ident[..], b"\x01\0\0\x01\0\0\0\0\0\x01"].concat();
    let end = b"\0\x01\0\0\x29\x04\xd0\0\0\x80\0\0\0";
    let query = [&start[..], &wire(name), &kind.to_be_bytes(), end].concat();
    stream.set_write_timeout(Some(left(deadline)?.min(CONNECT)))?;
    stream.write_all(&[&(query.len() as u16).to_be_bytes(), &query[..]].concat())?;
    let (mut data, mut chunk) = (Vec::new(), [0; 4096]);
    loop {
        if let [high, low, message @ ..] = &data[..]
            && let Some(message) = message.get(..u16::from_be_bytes([*high, *low]).into())
        {
            return parse(message, u16::from_be_bytes(ident), name, kind);
        }
        stream.set_read_timeout(Some(left(deadline)?))?;
        let size = stream.read(&mut chunk)?;
        need!(size > 0, "Truncated reply");
        data.extend(&chunk[..size]);
    }
}

/// One record in delv's notation, so that both paths share the same strict reader.
fn text(name: &str, data: &[u8]) -> Result<String> {
    let (mut out, mut pos) = (format!("{name} TXT"), 0);
    while pos < data.len() {
        let size = take(data, &mut pos, 1)?[0];
        out.push_str(" \"");
        for &byte in take(data, &mut pos, size.into())? {
            match byte {
                b'"' | b'\\' | ..32 | 127.. => out.push_str(&format!("\\{byte:03}")),
                _ => out.push(byte.into()),
            }
        }
        out.push('"');
    }
    Ok(out)
}

/// The first resolver of this system.
pub fn system_resolver() -> Option<String> {
    let mut data = Vec::new();
    std::fs::File::open("/etc/resolv.conf").ok()?.take(1 << 16).read_to_end(&mut data).ok()?;
    nameserver(&String::from_utf8_lossy(&data))
}

fn nameserver(text: &str) -> Option<String> {
    text.split('\n').find_map(|line| {
        let rest = line.trim_start_matches([' ', '\t']).strip_prefix("nameserver")?;
        rest.starts_with([' ', '\t']).then(|| rest.split_whitespace().next().map(String::from))?
    })
}

/// Return the records with their status, or None if the answer cannot be verified.
/// Without a server, ask this machine, as other programs do.
pub fn lookup(query: &str, server: Option<&str>) -> Option<(Status, Vec<String>)> {
    let deadline = Instant::now() + TIMEOUT;
    let ask =
        |name: &[Vec<u8>], kind| exchange(connect(server.unwrap_or("localhost"), deadline)?, deadline, name, kind);
    let now = SystemTime::now().duration_since(UNIX_EPOCH).ok()?.as_secs();
    Chain { ask: &ask, now, roots: roots() }.lookup(query).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json;
    use ring::{
        rsa::{KeyPair, KeyPairComponents, PublicKeyComponents},
        signature::{RSA_PKCS1_SHA256, RSA_PKCS1_SHA512},
    };
    use serde_json::{Value, json};
    use std::collections::BTreeMap;

    const NOW: u64 = 1_800_000_000;
    const DOMAIN: &str = "_dnslink.pcc.example.org.";

    fn data(name: &str) -> Value {
        let path = format!("{}/tests/data/{name}", env!("CARGO_MANIFEST_DIR"));
        json::parse(&std::fs::read(path).unwrap()).unwrap()
    }

    fn base64(value: &Value) -> Vec<u8> {
        const DIGITS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let (mut out, mut buffer, mut bits) = (vec![], 0u32, 0);
        for byte in value.as_str().unwrap().trim_end_matches('=').bytes() {
            buffer = buffer << 6 | DIGITS.iter().position(|&digit| digit == byte).unwrap() as u32;
            bits += 6;
            if bits >= 8 {
                bits -= 8;
                out.push((buffer >> bits) as u8);
            }
        }
        out
    }

    fn name(text: &str) -> Name {
        text.split('.').filter(|label| !label.is_empty()).map(|label| label.into()).collect()
    }

    /// Signs like the owner of a zone.
    struct Key {
        pair: KeyPair,
        algorithm: u8,
        record: Vec<u8>,
    }

    impl Key {
        fn new(i: usize, flags: u16, algorithm: u8) -> Self {
            let keys = data("rsa-test-keys.json");
            let part = |name: &str| content::unhex(keys[i][name].as_str().unwrap().as_bytes()).unwrap();
            let public_key = PublicKeyComponents { n: part("n"), e: part("e") };
            let (d, p, q) = (part("d"), part("p"), part("q"));
            let pair = KeyPairComponents { public_key, d, p, q, dP: part("dP"), dQ: part("dQ"), qInv: part("qInv") };
            let pair = KeyPair::from_components(&pair).unwrap();
            let record = [&flags.to_be_bytes()[..], &[3, algorithm, 3, 1, 0, 1], &part("n")].concat();
            Self { pair, algorithm, record }
        }

        fn anchor(&self, zone: &str) -> Anchor {
            let digest = digest::digest(&digest::SHA256, &[&wire(&name(zone)), &self.record[..]].concat());
            Anchor { tag: tag(&self.record), algorithm: self.algorithm, digest_type: 2, digest: digest.as_ref().into() }
        }

        fn ds(&self, zone: &str) -> Vec<u8> {
            let anchor = self.anchor(zone);
            [&anchor.tag.to_be_bytes()[..], &[anchor.algorithm, 2], &anchor.digest].concat()
        }
    }

    /// What an attacker may change in a signature.
    #[derive(Clone, Copy)]
    struct Fields {
        labels: Option<u8>,
        starts: u64,
        ends: u64,
        algorithm: Option<u8>,
    }

    const HONEST: Fields = Fields { labels: None, starts: NOW - 10, ends: NOW + 10, algorithm: None };

    fn sign(key: &Key, owner: &str, kind: u16, records: &[&[u8]], zone: &str, fields: Fields) -> Vec<u8> {
        let owner = name(owner);
        let labels = fields.labels.unwrap_or(owner.len() as u8);
        let head = [
            &kind.to_be_bytes()[..],
            &[fields.algorithm.unwrap_or(key.algorithm), labels],
            &300u32.to_be_bytes(),
            &(fields.ends as u32).to_be_bytes(),
            &(fields.starts as u32).to_be_bytes(),
            &tag(&key.record).to_be_bytes(),
            &wire(&name(zone)),
        ]
        .concat();
        let mut message = head.clone();
        for data in records.iter().collect::<BTreeSet<_>>() {
            message.extend(row(&owner, kind, data));
        }
        let scheme = if key.algorithm == 8 { &RSA_PKCS1_SHA256 } else { &RSA_PKCS1_SHA512 };
        let mut value = vec![0; key.pair.public().modulus_len()];
        key.pair.sign(scheme, &rand::SystemRandom::new(), &message, &mut value).unwrap();
        [head, value].concat()
    }

    fn row(owner: &[Vec<u8>], kind: u16, data: &[u8]) -> Vec<u8> {
        let size = (data.len() as u16).to_be_bytes();
        [&wire(owner)[..], &kind.to_be_bytes(), &[0, 1], &300u32.to_be_bytes(), &size, data].concat()
    }

    fn message(owner: &str, kind: u16, rows: &[(&str, u16, &[u8])]) -> Vec<u8> {
        let mut out = vec![0, 0, 0x81, 0x80, 0, 1, 0, rows.len() as u8, 0, 0, 0, 0];
        out.extend([&wire(&name(owner))[..], &kind.to_be_bytes(), &[0, 1]].concat());
        rows.iter().for_each(|(owner, kind, data)| out.extend(row(&name(owner), *kind, data)));
        out
    }

    /// root, org and example.org, and the unrelated evil.org under the same parent.
    struct World {
        root: Key,
        org: Key,
        zone: Key,
        evil: Key,
        replies: BTreeMap<(Name, u16), Vec<u8>>,
    }

    const NAME: &str = "_dnslink.pcc.example.org";
    const ZONE: &str = "example.org";
    const EVIL: &str = "evil.org";
    const BAD: &[u8] = b"\x03bad";
    const GOOD: &[u8] = b"\x04good";

    impl World {
        fn new(algorithm: u8) -> Self {
            let [root, org, zone, evil] = std::array::from_fn(|i| Key::new(i, 257, algorithm));
            let mut replies = BTreeMap::new();
            let mut put = |owner: &str, kind, record: &[u8], key: &Key, zone: &str| {
                let sig = sign(key, owner, kind, &[record], zone, HONEST);
                replies
                    .insert((name(owner), kind), message(owner, kind, &[(owner, kind, record), (owner, RRSIG, &sig)]));
            };
            for (owner, key) in [("", &root), ("org", &org), (ZONE, &zone), (EVIL, &evil)] {
                put(owner, DNSKEY, &key.record, key, owner);
            }
            for (owner, key, parent, signer) in
                [("org", &org, "", &root), (ZONE, &zone, "org", &org), (EVIL, &evil, "org", &org)]
            {
                put(owner, DS, &key.ds(owner), signer, parent);
            }
            put(NAME, TXT, GOOD, &zone, ZONE);
            Self { root, org, zone, evil, replies }
        }

        fn put(&mut self, owner: &str, kind: u16, records: &[&[u8]], key: &Key, zone: &str) {
            self.put_with(owner, kind, records, key, zone, HONEST);
        }

        fn put_with(&mut self, owner: &str, kind: u16, records: &[&[u8]], key: &Key, zone: &str, fields: Fields) {
            self.reply(owner, kind, records, &[&sign(key, owner, kind, records, zone, fields)]);
        }

        fn reply(&mut self, owner: &str, kind: u16, records: &[&[u8]], signatures: &[&[u8]]) {
            let mut rows: Vec<_> = records.iter().map(|data| (owner, kind, *data)).collect();
            rows.extend(signatures.iter().map(|data| (owner, RRSIG, *data)));
            self.replies.insert((name(owner), kind), message(owner, kind, &rows));
        }

        fn lookup(&self) -> Result<(Status, Vec<String>)> {
            let ask = |name: &[Vec<u8>], kind| parse(&self.replies[&(name.to_vec(), kind)], 0, name, kind);
            Chain { ask: &ask, now: NOW, roots: vec![self.root.anchor("")] }.lookup(DOMAIN)
        }
    }

    fn txt(value: &str) -> Vec<String> {
        vec![format!("{DOMAIN} TXT \"{value}\"")]
    }

    #[test]
    fn recorded_answer_from_the_real_root() {
        let recorded = data("dnssec-winterlock.json");
        let answer = vec![recorded["answer"].as_str().unwrap().to_string()];
        let replies: BTreeMap<String, Vec<u8>> =
            recorded["replies"].as_object().unwrap().iter().map(|(key, value)| (key.clone(), base64(value))).collect();
        let run = |replies: &BTreeMap<String, Vec<u8>>, now| {
            let ask = |name: &[Vec<u8>], kind| {
                let labels: Vec<_> = name.iter().map(|label| String::from_utf8_lossy(label)).collect();
                parse(&replies[&format!("{}. {kind}", labels.join("."))], 0, name, kind)
            };
            Chain { ask: &ask, now, roots: roots() }.lookup("_dnslink.pcc.winterlock.app.")
        };
        let now = recorded["now"].as_u64().unwrap();
        assert_eq!(run(&replies, now).unwrap(), (Status::Validated, answer.clone()));
        for when in [0, now + 365 * 86400, (1 << 32) + now] {
            assert!(run(&replies, when).is_err());
        }
        // No change to any reply may alter what counts as validated.
        let mut state = 1u64;
        let mut random = |below: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % below
        };
        let mut refused = 0;
        for _ in 0..2000 {
            let mut changed = replies.clone();
            let data = changed.values_mut().nth(random(replies.len())).unwrap();
            for _ in 0..[1, 1, 2, 5][random(4)] {
                let at = random(data.len());
                data[at] = random(256) as u8;
            }
            if random(5) == 0 {
                data.truncate(random(data.len()));
            }
            match run(&changed, now) {
                Ok((Status::Validated, lines)) => assert_eq!(lines, answer),
                _ => refused += 1,
            }
        }
        assert!(refused > 1000);
    }

    #[test]
    fn an_invented_hierarchy_accepts_only_its_own_signatures() {
        for algorithm in [8, 10] {
            assert_eq!(World::new(algorithm).lookup().unwrap(), (Status::Validated, txt("good")));
        }
        // Each attack may use the keys of evil.org, and any old answer of the real zones.
        type Attack = fn(&mut World, &World);
        fn own_keys(w: &mut World, k: &World) {
            w.put(ZONE, DNSKEY, &[&k.evil.record], &k.evil, ZONE);
            w.put(NAME, TXT, &[BAD], &k.evil, ZONE);
        }
        let attacks: [(&str, Attack); 16] = [
            ("replaced records", |w, k| {
                w.reply(NAME, TXT, &[BAD], &[&sign(&k.zone, NAME, TXT, &[GOOD], ZONE, HONEST)]);
            }),
            ("added record", |w, k| {
                w.reply(NAME, TXT, &[GOOD, BAD], &[&sign(&k.zone, NAME, TXT, &[GOOD], ZONE, HONEST)]);
            }),
            ("own keys", own_keys),
            // The attacker's key sits next to the real one, but the real one did not sign that set.
            ("smuggled key", |w, k| {
                w.put(ZONE, DNSKEY, &[&k.zone.record, &k.evil.record], &k.evil, ZONE);
                w.put(NAME, TXT, &[BAD], &k.evil, ZONE);
            }),
            ("own delegation", |w, k| {
                own_keys(w, k);
                w.put(ZONE, DS, &[&k.evil.ds(ZONE)], &k.evil, EVIL);
            }),
            ("self-signed delegation", |w, k| {
                own_keys(w, k);
                w.put(ZONE, DS, &[&k.evil.ds(ZONE)], &k.evil, ZONE);
            }),
            ("key record as text", |w, k| {
                let sig = sign(&k.zone, ZONE, DNSKEY, &[&k.zone.record], ZONE, HONEST);
                w.reply(NAME, TXT, &[&k.zone.record], &[&sig]);
            }),
            ("not a zone key", |w, k| {
                let key = Key::new(2, 1, 8);
                w.put(ZONE, DS, &[&key.ds(ZONE)], &k.org, "org");
                w.put(ZONE, DNSKEY, &[&key.record], &key, ZONE);
                w.put(NAME, TXT, &[BAD], &key, ZONE);
            }),
            ("revoked key", |w, k| {
                let key = Key::new(2, 257 | 0x80, 8);
                w.put(ZONE, DS, &[&key.ds(ZONE)], &k.org, "org");
                w.put(ZONE, DNSKEY, &[&key.record], &key, ZONE);
                w.put(NAME, TXT, &[BAD], &key, ZONE);
            }),
            ("another zone", |w, k| w.put(NAME, TXT, &[BAD], &k.evil, EVIL)),
            ("another key", |w, k| w.put(NAME, TXT, &[BAD], &k.evil, ZONE)),
            ("wildcard", |w, k| {
                w.put_with(NAME, TXT, &[BAD], &k.zone, ZONE, Fields { labels: Some(3), ..HONEST });
            }),
            ("not yet valid", |w, k| {
                w.put_with(NAME, TXT, &[BAD], &k.zone, ZONE, Fields { starts: NOW + 1, ..HONEST });
            }),
            ("expired", |w, k| {
                w.put_with(NAME, TXT, &[BAD], &k.zone, ZONE, Fields { ends: NOW - 1, ..HONEST });
            }),
            ("unknown algorithm", |w, k| {
                w.put_with(NAME, TXT, &[BAD], &k.zone, ZONE, Fields { algorithm: Some(5), ..HONEST });
            }),
            ("delegation of another name", |w, k| w.put(ZONE, DS, &[&k.zone.ds(EVIL)], &k.org, "org")),
        ];
        let keys = World::new(8);
        for (attack, change) in attacks {
            let mut world = World::new(8);
            change(&mut world, &keys);
            assert!(world.lookup().is_err(), "{attack}");
        }
    }

    #[test]
    fn only_the_asked_name_counts() {
        let mut world = World::new(8);
        let other = message(NAME, TXT, &[("other.example.org", TXT, BAD)]);
        world.replies.insert((name(NAME), TXT), other);
        assert_eq!(world.lookup().unwrap(), (Status::Missing, vec![]));
        world.reply(NAME, TXT, &[BAD], &[]);
        assert_eq!(world.lookup().unwrap(), (Status::Unsigned, txt("bad")));
        // A reply to another question, with another number, or from a failed resolver.
        let good = message(NAME, TXT, &[(NAME, TXT, GOOD)]);
        let read = |data: &[u8], ident, asked: &str, kind| parse(data, ident, &name(asked), kind).is_ok();
        assert!(read(&good, 0, NAME, TXT));
        assert!(!read(&good, 1, NAME, TXT) && !read(&good, 0, ZONE, TXT) && !read(&good, 0, NAME, DS));
        for (at, value) in [(2, 0x01), (2, 0x83), (3, 0x82), (3, 0x85), (5, 0), (5, 2), (7, 2)] {
            let mut bad = good.clone();
            bad[at] = value;
            assert!(!read(&bad, 0, NAME, TXT), "{at} {value}");
        }
        for cut in 0..good.len() {
            assert!(!read(&good[..cut], 0, NAME, TXT));
        }
    }

    #[test]
    fn names() {
        for bad in ["", ".", "a..b", ".a", &format!("{}.b", "a".repeat(64)), &"a.".repeat(128), "ä.org"] {
            assert!(labels(bad).is_err(), "{bad}");
        }
        assert_eq!(labels("_DNSlink.Example.ORG.").unwrap(), name("_dnslink.example.org"));
        let read = |data: &[u8], mut pos: usize, compressed| {
            read_name(data, &mut pos, compressed).ok().map(|name| (String::from_utf8(name.join(&b'.')).unwrap(), pos))
        };
        let data = b"\x03Org\0\x01a\xc0\0\xc0\x05\x01b\xc0\x0b\xc0\x11\0\x40a\0";
        assert_eq!(read(data, 5, true), Some(("a.org".into(), 9)));
        assert_eq!(read(data, 9, true), Some(("a.org".into(), 11)));
        // A loop, a pointer to a later place, no pointers allowed, a label of 64 bytes, and past the end.
        for (at, compressed) in [(11, true), (15, true), (5, false), (18, true), (99, true)] {
            assert_eq!(read(data, at, compressed), None, "{at}");
        }
    }

    #[test]
    fn hostile_replies_end_quickly() {
        // A ladder of pointers, entered from the top by every record.
        let began = Instant::now();
        let mut ladder = message(NAME, TXT, &[]);
        ladder[6..8].copy_from_slice(&4000u16.to_be_bytes());
        ladder.extend(b"\0\0\x63\0\x01\0\0\0\0\0\0");
        let start = ladder.len() + 11;
        let mut steps = vec![0, 0];
        (0..6000).for_each(|i| steps.extend((0xc000 | (start + 2 * i) as u16).to_be_bytes()));
        ladder.extend(row(&[], 99, &steps));
        let pointer = (0xc000 | (start + 12000) as u16).to_be_bytes();
        ladder.extend([&pointer[..], b"\0\x63\0\x01\0\0\0\0\0\0"].concat().repeat(3900));
        assert_eq!(parse(&ladder, 0, &name(NAME), TXT).err().unwrap().text, "Too many steps in one name");
        let mut world = World::new(8);
        let mut many = vec![world.zone.record.clone()];
        many.extend((0..200).map(|i| [&[1, 1, 3, 8][..], &[i, 1].repeat(9)].concat()));
        let many: Vec<&[u8]> = many.iter().map(Vec::as_slice).collect();
        let key = Key::new(2, 257, 8);
        world.put(ZONE, DNSKEY, &many, &key, ZONE);
        assert_eq!(world.lookup().unwrap_err().text, "Too many keys");
        // Many signatures by one key.
        let sig = sign(&key, NAME, TXT, &[GOOD], ZONE, HONEST);
        world = World::new(8);
        world.reply(NAME, TXT, &[BAD], &[&sig[..]; 9]);
        assert_eq!(world.lookup().unwrap_err().text, "Too many signatures");
        assert!(began.elapsed() < Duration::from_secs(5));
    }

    /// The keys and signatures come from OpenSSL.
    #[test]
    fn curves_match_openssl() {
        for (number, vector) in data("ecdsa-vectors.json").as_object().unwrap() {
            let number = number.parse().unwrap();
            let [key, message, value] = ["key", "message", "signature"].map(|part| base64(&vector[part]));
            assert!(verify(number, &key, &message, &value));
            let size = value.len() / 2;
            let (r, s) = value.split_at(size);
            let order = match number {
                13 => "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
                _ => "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
            };
            let (zero, order) = (vec![0; size], content::unhex(order.as_bytes()).unwrap());
            for bad in [
                [&zero, s].concat(),
                [r, &zero].concat(),
                [&order, s].concat(),
                [r, &order].concat(),
                [s, r].concat(),
                value[..value.len() - 1].to_vec(),
                vec![],
            ] {
                assert!(!verify(number, &key, &message, &bad));
            }
            assert!(!verify(number, &key, &[&message[..], b"x"].concat(), &value));
            for bad in [vec![0; 2 * size], key[1..].to_vec(), [&key[..], b"\0"].concat(), vec![]] {
                assert!(!verify(number, &bad, &message, &value));
            }
            assert!(!verify(27 - number, &key, &message, &value));
        }
    }

    /// The keys and signatures were made for this test. The verdicts come from the Python version.
    #[test]
    fn rsa_matches_python() {
        let vectors = data("rsa-vectors.json");
        for vector in vectors.as_array().unwrap() {
            let algorithm = vector["algorithm"].as_u64().unwrap() as u8;
            let (key, value) = (base64(&vector["key"]), base64(&vector["signature"]));
            let message = vector["message"].as_str().unwrap().as_bytes();
            assert_eq!(json!(verify(algorithm, &key, message, &value)), vector["valid"], "{}", vector["name"]);
        }
        for bad in [&b""[..], b"\0", b"\0\0", b"\0\0\0", b"\x03\x01\0\x01", b"\xff"] {
            assert!(!verify(8, bad, b"", b""));
        }
    }

    #[test]
    fn text_uses_the_same_strict_notation_as_delv() {
        assert_eq!(text("x.", b"\x02ab\x01c").unwrap(), r#"x. TXT "ab" "c""#);
        assert_eq!(text("x.", b"\x05a\"\\\n\xff").unwrap(), r#"x. TXT "a\034\092\010\255""#);
        assert!(text("x.", b"\x02a").is_err());
    }

    #[test]
    fn one_question_to_a_resolver() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        // The query, its size, and what each connection answers.
        let server = std::thread::spawn(move || {
            let question = [&wire(&name(NAME))[..], &[0, 16, 0, 1]].concat();
            let mut asked = vec![];
            for case in 0..4 {
                let mut stream = listener.accept().unwrap().0;
                let mut size = [0; 2];
                stream.read_exact(&mut size).unwrap();
                asked = vec![0; u16::from_be_bytes(size).into()];
                stream.read_exact(&mut asked).unwrap();
                let mut answer = message(NAME, TXT, &[(NAME, TXT, GOOD)]);
                answer[..2].copy_from_slice(&asked[..2]);
                assert!(asked[2..].starts_with(&[&b"\x01\0\0\x01\0\0\0\0\0\x01"[..], &question].concat()));
                let whole = [&(answer.len() as u16).to_be_bytes()[..], &answer].concat();
                match case {
                    0 => whole.iter().for_each(|byte| stream.write_all(&[*byte]).unwrap()),
                    1 => stream.write_all(&whole[..whole.len() - 1]).unwrap(),
                    2 => stream.write_all(&[0, 0]).unwrap(),
                    // One byte at a time must not stretch the total time.
                    _ => {
                        while stream.write_all(&[255]).is_ok() {
                            std::thread::sleep(Duration::from_millis(20));
                        }
                    }
                }
            }
            asked
        });
        let ask = |time| {
            let stream = TcpStream::connect(address).unwrap();
            exchange(stream, Instant::now() + Duration::from_millis(time), &name(NAME), TXT)
        };
        assert!(ask(9000).unwrap().records.contains(GOOD));
        assert_eq!(ask(9000).err().unwrap().text, "Truncated reply");
        assert_eq!(ask(9000).err().unwrap().text, "Truncated record");
        let began = Instant::now();
        assert!(ask(300).is_err());
        assert!(began.elapsed() < Duration::from_secs(3));
        assert!(server.join().unwrap().ends_with(b"\0\0\x29\x04\xd0\0\0\x80\0\0\0"));
    }

    #[test]
    fn resolver_files() {
        for (text, server) in [
            ("# nameserver 1.1.1.1\nnameserver\t127.0.0.53 # local\nnameserver 9.9.9.9\n", Some("127.0.0.53")),
            ("  nameserver fe80::1%eth0\r\n", Some("fe80::1%eth0")),
            ("nameservers 1.1.1.1\nnameserver\nnameserver \n", None),
            ("", None),
        ] {
            assert_eq!(nameserver(text).as_deref(), server);
        }
    }
}
