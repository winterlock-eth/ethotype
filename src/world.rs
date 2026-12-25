//! Everything a command needs from outside this program. Tests bring their own answers.
use crate::{
    catalog::Catalog,
    content::Codec,
    domains,
    error::Result,
    ethereum::{self, Snapshot, Target},
    ipfs, lean, library,
    models::Rule,
    project::{self, Terms},
    property_dag, proving, sys, toolchain,
    uint::U256,
    verifier::{self, Claim, Verdict},
};
use std::path::{Path, PathBuf};

pub trait World {
    /// The folder with ethotype.toml. The empty path is the current one and keeps messages short.
    fn folder(&self) -> &Path {
        Path::new("")
    }

    /// Whether ethotype.toml in this directory names Lean files.
    fn authored(&self) -> Result<bool> {
        project::authored()
    }

    /// The rules of the author project in this directory. build compiles them if they changed.
    fn terms(&self, build: bool) -> Result<Terms> {
        if build { project::current() } else { project::read() }
    }

    fn described(&self, terms: &Terms) -> Result<Catalog> {
        project::described(terms)
    }

    fn domain(&self, domain: &str, browse: bool) -> Result<String> {
        domains::resolve(domain, browse)
    }

    fn get(&self, key: &str, limit: usize) -> Result<Vec<u8>> {
        ipfs::get(key, limit)
    }

    /// Fail early if there is no node to publish with.
    fn publisher(&self) -> Result {
        ipfs::require_publisher()
    }

    fn put(&self, data: &[u8], codec: Codec) -> Result<String> {
        ipfs::put(data, codec)
    }

    /// Fetch a rule by its property CID.
    fn rule(&self, key: &str) -> Result<Rule> {
        property_dag::read(&|key, limit| self.get(key, limit), key)
    }

    /// CIDs of published proofs, until visit returns false.
    fn discover(&self, prop: &str, digest: &str, visit: &mut dyn FnMut(String) -> Result<bool>) -> Result {
        let (named, known) = library::indexes();
        ipfs::discover(prop, digest, &named, &known, visit)
    }

    /// The indexes that discover asks now. The user, a catalog that was read or the project file names them.
    fn sources(&self) -> Result<Vec<String>> {
        let (named, known) = library::indexes();
        ipfs::sources(&named, &known)
    }

    /// Whether discover has an index to ask.
    fn indexed(&self) -> Result<bool> {
        Ok(!self.sources()?.is_empty())
    }

    fn subject(&self, target: &Target) -> Result<Snapshot> {
        ethereum::subject(target)
    }

    fn provenance(&self, snapshot: &Snapshot) -> String {
        snapshot.provenance()
    }

    fn observe(&self, snapshot: &Snapshot, source: &str) -> Result<U256> {
        snapshot.observe(source)
    }

    fn dependency(&self, snapshot: &Snapshot, source: &str) -> Result<String> {
        snapshot.dependency(source)
    }

    fn at(&self, snapshot: &Snapshot, address: &str) -> Result<Snapshot> {
        snapshot.at(address)
    }

    /// Make sure that Lean is there.
    fn require(&self) -> Result {
        toolchain::require()
    }

    fn inspect(&self, rule: &Rule, name: Option<&str>) -> Result<String> {
        lean::inspect(rule, name)
    }

    /// Proofs in this directory.
    fn saved(&self, reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
        proving::saved(reference, code)
    }

    fn verify(&self, prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], claims: &[Claim]) -> Result<Vec<Verdict>> {
        verifier::verify(prop, codes, rows, claims)
    }

    fn prepare(&self, prop: &str, code: &[u8], claim: &Claim) -> Result<Vec<u8>> {
        verifier::prepare(prop, code, claim)
    }

    /// Whether a person reads the output.
    fn terminal(&self) -> bool {
        sys::terminal()
    }

    fn write(&self, data: &[u8]) -> Result {
        sys::out_bytes(data)
    }

    /// One text with a line break at the end.
    fn print(&self, text: &str) -> Result {
        self.write(format!("{text}\n").as_bytes())
    }

    fn progress(&self, text: &str) {
        sys::progress(text);
    }
}

pub struct Real;

impl World for Real {}

#[cfg(test)]
pub mod fake {
    use super::*;
    use crate::{
        content::{cid, hex, sha256},
        error::{Error, Kind},
        identity, invalid,
    };
    use std::{
        cell::RefCell,
        collections::{BTreeMap, VecDeque},
    };

    /// What verify was asked: the property, the codes, the rows and the claims.
    pub type Asked = (String, Vec<Vec<u8>>, Vec<Vec<U256>>, Vec<Claim>);

    /// An empty folder of its own.
    pub struct Folder(sys::TempDir);

    impl Default for Folder {
        fn default() -> Self {
            Self(sys::TempDir::new().unwrap())
        }
    }

    impl std::ops::Deref for Folder {
        type Target = sys::TempDir;

        fn deref(&self) -> &sys::TempDir {
            &self.0
        }
    }

    /// Fixed answers instead of network, Lean and the real cache. What it does not know fails.
    #[derive(Default)]
    pub struct Fake {
        pub folder: Folder,
        /// Whether stdout is a terminal.
        pub people: bool,
        pub terms: Option<Terms>,
        /// Catalog CIDs by domain.
        pub domains: BTreeMap<String, String>,
        pub blocks: RefCell<BTreeMap<String, Vec<u8>>>,
        /// Rules by property CID, for tests with made-up CIDs. The others are read from blocks.
        pub rules: BTreeMap<String, Rule>,
        /// Proof CIDs by property CID and hash of the code.
        pub proofs: BTreeMap<(String, String), Vec<String>>,
        /// Whether a proof index is known. offer brings one.
        pub indexed: bool,
        /// The user's own indexes, like ETHOTYPE_INDEXES. Then the remembered ones are not asked.
        pub chosen: Option<String>,
        /// Indexes that cannot be read.
        pub broken: Vec<String>,
        /// Proofs that only an index lists, by the CID of the index. Nobody finds them before a catalog names it.
        pub indexes: BTreeMap<String, BTreeMap<(String, String), Vec<String>>>,
        /// Contracts by address.
        pub contracts: BTreeMap<String, Snapshot>,
        /// Values and dependencies by address and source.
        pub values: BTreeMap<(String, String), U256>,
        pub links: BTreeMap<(String, String), String>,
        pub saved: Vec<(PathBuf, Vec<u8>)>,
        /// One verdict for each call of verify. Then it is unknown.
        pub verdicts: RefCell<VecDeque<Verdict>>,
        pub verified: RefCell<Vec<Asked>>,
        /// Every request that would leave this program, in order.
        pub calls: RefCell<Vec<String>>,
        pub out: RefCell<Vec<u8>>,
        pub err: RefCell<String>,
    }

    impl Fake {
        /// Nothing is known yet. The library forgets what an earlier test did in this thread.
        pub fn new() -> Self {
            library::start(None);
            Self::default()
        }

        pub fn block(&self, data: &[u8], codec: Codec) -> String {
            let key = cid(data, codec);
            self.blocks.borrow_mut().insert(key.clone(), data.to_vec());
            key
        }

        /// A published rule. Returns its property CID.
        pub fn publish(&self, rule: &Rule) -> String {
            self.block(rule, Codec::Raw);
            self.block(&identity::predicate(rule).unwrap(), Codec::Dag)
        }

        /// A published proof. Returns its CID.
        pub fn offer(&mut self, prop: &str, code: &[u8], proof: &[u8]) -> String {
            let key = self.block(proof, Codec::Raw);
            self.proofs.entry((prop.into(), hex(&sha256(code)))).or_default().push(key.clone());
            self.indexed = true;
            key
        }

        /// A proof that only this index lists. Returns its CID.
        pub fn list(&mut self, index: &str, prop: &str, code: &[u8], proof: &[u8]) -> String {
            let key = self.block(proof, Codec::Raw);
            let listed = self.indexes.entry(index.into()).or_default();
            listed.entry((prop.into(), hex(&sha256(code)))).or_default().push(key.clone());
            key
        }

        /// The indexes that a search asks, if they are known here.
        fn named(&self) -> impl Iterator<Item = &BTreeMap<(String, String), Vec<String>>> {
            self.sources().unwrap().into_iter().filter_map(|index| self.indexes.get(&index))
        }

        /// Write a file into the folder and return its path as an argument.
        pub fn file(&self, name: &str, data: impl AsRef<[u8]>) -> String {
            let path = self.folder.path().join(name);
            std::fs::write(&path, data).unwrap();
            path.to_str().unwrap().into()
        }

        /// What was printed since the last call.
        pub fn printed(&self) -> String {
            String::from_utf8(self.out.take()).unwrap()
        }

        /// The calls that start with this word, since the last call.
        pub fn called(&self, word: &str) -> usize {
            self.calls.take().iter().filter(|call| call.starts_with(word)).count()
        }

        fn call(&self, text: String) {
            self.calls.borrow_mut().push(text);
        }

        fn key(snapshot: &Snapshot, source: &str) -> (String, String) {
            (snapshot.address.clone().unwrap_or_default(), source.into())
        }
    }

    impl World for Fake {
        fn folder(&self) -> &Path {
            self.folder.path()
        }

        fn authored(&self) -> Result<bool> {
            Ok(self.terms.is_some())
        }

        fn terms(&self, _: bool) -> Result<Terms> {
            self.terms.clone().ok_or_else(|| invalid!("No project"))
        }

        fn described(&self, terms: &Terms) -> Result<Catalog> {
            let entries = terms.iter().map(|(name, rule)| Ok((name.clone(), identity::property_id(rule)?)));
            Catalog::new(entries.collect::<Result<_>>()?, BTreeMap::new(), vec![])
        }

        fn domain(&self, domain: &str, _: bool) -> Result<String> {
            self.call(format!("domain {domain}"));
            self.domains.get(domain).cloned().ok_or_else(|| invalid!("offline"))
        }

        fn get(&self, key: &str, limit: usize) -> Result<Vec<u8>> {
            self.call(format!("get {key}"));
            let data = self.blocks.borrow().get(key).cloned();
            data.filter(|data| data.len() <= limit)
                .ok_or_else(|| crate::error::Error::new(crate::error::Kind::Ipfs, format!("No block {key}")))
        }

        fn publisher(&self) -> Result {
            self.call("publisher".into());
            Ok(())
        }

        fn put(&self, data: &[u8], codec: Codec) -> Result<String> {
            let key = self.block(data, codec);
            self.call(format!("put {key}"));
            Ok(key)
        }

        fn rule(&self, key: &str) -> Result<Rule> {
            self.call(format!("rule {key}"));
            let read = || property_dag::read(&|key, limit| self.get(key, limit), key);
            self.rules.get(key).cloned().map_or_else(read, Ok)
        }

        fn discover(&self, prop: &str, digest: &str, visit: &mut dyn FnMut(String) -> Result<bool>) -> Result {
            self.call(format!("discover {prop}"));
            let wanted = (prop.to_string(), digest.to_string());
            let listed = self.named().filter_map(|index| index.get(&wanted)).flatten();
            let mut seen = false;
            for key in self.proofs.get(&wanted).into_iter().flatten().chain(listed) {
                seen = true;
                if !visit(key.clone())? {
                    return Ok(());
                }
            }
            // Like the real search: an index that cannot be read is an error only if no other one had a proof.
            if !seen && self.sources()?.iter().any(|index| self.broken.contains(index)) {
                return Err(Error::new(Kind::Ipfs, "Could not read proof index. It is gone"));
            }
            Ok(())
        }

        fn sources(&self) -> Result<Vec<String>> {
            let (named, remembered) = library::indexes();
            ipfs::indexes(self.chosen.clone(), &named, &remembered)
        }

        fn indexed(&self) -> Result<bool> {
            Ok(self.indexed || self.named().next().is_some())
        }

        fn subject(&self, target: &Target) -> Result<Snapshot> {
            match target {
                Target::Address(address) => {
                    self.call(format!("subject {address}"));
                    self.contracts.get(address).cloned().ok_or_else(|| invalid!("No contract at {address}"))
                }
                Target::File(path) => Ok(Snapshot::local(lean::runtime::read_runtime(path)?)),
            }
        }

        fn provenance(&self, snapshot: &Snapshot) -> String {
            if snapshot.block_hash.is_some() { "source=ethereum" } else { "source=runtime" }.into()
        }

        fn observe(&self, snapshot: &Snapshot, source: &str) -> Result<U256> {
            let key = Self::key(snapshot, source);
            self.call(format!("observe {} {source}", key.0));
            self.values.get(&key).copied().ok_or_else(|| invalid!("Cannot observe {source}"))
        }

        fn dependency(&self, snapshot: &Snapshot, source: &str) -> Result<String> {
            let key = Self::key(snapshot, source);
            self.call(format!("dependency {} {source}", key.0));
            self.links.get(&key).cloned().ok_or_else(|| invalid!("Cannot follow {source}"))
        }

        fn at(&self, snapshot: &Snapshot, address: &str) -> Result<Snapshot> {
            self.call(format!("at {address}"));
            let mut found = self.contracts.get(address).cloned().ok_or_else(|| invalid!("Not deployed"))?;
            found.block_hash = snapshot.block_hash.clone();
            Ok(found)
        }

        fn require(&self) -> Result {
            Ok(())
        }

        fn inspect(&self, rule: &Rule, name: Option<&str>) -> Result<String> {
            self.call(format!("inspect {}", identity::property_id(rule)?));
            Ok(name.unwrap_or("True").into())
        }

        fn saved(&self, _: &str, _: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
            self.saved.clone()
        }

        fn verify(&self, prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], claims: &[Claim]) -> Result<Vec<Verdict>> {
            self.verified.borrow_mut().push((prop.into(), codes.into(), rows.into(), claims.into()));
            let verdict = self.verdicts.borrow_mut().pop_front().unwrap_or(Verdict::Unknown);
            Ok(vec![verdict; rows.len()])
        }

        fn prepare(&self, _: &str, _: &[u8], claim: &Claim) -> Result<Vec<u8>> {
            self.call("prepare".into());
            if claim.proof == b"good" { Ok(b"packet".into()) } else { Err(invalid!("Lean refused")) }
        }

        fn terminal(&self) -> bool {
            self.people
        }

        fn write(&self, data: &[u8]) -> Result {
            self.out.borrow_mut().extend(data);
            Ok(())
        }

        fn progress(&self, text: &str) {
            *self.err.borrow_mut() += &format!("{text}\n");
        }
    }
}
