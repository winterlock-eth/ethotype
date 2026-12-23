//! Offline hints from catalogs: names, descriptions and proof indexes. Never use them to resolve a property.
use crate::{
    bundle, cache,
    catalog::{self, Catalog, Note},
    content::{hex, sha256},
    domains,
    error::{Error, Result},
    sys,
};
use serde_json::{Value, json};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
};

const STARTER: &str = "winterlock.app";
const SNAPSHOT: &str = include_str!("ethotype/winterlock.toml");

thread_local! {
    /// Catalogs that this command has read, the last one at the end. A command runs in one thread.
    static SEEN: RefCell<Vec<(String, Catalog)>> = const { RefCell::new(vec![]) };
}

/// Remember a catalog that this command has read.
pub fn saw(source: &str, catalog: &Catalog) {
    SEEN.with_borrow_mut(|seen| match seen.iter_mut().find(|(known, _)| known == source) {
        Some((_, known)) => *known = catalog.clone(),
        None => seen.push((source.into(), catalog.clone())),
    });
}

/// Who describes this rule, and how. The words come from a catalog and nobody verifies them.
pub fn about(key: &str) -> Option<(String, Note)> {
    let describe = |source: &String, known: &Catalog| {
        let (_, note) =
            known.notes.iter().find(|(label, _)| known.entries.get(*label).is_some_and(|cid| cid == key))?;
        Some((source.clone(), note.clone()))
    };
    let seen = SEEN.with_borrow(|seen| seen.iter().rev().find_map(|(source, known)| describe(source, known)));
    seen.or_else(|| remembered().iter().find_map(|(source, known)| describe(source, known)))
}

/// Proof indexes from the catalogs read by this command, then the installed and remembered ones.
pub fn indexes() -> (Vec<String>, Vec<String>) {
    let named = SEEN.with_borrow(|seen| seen.iter().rev().flat_map(|(_, known)| known.indexes.clone()).collect());
    let known = [starter()].into_iter().chain(remembered().into_values()).flat_map(|known| known.indexes);
    (named, known.collect())
}

#[cfg(not(test))]
fn directory() -> Option<PathBuf> {
    cache::directory("library")
}

/// Tests never touch the real one. start chooses another, or none.
#[cfg(test)]
pub use tests::{directory, start};

/// A read-only cache must not break browsing or saving.
fn write(filename: &str, data: &[u8]) {
    let Some(root) = directory() else { return };
    let target = root.join(filename);
    let known = filename.ends_with(".path")
        && sys::regular(&target)
        && sys::read_limited(&target, data.len()).is_ok_and(|saved| saved.as_deref() == Some(data));
    if !known {
        let _ = cache::write(&root, filename, data);
    }
}

pub fn remember_catalog(domain: &str, raw: &[u8]) -> Result {
    domains::name(domain)?;
    write(&format!("{domain}.json"), raw);
    Ok(())
}

pub fn remember_copy(path: &Path) -> Result {
    let path = if path.as_os_str().is_empty() { Path::new(".") } else { path };
    let absolute = fs::canonicalize(path).map_err(|err| Error::file(path, err))?;
    let data = absolute.as_os_str().as_bytes();
    write(&format!("{}.path", hex(&sha256(data))), data);
    Ok(())
}

/// A directory from ethotype fetch.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Saved {
    pub path: PathBuf,
    pub name: String,
    pub cid: String,
}

/// None if the copy has moved or is no longer complete.
fn copy(data: &[u8]) -> Option<Saved> {
    let path = Path::new(OsStr::from_bytes(data));
    let files = ["ethotype.toml", "predicate.expr", "property.cbor", "definitions.ndjson"];
    if !path.is_absolute() || path.is_symlink() || !files.iter().all(|name| sys::regular(&path.join(name))) {
        return None;
    }
    let text = catalog::read_text(&path.join(catalog::FILE)).ok().filter(|text| bundle::marked(text))?;
    let (entries, sources) = catalog::parse(&text).ok()?;
    let (name, cid) = entries.first_key_value().filter(|_| entries.len() == 1 && sources.is_empty())?;
    Some(Saved { path: path.into(), name: name.clone(), cid: cid.clone() })
}

/// The usable records. Stale paths and malformed files are ignored one by one.
fn records() -> (BTreeMap<String, Catalog>, Vec<Saved>) {
    let (mut catalogs, mut copies) = (BTreeMap::new(), vec![]);
    let entries = directory().and_then(|root| fs::read_dir(root).ok());
    for path in entries.into_iter().flatten().flatten().map(|entry| entry.path()) {
        let (Some(stem), Some(kind)) = (path.file_stem().and_then(OsStr::to_str), path.extension()) else { continue };
        if !(kind == "json" || kind == "path") || !sys::regular(&path) {
            continue;
        }
        let Ok(Some(raw)) = sys::read_limited(&path, catalog::LIMIT) else { continue };
        if kind == "path" {
            copies.extend(copy(&raw).filter(|_| hex(&sha256(&raw)) == stem));
        } else if domains::name(stem).is_ok()
            && let Ok(known) = catalog::decode(&raw)
        {
            catalogs.insert(stem.to_string(), known);
        }
    }
    copies.sort();
    (catalogs, copies)
}

/// The last seen version of each catalog.
fn remembered() -> BTreeMap<String, Catalog> {
    records().0
}

/// The catalog that is part of this program. Its proof indexes work before any catalog was read.
fn starter() -> Catalog {
    let entries = catalog::parse(SNAPSHOT).map(|(entries, _)| entries).unwrap_or_default();
    let indexes = catalog::document(SNAPSHOT).ok().and_then(|whole| whole.get("indexes")?.as_array().cloned());
    let indexes = indexes.into_iter().flatten().filter_map(|index| index.as_str().map(String::from));
    Catalog { entries, notes: BTreeMap::new(), indexes: indexes.collect() }
}

/// The names in one catalog, and whether they are cached or bundled.
pub struct Known {
    pub source: &'static str,
    pub properties: BTreeMap<String, String>,
}

pub struct Overview {
    pub catalogs: BTreeMap<String, Known>,
    pub fetched: Vec<Saved>,
}

/// Summarize local metadata without DNS, IPFS, RPC or running Lean.
pub fn overview() -> Overview {
    let (catalogs, fetched) = records();
    let mut catalogs: BTreeMap<_, _> = catalogs
        .into_iter()
        .map(|(domain, known)| (domain, Known { source: "cached", properties: known.entries }))
        .collect();
    catalogs.entry(STARTER.into()).or_insert_with(|| Known { source: "bundled", properties: starter().entries });
    Overview { catalogs, fetched }
}

impl Overview {
    pub fn json(&self) -> Value {
        let catalogs: BTreeMap<_, _> = self
            .catalogs
            .iter()
            .map(|(domain, known)| (domain, json!({"source": known.source, "properties": known.properties})))
            .collect();
        let fetched: Vec<_> = self
            .fetched
            .iter()
            .map(|copy| json!({"path": copy.path.to_string_lossy(), "name": copy.name, "cid": copy.cid}))
            .collect();
        json!({"catalogs": catalogs, "fetched": fetched})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        identity,
        models::Rule,
        sys::TempDir,
        world::fake::Fake,
    };
    use std::os::unix::fs::{PermissionsExt, symlink};

    const RULE: &[u8] = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n";

    thread_local! {
        static ROOT: RefCell<Option<PathBuf>> = const { RefCell::new(None) };
    }

    pub fn directory() -> Option<PathBuf> {
        ROOT.with_borrow(Clone::clone)
    }

    /// Like a new command with this cache.
    pub fn start(root: Option<PathBuf>) {
        SEEN.with_borrow_mut(Vec::clear);
        ROOT.set(root);
    }

    fn cache() -> (TempDir, PathBuf) {
        let folder = TempDir::new().unwrap();
        let root = folder.path().join("library");
        start(Some(root.clone()));
        (folder, root)
    }

    fn key() -> String {
        identity::property_id(&Rule::plain(RULE)).unwrap()
    }

    fn plain(label: &str) -> Catalog {
        Catalog { entries: [(label.into(), key())].into(), notes: BTreeMap::new(), indexes: vec![] }
    }

    #[test]
    fn starter_is_always_there() {
        let (_folder, root) = cache();
        let info = overview();
        assert!(info.fetched.is_empty());
        assert_eq!(info.catalogs.keys().collect::<Vec<_>>(), [STARTER]);
        assert_eq!((info.catalogs[STARTER].source, info.catalogs[STARTER].properties.len()), ("bundled", 3));
        assert!(!root.exists());
        assert_eq!(starter().indexes.len(), 1);
    }

    #[test]
    fn remembered_catalogs_replace_older_ones() {
        let (_folder, root) = cache();
        for domain in ["example.org", "alice.eth", STARTER] {
            remember_catalog(domain, &plain("rule").raw()).unwrap();
        }
        remember_catalog("example.org", &plain("new").raw()).unwrap();
        let info = overview();
        assert_eq!(info.catalogs.len(), 3);
        assert!(info.catalogs.values().all(|known| known.source == "cached"));
        assert_eq!(info.catalogs["example.org"].properties, plain("new").entries);
        assert_eq!(fs::metadata(&root).unwrap().permissions().mode() & 0o077, 0);
        assert!(remember_catalog("../escape", b"{}").is_err());
    }

    #[test]
    fn bad_records_are_ignored() {
        let (_folder, root) = cache();
        let raw = plain("rule").raw();
        remember_catalog("test.eth", &raw).unwrap();
        fs::write(root.join("oops.org.json"), "not JSON").unwrap();
        fs::write(root.join("invalid.json"), &raw).unwrap();
        fs::write(root.join("large.org.json"), vec![b' '; catalog::LIMIT + 1]).unwrap();
        symlink(root.join("test.eth.json"), root.join("link.eth.json")).unwrap();
        assert_eq!(overview().catalogs.keys().collect::<Vec<_>>(), ["test.eth", STARTER]);
        start(None);
        remember_catalog("disabled.eth", &raw).unwrap();
        assert_eq!(overview().catalogs.keys().collect::<Vec<_>>(), [STARTER]);
    }

    #[test]
    fn fetched_paths_renames_and_deletion() {
        let world = Fake::new();
        let (_folder, _) = cache();
        let (first, second) = (world.folder.path().join("my copy"), world.folder.path().join("renamed"));
        bundle::save(&first, "test", &key(), &Rule::plain(RULE), "text", None).unwrap();
        remember_copy(&first).unwrap();
        let first = fs::canonicalize(first).unwrap();
        assert_eq!(overview().fetched, [Saved { path: first.clone(), name: "test".into(), cid: key() }]);
        fs::rename(&first, &second).unwrap();
        assert!(overview().fetched.is_empty());
        remember_copy(&second).unwrap();
        remember_copy(&second).unwrap();
        let second = fs::canonicalize(second).unwrap();
        assert_eq!(overview().fetched, [Saved { path: second.clone(), name: "test".into(), cid: key() }]);
        fs::remove_file(second.join("property.cbor")).unwrap();
        assert!(overview().fetched.is_empty());
    }

    #[test]
    fn descriptions_and_indexes_come_from_the_last_catalog() {
        let (_folder, root) = cache();
        let index = cid(b"index", Codec::Dag);
        let note = |text: &str| Note::from([("summary".to_string(), text.to_string())]);
        let mut known = plain("exit");
        known.notes.insert("exit".into(), note("Old?"));
        saw("old.org", &known);
        known.notes.insert("exit".into(), note("New?"));
        known.indexes.push(index.clone());
        saw("example.org", &known);
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!(about("other"), None);
        assert_eq!(indexes().0, std::slice::from_ref(&index));
        remember_catalog("example.org", &known.raw()).unwrap();
        // A later command finds the remembered copy.
        start(Some(root));
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!(indexes(), (vec![], vec![starter().indexes[0].clone(), index]));
    }
}
