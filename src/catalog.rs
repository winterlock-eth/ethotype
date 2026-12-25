//! An IPFS catalog is canonical JSON. It names rules, describes them and says where to look for proofs.
//!
//! The first format is a plain map from names to property CIDs. A catalog that also carries descriptions
//! or proof indexes uses the second one. Only local TOML remembers update sources.
use crate::{
    content::{self, Codec, cid, suggestion, valid, validate_name},
    domains,
    error::{Error, Result},
    invalid, ipfs, json, library, need, sys,
    world::World,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    os::unix::fs::{OpenOptionsExt, PermissionsExt},
    path::Path,
};

pub const LIMIT: usize = 32768;
/// Also allow tracked domains and comments in local TOML.
const LOCAL_LIMIT: usize = 256 * 1024;
pub const FILE: &str = "ethotype.toml";
const FORMAT: &str = "pcc-catalog-v1";
/// What the publisher says about a rule, in characters. The summary is a question that PASS answers with yes.
/// FAIL proves the opposite of the rule, and "fail" says what that means. It must be true each time.
pub const TEXT: [(&str, usize); 3] = [("summary", 160), ("fail", 160), ("details", 1200)];
const MAX_INDEXES: usize = 4;

/// The publisher's texts about one rule. Nobody verifies them.
pub type Note = BTreeMap<String, String>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Catalog {
    /// Name to property CID.
    pub entries: BTreeMap<String, String>,
    pub notes: BTreeMap<String, Note>,
    /// Proof indexes. Hints as well, because Lean checks every proof.
    pub indexes: Vec<String>,
}

fn validate_names<'a>(names: impl Iterator<Item = &'a String>) -> Result {
    let names: Vec<_> = names.collect();
    need!(!names.is_empty(), "Expected a nonempty catalog");
    names.iter().try_for_each(|name| validate_name(name))?;
    // Every supported property CID is the same width. Measure the exact published
    // JSON size even when authoring, before compiling a single local Lean file.
    let widest = names.into_iter().map(|name| (name.clone(), cid(b"", Codec::Dag).into())).collect();
    need!(json::canonical(&Value::Object(widest)).len() <= LIMIT, "Catalog exceeds 32 KiB of canonical JSON");
    Ok(())
}

pub fn validate(entries: &BTreeMap<String, String>) -> Result {
    validate_names(entries.keys())?;
    for (label, key) in entries {
        need!(
            !key.ends_with(".lean"),
            "{label} is a Lean file of your own project. This command only works with published rules."
        );
        need!(valid(key, Codec::Dag), "Invalid property CID for {label}");
    }
    Ok(())
}

impl Catalog {
    /// Checks everything that a published catalog must meet.
    pub fn new(entries: BTreeMap<String, String>, notes: BTreeMap<String, Note>, indexes: Vec<String>) -> Result<Self> {
        validate(&entries)?;
        need!(
            notes.keys().all(|label| entries.contains_key(label)),
            "Descriptions must belong to a rule in the catalog"
        );
        for (label, note) in &notes {
            need!(!note.is_empty(), "Describe {label} with summary, fail and details");
            for (name, text) in note {
                let (_, limit) = TEXT
                    .iter()
                    .find(|(known, _)| known == name)
                    .ok_or_else(|| invalid!("Describe {label} with summary, fail and details"))?;
                // Line breaks and terminal control characters could imitate other output.
                need!(
                    text.chars().all(content::printable) && (1..=*limit).contains(&text.chars().count()),
                    "The {name} of {label} must be one line of 1 to {limit} printable characters"
                );
            }
        }
        need!(
            indexes.len() <= MAX_INDEXES && indexes.iter().all(|index| ipfs::is_index(index)),
            "Expected up to {MAX_INDEXES} proof index CIDs or IPNS names"
        );
        let result = Self { entries, notes, indexes };
        need!(result.raw().len() <= LIMIT, "Catalog exceeds 32 KiB of canonical JSON");
        Ok(result)
    }

    pub fn raw(&self) -> Vec<u8> {
        if self.notes.is_empty() && self.indexes.is_empty() {
            return json::canonical(&json!(self.entries)).into_bytes();
        }
        let rules = self.entries.iter().map(|(label, key)| {
            let mut rule = self.notes.get(label).cloned().unwrap_or_default();
            rule.insert("cid".into(), key.clone());
            (label.clone(), json!(rule))
        });
        let rules = Value::Object(rules.collect());
        json::canonical(&json!({"format": FORMAT, "indexes": self.indexes, "properties": rules})).into_bytes()
    }
}

/// The text, or an empty one for anything else. No check in this file accepts an empty text.
fn text(value: &Value) -> String {
    value.as_str().unwrap_or_default().into()
}

pub fn decode(raw: &[u8]) -> Result<Catalog> {
    let wrong = || invalid!("Expected a canonical Ethotype catalog");
    let object = json::parse(raw)?;
    let object = object.as_object().ok_or_else(|| invalid!("Expected a nonempty catalog"))?;
    let result = if object.get("format").is_some_and(|format| format == FORMAT) {
        let rules = object.get("properties").and_then(Value::as_object).ok_or_else(wrong)?;
        let indexes = object.get("indexes").and_then(Value::as_array).ok_or_else(wrong)?;
        let (mut entries, mut notes) = (BTreeMap::new(), BTreeMap::new());
        for (label, rule) in rules {
            let rule = rule.as_object().ok_or_else(wrong)?;
            entries.insert(label.clone(), text(rule.get("cid").ok_or_else(wrong)?));
            let note = rule.iter().filter(|(name, _)| *name != "cid");
            let note: Note = note.map(|(name, value)| (name.clone(), text(value))).collect();
            if !note.is_empty() {
                notes.insert(label.clone(), note);
            }
        }
        Catalog::new(entries, notes, indexes.iter().map(text).collect())?
    } else {
        let entries = object.iter().map(|(label, key)| (label.clone(), text(key)));
        Catalog::new(entries.collect(), BTreeMap::new(), vec![])?
    };
    if result.raw() != raw {
        return Err(wrong());
    }
    Ok(result)
}

/// Read a catalog from a domain, a CID or, without a source, from ethotype.toml. library remembers its texts.
pub fn load(world: &dyn World, source: Option<&str>, browse: bool) -> Result<Catalog> {
    let Some(source) = source else {
        let result = described(&world.folder().join(FILE))?;
        library::saw(FILE, &result);
        return Ok(result);
    };
    let fixed = valid(source, Codec::Raw);
    let key = if fixed { source.into() } else { world.domain(source, browse)? };
    let raw = world.get(&key, LIMIT)?;
    let result = decode(&raw)?;
    library::saw(if fixed { "the catalog" } else { source }, &result);
    if !fixed {
        library::remember_catalog(source, &raw)?;
    }
    Ok(result)
}

/// The proof indexes in the catalog of a domain, for a choice that was saved from it. Nothing else of the catalog
/// is used. The saved CID stays the rule, whatever the catalog lists under its name today.
pub fn indexes(world: &dyn World, domain: &str) -> Result<Vec<String>> {
    let raw = world.get(&world.domain(domain, false)?, LIMIT)?;
    let indexes = decode(&raw)?.indexes;
    library::saw(domain, &Catalog { entries: BTreeMap::new(), notes: BTreeMap::new(), indexes: indexes.clone() });
    library::remember_catalog(domain, &raw)?;
    Ok(indexes)
}

/// The property CID behind a CID, a local name or DOMAIN/NAME.
pub fn lookup(world: &dyn World, reference: &str, browse: bool) -> Result<String> {
    if valid(reference, Codec::Raw) || valid(reference, Codec::Dag) {
        return Ok(reference.into());
    }
    let (source, label) = match reference.split_once('/') {
        Some((source, label)) => (Some(source), label),
        None => (None, reference),
    };
    need!(content::slug(label) && label.len() <= 63, "Expected a property CID, a local name or a domain/name");
    need!(
        source.is_some() || world.folder().join(FILE).exists(),
        "No {FILE} in this directory. Use DOMAIN/{label} from ethotype list or run ethotype add DOMAIN/{label} \
         to save the short name."
    );
    let entries = load(world, source, browse)?.entries;
    let Some(key) = entries.get(label) else {
        let hint = suggestion(label, entries.keys().map(String::as_str));
        return Err(invalid!("No property named {label} in {}.{hint}", source.unwrap_or(FILE)));
    };
    // A terminal shows the CID with the result.
    if !browse && !world.terminal() {
        world.progress(&format!("property {label} {key}"));
    }
    Ok(key.clone())
}

/// Read a local TOML file with its size limit.
pub fn read_text(path: &Path) -> Result<String> {
    need!(!path.exists() || path.is_file(), "Expected a regular file at {}", path.display());
    let data = sys::read_limited(path, LOCAL_LIMIT)?.ok_or_else(|| invalid!("Local TOML exceeds 256 KiB"))?;
    let text = String::from_utf8(data).map_err(|_| invalid!("{} is no valid UTF-8", path.display()))?;
    Ok(text.replace("\r\n", "\n"))
}

/// The [properties] table of a local file.
pub fn table(text: &str) -> Result<toml::Table> {
    match document(text)?.remove("properties") {
        Some(toml::Value::Table(rules)) => Ok(rules),
        _ => Err(invalid!("Expected a single [properties] table")),
    }
}

/// The whole local file, after checking its top level.
pub fn document(text: &str) -> Result<toml::Table> {
    let whole: toml::Table = text.parse().map_err(|err: toml::de::Error| {
        let before = err.span().and_then(|span| text.get(..span.start)).unwrap_or_default();
        invalid!("Invalid TOML in line {}. {}", before.matches('\n').count() + 1, err.message().replace('\n', " "))
    })?;
    let known = whole.keys().all(|name| ["indexes", "model", "properties"].contains(&name.as_str()));
    let lists = whole.get("indexes").is_none_or(toml::Value::is_array);
    let Some(rules) = whole.get("properties").and_then(toml::Value::as_table).filter(|_| known && lists) else {
        return Err(invalid!("Expected a single [properties] table, with an optional list of proof indexes above it"));
    };
    validate_names(rules.keys())?;
    Ok(whole)
}

/// The descriptions and proof indexes in a local file, for any kind of entry.
pub fn extras(path: &Path) -> Result<(BTreeMap<String, Note>, Vec<String>)> {
    let whole = document(&read_text(path)?)?;
    // Catalog::new rejects the empty text that stands for a value of another type.
    let text = |value: &toml::Value| value.as_str().unwrap_or_default().to_string();
    let rules = whole.get("properties").and_then(toml::Value::as_table).into_iter().flatten();
    let notes = rules.filter_map(|(label, value)| {
        let value = value.as_table()?;
        let note: Note =
            TEXT.iter().filter_map(|(name, _)| Some((name.to_string(), text(value.get(*name)?)))).collect();
        (!note.is_empty()).then(|| (label.clone(), note))
    });
    let indexes = whole.get("indexes").and_then(toml::Value::as_array).into_iter().flatten();
    Ok((notes.collect(), indexes.map(text).collect()))
}

/// Fixed CIDs and the domains they came from.
type Local = (BTreeMap<String, String>, BTreeMap<String, String>);

pub fn parse(text: &str) -> Result<Local> {
    let (mut entries, mut sources) = Local::default();
    for (label, mut value) in table(text)? {
        if let toml::Value::Table(mut fields) = value {
            let known = |name: &String| name == "source" || TEXT.iter().any(|(text, _)| text == name);
            let Some(key) = fields.remove("cid").filter(|_| fields.keys().all(known)) else {
                return Err(invalid!("Expected cid, and optionally source, summary, fail and details for {label}"));
            };
            if let Some(source) = fields.remove("source") {
                let source = source.as_str().ok_or_else(|| invalid!("Expected a domain as the source of {label}"))?;
                domains::name(source)?;
                sources.insert(label.clone(), source.into());
            }
            value = key;
        }
        entries.insert(label, value.as_str().unwrap_or_default().into());
    }
    validate(&entries)?;
    Ok((entries, sources))
}

pub fn local(path: &Path) -> Result<Local> {
    need!(
        path != Path::new(FILE) || path.exists(),
        "No ethotype.toml in this directory. Browse with ethotype list DOMAIN, save a choice with \
         ethotype add DOMAIN/NAME, or create a project with ethotype init"
    );
    parse(&read_text(path)?)
}

/// A local file with fixed CIDs as a catalog.
pub fn described(path: &Path) -> Result<Catalog> {
    let (entries, _) = local(path)?;
    let (notes, indexes) = extras(path)?;
    Catalog::new(entries, notes, indexes)
}

/// Add a tracked choice, or replace its CID with update.
/// Preserve comments and hand-written entries. Check the entire edit before replacing the file.
pub fn edit(path: &Path, domain: &str, label: &str, key: &str, update: bool) -> Result {
    domains::name(domain)?;
    validate(&BTreeMap::from([(label.to_string(), key.to_string())]))?;
    need!(!path.is_symlink(), "Refusing to edit a symlink");
    let read = || if path.exists() { read_text(path).map(Some) } else { Ok(None) };
    let old = read()?;
    let (mut entries, mut sources) = old.as_deref().map_or(Ok(Local::default()), parse)?;
    let line = |cid: &str| format!("{label} = {{ cid = \"{cid}\", source = \"{domain}\"");
    let text = if update {
        let current = entries.get(label).filter(|_| sources.get(label).is_some_and(|source| source == domain));
        let original = line(current.ok_or_else(|| invalid!("No tracked property {domain}/{label}"))?);
        // A description may follow the source on the same line.
        let rows = old.as_deref().unwrap_or_default().split('\n').map(|row| match row.strip_prefix(&original) {
            Some(rest) => line(key) + rest,
            None => row.into(),
        });
        rows.collect::<Vec<_>>().join("\n")
    } else {
        need!(!entries.contains_key(label), "{label} already exists in {FILE}");
        format!("{}\n{} }}\n", old.as_deref().unwrap_or("[properties]").trim_end_matches('\n'), line(key))
    };
    entries.insert(label.into(), key.into());
    sources.insert(label.into(), domain.into());
    need!(text.len() <= LOCAL_LIMIT, "Local TOML exceeds 256 KiB");
    need!(parse(&text)? == (entries, sources), "Cannot safely edit {FILE}. Update the CID manually");
    let folder = path.parent().filter(|folder| !folder.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let work = sys::TempDir::within(folder, ".ethotype-")?;
    let staged = work.path().join(FILE);
    let write = || {
        let mut file = fs::File::options().write(true).create_new(true).mode(0o600).open(&staged)?;
        file.write_all(text.as_bytes())?;
        if old.is_some() {
            file.set_permissions(fs::Permissions::from_mode(fs::metadata(path)?.permissions().mode() & 0o777))?;
        }
        Ok(())
    };
    write().map_err(|err| Error::file(path, err))?;
    need!(read()? == old, "{FILE} changed during edit");
    fs::rename(&staged, path).map_err(|err| Error::file(path, err))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{identity::property_id, models::Rule, world::fake::Fake};

    const TERM: &str = "predicate-v1\nc Demo.Code\nc True\nl 0 1\n";
    const DOMAIN: &str = "example.org";

    fn first() -> String {
        property_id(&Rule::plain(TERM)).unwrap()
    }

    fn next() -> String {
        property_id(&Rule::plain(TERM.replace("True", "False"))).unwrap()
    }

    fn map<const N: usize>(entries: [(&str, &str); N]) -> BTreeMap<String, String> {
        entries.into_iter().map(|(name, value)| (name.into(), value.into())).collect()
    }

    fn plain(entries: BTreeMap<String, String>) -> Catalog {
        Catalog { entries, notes: BTreeMap::new(), indexes: vec![] }
    }

    /// 255 long names and a slightly shorter one fill the JSON budget.
    fn full(last: usize) -> BTreeMap<String, String> {
        let names = (0..255).map(|i| format!("x{i:062}")).chain(["y".repeat(last)]);
        names.map(|name| (name, first())).collect()
    }

    #[test]
    fn strict_catalog() {
        let key = first();
        let long = "x".repeat(64);
        for name in ["-x", "test/name", "x\n", "X", "", &long, &key] {
            assert!(validate(&map([(name, &key)])).is_err(), "{name:?}");
        }
        assert!(validate(&BTreeMap::new()).is_err());
        assert!(validate(&map([("x", "not a CID")])).is_err());
        assert!(validate(&map([("x", "Rule.lean")])).unwrap_err().text.contains("your own project"));
        assert!(validate(&map([("x", &cid(b"raw", Codec::Raw))])).is_err());
        assert!(validate(&(0..512).map(|i| (format!("x{i}"), key.clone())).collect()).is_err());
        let raw = plain(map([("x", &key)])).raw();
        assert_eq!(decode(&raw).unwrap(), plain(map([("x", &key)])));
        let twice = [format!("{{\"x\":\"{key}\",").as_bytes(), &raw[1..]].concat();
        for bad in [&[&raw[..], b"\n"].concat()[..], &twice, b"[]", b"{}", b"null", b"{\"x\":1}"] {
            assert!(decode(bad).is_err(), "{}", String::from_utf8_lossy(bad));
        }
    }

    #[test]
    fn names_of_a_fixed_catalog() {
        let world = Fake::new();
        let source = world.block(&plain(map([("exit", &first())])).raw(), Codec::Raw);
        assert_eq!(lookup(&world, &format!("{source}/exit"), false).unwrap(), first());
        assert_eq!(world.err.take(), format!("property exit {}\n", first()));
        assert_eq!(lookup(&world, &first(), false).unwrap(), first());
        let err = lookup(&world, &format!("{source}/exitt"), false).unwrap_err();
        assert_eq!(err.text, format!("No property named exitt in {source}. Did you mean exit?"));
        let err = lookup(&world, "exit", false).unwrap_err();
        assert!(err.text.contains("DOMAIN/exit") && err.text.contains("ethotype add"), "{err}");
        assert!(lookup(&world, "a/b/c", false).is_err());
    }

    #[test]
    fn a_stale_cache_never_answers_a_lookup() {
        let mut world = Fake::new();
        let cache = world.folder.path().join("cache");
        library::start(Some(cache));
        let source = world.block(&plain(map([("exit", &first())])).raw(), Codec::Raw);
        world.domains.insert(DOMAIN.into(), source);
        assert_eq!(lookup(&world, "example.org/exit", false).unwrap(), first());
        assert!(library::overview().catalogs.contains_key(DOMAIN));
        world.domains.clear();
        assert_eq!(lookup(&world, "example.org/exit", false).unwrap_err().text, "offline");
    }

    #[test]
    fn descriptions_and_indexes() {
        let (key, index) = (first(), cid(b"index", Codec::Dag));
        let note = map([("summary", "Can the owner leave?"), ("details", "Within 48 hours.")]);
        let exit = || map([("exit", &key)]);
        let notes = |note: &Note| BTreeMap::from([("exit".to_string(), note.clone())]);
        let entries = map([("exit", &key), ("other", &next())]);
        let whole = Catalog::new(entries, notes(&note), vec![index.clone()]).unwrap();
        let raw = String::from_utf8(whole.raw()).unwrap();
        assert_eq!(decode(raw.as_bytes()).unwrap(), whole);
        assert!(raw.contains("\"format\":\"pcc-catalog-v1\""));
        // A plain map stays exactly what it was, also with a rule named format.
        for name in ["exit", "format"] {
            let known = plain(map([(name, &key)]));
            assert_eq!(decode(&known.raw()).unwrap(), known);
        }
        let long = "é".repeat(160);
        assert!(Catalog::new(exit(), notes(&map([("summary", &long)])), vec![]).is_ok());
        for bad in ["", &format!("{long}é"), "two\nlines", "\x1b[31mred", "\u{202e}back"] {
            assert!(Catalog::new(exit(), notes(&map([("summary", bad)])), vec![]).is_err(), "{bad:?}");
        }
        for (notes, indexes) in [
            (BTreeMap::from([("gone".to_string(), note.clone())]), vec![]),
            (notes(&Note::new()), vec![]),
            (notes(&map([("verdict", "PASS")])), vec![]),
            (BTreeMap::new(), vec![DOMAIN.to_string()]),
            (BTreeMap::new(), vec![cid(b"raw", Codec::Raw)]),
            (BTreeMap::new(), vec![index.clone(); 5]),
        ] {
            assert!(Catalog::new(exit(), notes.clone(), indexes.clone()).is_err(), "{notes:?} {indexes:?}");
        }
        for (old, new) in [
            ("pcc-catalog-v1", "pcc-catalog-v2"),
            (&format!("\"indexes\":[\"{index}\"],"), ""),
            ("\"cid\"", "\"key\""),
            ("\"properties\":{", "\"properties\": {"),
            ("\"Can the owner leave?\"", "7"),
            ("\"Can the owner leave?\"", "null"),
        ] {
            assert!(raw.contains(old), "{old}");
            assert!(decode(raw.replace(old, new).as_bytes()).is_err(), "{old}");
        }
    }

    #[test]
    fn local_files() {
        let (key, index) = (first(), cid(b"index", Codec::Dag));
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let text = format!(
            "indexes = [\"{index}\"]\r\n[properties]\r\nplain = \"{}\"\r\n\
             exit = {{ cid = \"{key}\", source = \"example.org\", summary = \"Leave?\" }}\r\n",
            next()
        );
        fs::write(&path, &text).unwrap();
        let notes = BTreeMap::from([("exit".to_string(), map([("summary", "Leave?")]))]);
        let entries = map([("plain", &next()), ("exit", &key)]);
        let known = Catalog { entries, notes, indexes: vec![index.clone()] };
        assert_eq!(described(&path).unwrap(), known);
        edit(&path, DOMAIN, "exit", &next(), true).unwrap();
        // The new CID keeps the rest of the file.
        assert_eq!(fs::read_to_string(&path).unwrap(), text.replace(&key, &next()).replace("\r\n", "\n"));
        assert_eq!(described(&path).unwrap().notes, known.notes);
        for bad in [
            "",
            "[properties]\n",
            "x = 1\n[properties]\na = \"KEY\"\n",
            "indexes = 1\n[properties]\na = \"KEY\"\n",
            "[properties]\na = \"KEY\"\na = \"KEY\"\n",
            "[properties]\na = \"KEY\"\n[other]\n",
            "[properties]\na = 1\n",
            "[properties]\na = { source = \"example.org\" }\n",
            "[properties]\na = { cid = \"KEY\", other = 1 }\n",
            "[properties]\na = { cid = \"KEY\", source = 1 }\n",
            "[properties]\na = { cid = \"KEY\", source = \"Example.org\" }\n",
            "[[properties]]\na = \"KEY\"\n",
        ] {
            assert!(parse(&bad.replace("KEY", &key)).is_err(), "{bad}");
        }
        for bad in ["summary = 1", "fail = \"\"", "details = [\"x\"]"] {
            fs::write(&path, format!("[properties]\na = {{ cid = \"{key}\", {bad} }}\n")).unwrap();
            assert!(described(&path).is_err(), "{bad}");
        }
    }

    #[test]
    fn local_tracking() {
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let read = || fs::read_to_string(&path).unwrap();
        fs::write(&path, format!("# chosen locally\n[properties]\nfirst = \"{}\"\n", first())).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o640)).unwrap();
        edit(&path, DOMAIN, "second", &first(), false).unwrap();
        let saved = read();
        assert!(edit(&path, DOMAIN, "second", &next(), false).is_err());
        assert!(edit(&path, "other.org", "second", &next(), true).is_err());
        assert!(edit(&path, DOMAIN, "first", &next(), true).is_err());
        assert_eq!(read(), saved);
        edit(&path, DOMAIN, "second", &next(), true).unwrap();
        assert!(read().starts_with("# chosen locally\n"));
        assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o640);
        let expected = (map([("first", &first()), ("second", &next())]), map([("second", DOMAIN)]));
        assert_eq!(local(&path).unwrap(), expected);
        // Only the file itself is left, and only its owner can read a new one.
        assert_eq!(fs::read_dir(world.folder.path()).unwrap().count(), 1);
        let new = world.folder.path().join("new.toml");
        edit(&new, DOMAIN, "exit", &first(), false).unwrap();
        assert_eq!(fs::metadata(&new).unwrap().permissions().mode() & 0o777, 0o600);
        let link = world.folder.path().join("link.toml");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(edit(&link, DOMAIN, "third", &first(), false).is_err());
    }

    #[test]
    fn entries_that_cannot_be_edited_stay_as_they_are() {
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        // The same choice in another notation, and a table that would swallow a new line.
        for (text, update, reason) in [
            (format!("[properties.exit]\ncid = \"{}\"\nsource = \"{DOMAIN}\"\n", first()), true, "Cannot safely edit"),
            (format!("[properties.first]\ncid = \"{}\"\n", first()), false, "Expected cid"),
        ] {
            fs::write(&path, &text).unwrap();
            let err = edit(&path, DOMAIN, "exit", &next(), update).unwrap_err();
            assert!(err.text.starts_with(reason), "{err}");
            assert_eq!(fs::read_to_string(&path).unwrap(), text);
        }
    }

    #[test]
    fn budgets() {
        let (exact, over) = (full(62), full(63));
        assert_eq!(plain(exact.clone()).raw().len(), LIMIT);
        assert!(validate(&exact).is_ok());
        assert!(validate(&over).unwrap_err().text.contains("32 KiB"));
        let toml = |entries: &BTreeMap<String, String>| -> String {
            entries.keys().fold("[properties]\n".into(), |text, name| text + name + " = \"Rule.lean\"\n")
        };
        assert_eq!(table(&toml(&exact)).unwrap().len(), 256);
        assert!(table(&toml(&over)).unwrap_err().text.contains("32 KiB"));

        // Tracked choices can be larger than the published JSON.
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let line = |name: &String| format!("{name} = {{ cid = \"{}\", source = \"{DOMAIN}\" }}\n", first());
        let text = exact.keys().fold("[properties]\n".to_string(), |text, name| text + &line(name));
        assert!(text.len() > LIMIT);
        fs::write(&path, &text).unwrap();
        let sources = exact.keys().map(|name| (name.clone(), DOMAIN.to_string())).collect();
        assert_eq!(local(&path).unwrap(), (exact, sources));
        assert!(edit(&path, DOMAIN, "extra", &first(), false).unwrap_err().text.contains("32 KiB"));
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
        fs::write(&path, format!("#{}", " ".repeat(LOCAL_LIMIT))).unwrap();
        assert!(local(&path).unwrap_err().text.contains("256 KiB"));
    }
}
