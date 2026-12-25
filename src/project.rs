//! Offline compilation of trusted author projects. Publishing never compiles a project.
use crate::{
    cache,
    catalog::{self, Catalog},
    content::{Codec, cid, hex, sha256},
    display,
    error::{Error, Kind, Result},
    identity, inputs, invalid, ipfs, json,
    lean::{
        Limit, Log,
        export::{self, Own},
    },
    library,
    models::{self, Rule},
    need, say,
    sys::{self, TempDir, progress},
    toolchain,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
    sync::{Mutex, PoisonError},
};

const BUILD: &str = ".ethotype-build.json";
const STARTER: &str = "import Bytecode

-- Example only. Replace this with the condition your application needs.
-- The definition must match the filename. If you rename SizeLimit,
-- rename SizeLimit.lean as well and update the path in ethotype.toml.
def SizeLimit (code : Demo.Code) : Prop := code.size < 512
";

pub type Terms = BTreeMap<String, Rule>;

/// Name to filename, SHA-256 and input sources. The author's model appears under its filename, because
/// no name of a rule can contain a dot.
type Sources = BTreeMap<String, Vec<String>>;

/// Digests of what this process compiled.
static BUILT: Mutex<BTreeSet<String>> = Mutex::new(BTreeSet::new());

/// Every path below is relative to the current directory. Tests use another one.
const HERE: &str = "";

/// ethotype init
pub fn init() -> Result {
    create(Path::new(HERE))?;
    say!(
        "Created ethotype.toml and SizeLimit.lean, a first rule called size-limit. Edit it as you like.\n\
         Then prove it for a contract with ethotype prove size-limit RUNTIME.hex"
    );
    Ok(())
}

fn create(here: &Path) -> Result {
    let files = [(catalog::FILE, "[properties]\nsize-limit = \"SizeLimit.lean\"\n"), ("SizeLimit.lean", STARTER)];
    for name in files.iter().map(|(name, _)| *name).chain([BUILD]) {
        need!(!sys::present(&here.join(name)), "Refusing to overwrite {name}");
    }
    files.iter().try_for_each(|(name, text)| sys::create_new(&here.join(name), text.as_bytes()))
}

/// The name of a regular Lean file in this directory.
fn source<'a>(here: &Path, filename: Option<&'a str>, purpose: &str) -> Result<&'a str> {
    let valid = |name: &&str| {
        name.strip_suffix(".lean").is_some_and(|stem| {
            stem.starts_with(|c: char| c.is_ascii_alphabetic())
                && stem.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        })
    };
    let name = filename
        .filter(valid)
        .ok_or_else(|| invalid!("{purpose} must name a local Lean file such as SizeLimit.lean"))?;
    need!(sys::regular(&here.join(name)), "Expected a regular file in this directory for {purpose}");
    Ok(name)
}

/// The Lean file with the author's own definitions, if ethotype.toml names one.
pub fn model() -> Result<Option<PathBuf>> {
    if !Path::new(catalog::FILE).is_file() {
        return Ok(None);
    }
    own(Path::new(HERE), &catalog::read_text(Path::new(catalog::FILE))?)
}

fn own(here: &Path, text: &str) -> Result<Option<PathBuf>> {
    let document: toml::Table = text.parse().map_err(|err: toml::de::Error| {
        let line = err.span().map_or(0, |span| text.bytes().take(span.start).filter(|&c| c == b'\n').count()) + 1;
        invalid!("{} (at line {line})", err.message().lines().next().unwrap_or("Invalid TOML"))
    })?;
    let Some(filename) = document.get("model") else { return Ok(None) };
    let name = source(here, filename.as_str(), "model")?;
    let stem = name.trim_end_matches(".lean");
    let taken = ["Bytecode", "ExitModel", "Predicate", "Proof", "Question", "Target", "Verify"];
    need!(!taken.contains(&stem) && !stem.starts_with("Pcc"), "Rename {name}. Ethotype uses that name itself");
    Ok(Some(name.into()))
}

fn inputs() -> Result<(Sources, Option<PathBuf>)> {
    let text = catalog::read_text(Path::new(catalog::FILE))?;
    let here = Path::new(HERE);
    let entries = catalog::table(&text)?;
    let own = own(here, &text)?;
    Ok((sources(here, &entries, own.as_deref())?, own))
}

fn sources(here: &Path, entries: &toml::Table, own: Option<&Path>) -> Result<Sources> {
    let digest = |name: &str| -> Result<String> {
        let path = here.join(name);
        Ok(hex(&sha256(&fs::read(&path).map_err(|err| Error::file(path, err))?)))
    };
    let mut files = Sources::new();
    for (label, spec) in entries {
        let (filename, names) = match spec {
            toml::Value::Table(spec) => {
                let known = |key: &String| {
                    key == "file" || key == "inputs" || catalog::TEXT.iter().any(|(name, _)| name == key)
                };
                need!(
                    spec.contains_key("file") && spec.keys().all(known),
                    "{label} needs file, and optionally inputs, summary, fail and details"
                );
                (spec["file"].as_str(), spec.get("inputs").map_or(Ok(vec![]), strings)?)
            }
            other => (other.as_str(), vec![]),
        };
        inputs::header(&names)?;
        let name = source(here, filename, label)?;
        files.insert(label.clone(), [vec![name.into(), digest(name)?], names].concat());
    }
    if let Some(name) = own.and_then(Path::to_str) {
        files.insert(name.into(), vec![name.into(), digest(name)?]);
    }
    Ok(files)
}

fn strings(value: &toml::Value) -> Result<Vec<String>> {
    let items = value.as_array().ok_or_else(|| invalid!("Expected a list of at most eight input sources"))?;
    items
        .iter()
        .map(|item| item.as_str().map(String::from).ok_or_else(|| invalid!("Expected a string input source")))
        .collect()
}

/// Run a compilation of trusted code. In quiet mode, show the output only if it fails.
fn compiled<T>(name: &str, quiet: bool, run: impl FnOnce(&mut Log, Limit) -> Result<T>) -> Result<T> {
    let mut log = if quiet { Log::quiet() } else { Log::Live };
    run(&mut log, Limit::seconds(360)).map_err(|err| {
        if err.kind == Kind::Timeout {
            return err;
        }
        export::explain(&err, &mut log);
        invalid!("{}", format!("Rejected {name}\n{}", log.text()).trim_end())
    })
}

/// The author's model in one block, and its text.
fn define(own: &Path, quiet: bool) -> Result<(Vec<u8>, Vec<u8>)> {
    let name = own.display().to_string();
    let text = compiled(&name, quiet, |log, limit| export::define(&std::path::absolute(own)?, log, limit))?;
    let block = models::deflate(&text, 9);
    need!(block.len() <= ipfs::MAX_BLOCK, "The definitions in {name} exceed 1 MiB compressed");
    Ok((block, text))
}

/// Name to property CID.
pub fn entries(terms: &Terms) -> Result<BTreeMap<String, String>> {
    terms.iter().map(|(name, rule)| Ok((name.clone(), identity::property_id(rule)?))).collect()
}

/// The catalog to publish, with the descriptions and proof indexes from ethotype.toml.
pub fn described(terms: &Terms) -> Result<Catalog> {
    let (notes, indexes) = catalog::extras(Path::new(catalog::FILE))?;
    let result = Catalog::new(entries(terms)?, notes, indexes)?;
    library::saw(catalog::FILE, &result);
    Ok(result)
}

fn snapshot(terms: &Terms) -> Result<String> {
    Ok(cid(&described(terms)?.raw(), Codec::Raw))
}

/// Compile all rules. Returns the catalog CID. quiet shows the output of Lean only if it fails.
pub fn build(quiet: bool) -> Result<String> {
    let (sources, own) = inputs()?;
    let here = Path::new(HERE);
    replaceable(here)?;
    let (terms, block) = compile(here, &sources, own.as_deref(), quiet)?;
    need!(inputs()?.0 == sources, "Project changed while building. Run ethotype build again");
    let key = snapshot(&terms)?;
    let text = artifact(&key, &sources, &terms, block.as_deref());
    save(here, &text)?;
    remember(cache::directory("builds").as_deref(), text.as_bytes());
    Ok(key)
}

/// This is the only file owned by the build command.
fn replaceable(here: &Path) -> Result {
    let path = here.join(BUILD);
    if sys::present(&path) {
        need!(!path.is_symlink(), "Refusing to replace a symlink at {BUILD}");
        let ours = sys::regular(&path) && fs::read(&path)?.starts_with(b"{\"catalog\":");
        need!(ours, "Refusing to overwrite unrelated {BUILD}");
    }
    Ok(())
}

/// The rules in the order of their names, and the block of the author's model.
fn compile(here: &Path, sources: &Sources, own: Option<&Path>, quiet: bool) -> Result<(Terms, Option<Vec<u8>>)> {
    let work = TempDir::new()?;
    let definitions = work.path().join("definitions.ndjson");
    let own = own.map(|name| std::path::absolute(here.join(name))).transpose()?;
    let block = match &own {
        Some(own) => {
            let (block, text) = define(own, quiet)?;
            sys::create_new(&definitions, &text)?;
            Some(block)
        }
        None => None,
    };
    let export = models::Export { path: &definitions, encoding: models::Encoding::V0 };
    let model = own.as_ref().map(|source| Own { source, definitions: export, libraries: &[] });
    let mut terms = Terms::new();
    for (name, source) in sources.iter().filter(|(name, _)| !name.contains('.')) {
        let [filename, _, names @ ..] = &source[..] else { continue };
        let path = std::path::absolute(here.join(filename))?;
        let found = compiled(filename, quiet, |log, limit| export::author(&path, names, model, log, limit))?;
        let rule = match &block {
            Some(block) if found.own => models::pin(found.table, vec![block.clone()])?,
            _ => Rule::plain(found.table),
        };
        need!(inputs::names(&rule)? == names, "Unexpected predicate input declarations");
        if !quiet {
            let raw = identity::predicate(&rule)?;
            // Show what Lean understood. Authors compare it with what they meant.
            progress(&display::quoted(&found.text));
            progress(&format!("{name} {} ({} + {} bytes)", cid(&raw, Codec::Dag), raw.len(), rule.len()));
        }
        terms.insert(name.clone(), rule);
    }
    Ok((terms, block))
}

/// The cache is private to the working tree. Never upload source filenames or digests.
fn artifact(key: &str, sources: &Sources, terms: &Terms, block: Option<&[u8]>) -> String {
    let texts: BTreeMap<&str, _> =
        terms.iter().map(|(name, rule)| (name.as_str(), String::from_utf8_lossy(rule))).collect();
    let mut result = json!({"catalog": key, "inputs": sources, "terms": texts});
    if let Some(block) = block {
        let labels: Vec<&String> =
            terms.iter().filter(|(_, rule)| rule.own().is_some()).map(|(name, _)| name).collect();
        result["model"] = json!({"block": base64(block), "labels": labels});
    }
    json::canonical(&result)
}

fn save(here: &Path, text: &str) -> Result {
    let folder = if here.as_os_str().is_empty() { Path::new(".") } else { here };
    let work = TempDir::within(folder, "tmp")?;
    let staged = work.path().join(BUILD);
    let mut file = fs::File::options().write(true).create_new(true).mode(0o600).open(&staged)?;
    file.write_all(text.as_bytes())?;
    fs::rename(&staged, here.join(BUILD)).map_err(|err| Error::file(BUILD, err))
}

/// Note privately that this user compiled these rules here. A project from somewhere else could bring a build file
/// that does not match its own sources.
fn remember(root: Option<&Path>, raw: &[u8]) {
    let digest = hex(&sha256(raw));
    if let Some(root) = root {
        // Without this note the next command compiles again.
        let _ = cache::write(root, &digest, b"");
    }
    BUILT.lock().unwrap_or_else(PoisonError::into_inner).insert(digest);
}

fn compiled_here(root: Option<&Path>, raw: &[u8]) -> bool {
    let digest = hex(&sha256(raw));
    root.is_some_and(|root| root.join(&digest).is_file())
        || BUILT.lock().unwrap_or_else(PoisonError::into_inner).contains(&digest)
}

/// The rules of the last build, if this user made it here and it matches the sources.
pub fn read() -> Result<Terms> {
    let path = Path::new(BUILD);
    if !sys::regular(path) {
        return Err(outdated("The rules in this directory are not compiled yet. Run ethotype build if you trust them"));
    }
    let (sources, own) = inputs()?;
    let limit = sources.len() * (2 * models::MAX_EXPR + 1024) + 2 * ipfs::MAX_BLOCK;
    let raw = sys::read_limited(path, limit)?.ok_or_else(|| invalid!("Oversized build artifact"))?;
    if !compiled_here(cache::directory("builds").as_deref(), &raw) {
        return Err(outdated(
            "The rules in this directory were compiled somewhere else. Run ethotype build if you trust them",
        ));
    }
    let (key, terms) = restore(&raw, &sources, own.as_deref())?;
    if key != snapshot(&terms)? {
        return Err(outdated("Project changed. Run ethotype build again"));
    }
    Ok(terms)
}

fn outdated(text: &str) -> Error {
    Error::new(Kind::Outdated, text)
}

/// The catalog CID and the rules in a build artifact. The caller must compare the CID.
fn restore(raw: &[u8], sources: &Sources, own: Option<&Path>) -> Result<(String, Terms)> {
    let object = json::parse(raw)?;
    if object.get("inputs") != Some(&json!(sources)) {
        return Err(outdated("Project changed. Run ethotype build again"));
    }
    let wrong = || invalid!("Invalid project build");
    let texts = object["terms"].as_object().ok_or_else(wrong)?;
    let names = sources.keys().filter(|name| own != Some(Path::new(name)));
    need!(names.eq(texts.keys()), "Invalid project build");
    let block = own.map(|_| object["model"]["block"].as_str().and_then(unbase64).ok_or_else(wrong)).transpose()?;
    let labels = match (&block, object["model"]["labels"].as_array()) {
        (Some(_), None) => return Err(wrong()),
        (_, labels) => labels.map_or(&[][..], Vec::as_slice),
    };
    need!(
        labels.iter().all(|label| label.as_str().is_some_and(|name| texts.contains_key(name))),
        "Invalid project build"
    );
    let mut terms = Terms::new();
    for (name, text) in texts {
        let text = text.as_str().ok_or_else(wrong)?;
        let rule = match &block {
            Some(block) if labels.contains(&Value::from(name.as_str())) => models::pin(text, vec![block.clone()])?,
            _ => Rule::plain(text),
        };
        need!(inputs::names(&rule)? == sources[name][2..], "Inconsistent predicate inputs. Run ethotype build again");
        terms.insert(name.clone(), rule);
    }
    Ok((object["catalog"].as_str().unwrap_or_default().to_string(), terms))
}

/// The rules as they are now. Compiles them if they changed, like any build tool does.
pub fn current() -> Result<Terms> {
    match read() {
        Err(err) if err.kind == Kind::Outdated => {
            toolchain::require()?;
            progress("Building the rules in ethotype.toml…");
            build(true)?;
            read()
        }
        result => result,
    }
}

/// Whether ethotype.toml in this directory names Lean files.
pub fn authored() -> Result<bool> {
    let path = Path::new(catalog::FILE);
    Ok(path.is_file() && names_files(&catalog::table(&catalog::read_text(path)?)?))
}

fn names_files(entries: &toml::Table) -> bool {
    entries.values().any(|value| match value {
        toml::Value::String(name) => name.ends_with(".lean"),
        toml::Value::Table(spec) => spec.contains_key("file"),
        _ => false,
    })
}

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn base64(data: &[u8]) -> String {
    let mut out = String::new();
    for chunk in data.chunks(3) {
        let bits = chunk.iter().chain(&[0; 2]).take(3).fold(0, |bits, &byte| bits << 8 | usize::from(byte));
        for i in 0..4 {
            out.push(if i > chunk.len() { '=' } else { ALPHABET[bits >> (18 - 6 * i) & 63] as char });
        }
    }
    out
}

/// Only the spelling that base64() has.
fn unbase64(text: &str) -> Option<Vec<u8>> {
    let digits = text.trim_end_matches('=');
    let mut out = Vec::new();
    for chunk in digits.as_bytes().chunks(4) {
        let mut bits = 0;
        for i in 0..4 {
            let digit = chunk.get(i).map_or(Some(0), |c| ALPHABET.iter().position(|known| known == c))?;
            bits = bits << 6 | digit;
        }
        out.extend((1..chunk.len()).map(|i| (bits >> (24 - 8 * i)) as u8));
    }
    (base64(&out) == text).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;

    const TERM: &str = "predicate-v1\nc Demo.Code\nc True\nl 0 1\n";
    const OWN: &str = "predicate-v1\nc Demo.Code\nc Own.fact\nl 0 1\n";

    fn table(text: &str) -> toml::Table {
        text.parse().unwrap()
    }

    fn folder() -> TempDir {
        let folder = TempDir::new().unwrap();
        create(folder.path()).unwrap();
        folder
    }

    #[test]
    fn scaffold_and_source_boundaries() {
        let folder = folder();
        let here = folder.path();
        let text = fs::read_to_string(here.join("SizeLimit.lean")).unwrap();
        assert!(text.starts_with("import Bytecode\n") && !text.contains("ExitModel"));
        assert_eq!(create(here).unwrap_err().text, "Refusing to overwrite ethotype.toml");
        let found = sources(here, &table("size-limit = \"SizeLimit.lean\""), None).unwrap();
        assert_eq!(found["size-limit"], ["SizeLimit.lean".to_string(), hex(&sha256(text.as_bytes()))]);
        symlink("SizeLimit.lean", here.join("Link.lean")).unwrap();
        for bad in ["../Wrong.lean", "/etc/passwd", "Wrong.txt", "Missing.lean", "Link.lean", "", ".lean", "1.lean"] {
            assert!(sources(here, &table(&format!("x = {bad:?}")), None).is_err(), "{bad}");
        }
        assert!(sources(here, &table("x = 1"), None).is_err());
        let other = TempDir::new().unwrap();
        symlink("nowhere", other.path().join(BUILD)).unwrap();
        assert_eq!(create(other.path()).unwrap_err().text, format!("Refusing to overwrite {BUILD}"));
        assert_eq!(fs::read_dir(other.path()).unwrap().count(), 1);
    }

    #[test]
    fn malformed_input_recipes() {
        let folder = folder();
        for (spec, reason) in [
            ("inputs = [\"storage:-1\"]", ""),
            ("inputs = \"wallet:a\"", "Expected a list of at most eight input sources"),
            ("inputs = [1]", "Expected a string input source"),
            ("extra = 1", "x needs file, and optionally inputs, summary, fail and details"),
            ("inputs = [\"wallet:a\", \"wallet:a\"]", "Duplicate input source"),
            ("inputs = [\"rpc:call\"]", "Expected code:SLOT"),
        ] {
            let text = format!("x = {{ file = \"SizeLimit.lean\", {spec} }}");
            let err = sources(folder.path(), &table(&text), None).unwrap_err();
            assert!(err.text.contains(reason), "{err}");
        }
        assert!(sources(folder.path(), &table("x = { summary = \"a\" }"), None).is_err());
        let good = "x = { file = \"SizeLimit.lean\", inputs = [\"storage:0\", \"wallet:a\"], summary = \"?\" }";
        assert_eq!(sources(folder.path(), &table(good), None).unwrap()["x"][2..], ["storage:0", "wallet:a"]);
    }

    #[test]
    fn models_by_name() {
        let folder = folder();
        let here = folder.path();
        for name in ["Own", "Target", "Bytecode", "PccMine"] {
            fs::write(here.join(format!("{name}.lean")), "").unwrap();
        }
        assert_eq!(own(here, "[properties]\n").unwrap(), None);
        assert_eq!(own(here, "model = \"Own.lean\"\n").unwrap(), Some("Own.lean".into()));
        for name in ["Target", "Bytecode", "PccMine"] {
            let err = own(here, &format!("model = \"{name}.lean\"\n")).unwrap_err();
            assert_eq!(err.text, format!("Rename {name}.lean. Ethotype uses that name itself"));
        }
        for bad in ["model = \"../Own.lean\"", "model = 1", "model = \"Own\""] {
            assert!(own(here, bad).unwrap_err().text.starts_with("model must name"), "{bad}");
        }
        let err = own(here, "a = 1\nb = \n").unwrap_err();
        assert!(err.text.ends_with("(at line 2)") && !err.text.contains('\n'), "{err}");
        assert_eq!(sources(here, &table("x = \"SizeLimit.lean\""), Some(Path::new("Own.lean"))).unwrap().len(), 2);
    }

    /// Two rules, one of them with the author's model.
    fn example() -> (Sources, Terms, Vec<u8>) {
        let block = models::deflate(b"{\"meta\":{}}\n", 9);
        let entry = |items: &[&str]| items.iter().map(|item| item.to_string()).collect::<Vec<_>>();
        let sources = Sources::from([
            ("Own.lean".into(), entry(&["Own.lean", "00"])),
            ("own".into(), entry(&["Rule.lean", "01"])),
            ("plain".into(), entry(&["Plain.lean", "02"])),
        ]);
        let terms = Terms::from([
            ("own".into(), models::pin(OWN, vec![block.clone()]).unwrap()),
            ("plain".into(), Rule::plain(TERM)),
        ]);
        (sources, terms, block)
    }

    #[test]
    fn artifacts() {
        let (sources, terms, block) = example();
        let own = Some(Path::new("Own.lean"));
        let text = artifact("key", &sources, &terms, Some(&block));
        assert!(text.starts_with("{\"catalog\":\"key\",\"inputs\":{\"Own.lean\":[\"Own.lean\",\"00\"],\"own\":"));
        assert_eq!(restore(text.as_bytes(), &sources, own), Ok(("key".into(), terms.clone())));
        assert_ne!(entries(&terms).unwrap()["own"], identity::property_id(&Rule::plain(OWN)).unwrap());
        let mut changed = sources.clone();
        changed.get_mut("plain").unwrap()[1] = "03".into();
        assert_eq!(restore(text.as_bytes(), &changed, own).unwrap_err().kind, Kind::Outdated);
        let encoded = base64(&block);
        for (from, to) in [
            ("\"terms\"", "\"other\""),
            ("\"plain\":\"pred", "\"plainer\":\"pred"),
            ("\"labels\":[\"own\"]", "\"labels\":[\"absent\"]"),
            ("\"labels\":[\"own\"]", "\"labels\":[1]"),
            ("\"labels\"", "\"names\""),
            ("\"block\"", "\"blocks\""),
            (&encoded, "!"),
            (&encoded, "AAAA"),
        ] {
            assert!(text.contains(from), "{from}");
            let err = restore(text.replace(from, to).as_bytes(), &sources, own).unwrap_err();
            assert_eq!(err.kind, Kind::Invalid, "{from}: {err}");
        }
        for bad in ["", "[]", "1", "{}", "null"] {
            assert!(restore(bad.as_bytes(), &sources, own).is_err());
        }
        // Without a model there is no trace of one.
        let terms = Terms::from([("plain".to_string(), Rule::plain(TERM))]);
        assert!(!artifact("key", &sources, &terms, None).contains("model"));
    }

    #[test]
    fn input_order_is_part_of_the_build() {
        let rule =
            |inputs: &str| Terms::from([("x".into(), Rule::plain(TERM.replacen("v1", &format!("v1 {inputs}"), 1)))]);
        let (first, second) = (rule("storage:0 wallet:owner"), rule("wallet:owner storage:0"));
        assert_ne!(entries(&first).unwrap(), entries(&second).unwrap());
        let sources = Sources::from([(
            "x".to_string(),
            ["X.lean", "00", "storage:0", "wallet:owner"].map(String::from).to_vec(),
        )]);
        assert!(restore(artifact("key", &sources, &first, None).as_bytes(), &sources, None).is_ok());
        let err = restore(artifact("key", &sources, &second, None).as_bytes(), &sources, None).unwrap_err();
        assert_eq!(err.text, "Inconsistent predicate inputs. Run ethotype build again");
    }

    #[test]
    fn only_our_own_file_is_replaced() {
        let folder = TempDir::new().unwrap();
        let here = folder.path();
        let path = here.join(BUILD);
        replaceable(here).unwrap();
        save(here, "{\"catalog\":1}").unwrap();
        replaceable(here).unwrap();
        save(here, "{\"catalog\":2}").unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"{\"catalog\":2}");
        assert_eq!(fs::read_dir(here).unwrap().count(), 1);
        fs::write(&path, "mine").unwrap();
        assert!(replaceable(here).is_err());
        fs::remove_file(&path).unwrap();
        symlink("absent", &path).unwrap();
        assert!(replaceable(here).unwrap_err().text.contains("symlink"));
    }

    #[test]
    fn only_own_builds_count() {
        let folder = TempDir::new().unwrap();
        let root = Some(folder.path());
        // No other test uses these bytes.
        let (ours, foreign) = (&b"{\"catalog\":\"ours\"}"[..], b"{\"catalog\":\"foreign\"}");
        assert!(!compiled_here(root, ours) && !compiled_here(None, ours));
        // Without a cache, a build counts in this process only.
        remember(None, ours);
        assert!(compiled_here(None, ours) && !compiled_here(root, foreign));
        // Another process left this note.
        fs::write(folder.path().join(hex(&sha256(foreign))), "").unwrap();
        assert!(compiled_here(root, foreign) && !compiled_here(None, foreign));
    }

    #[test]
    fn projects_name_lean_files() {
        for (text, want) in [
            ("a = \"X.lean\"", true),
            ("a = { file = \"X.lean\" }", true),
            ("a = \"bafy\"", false),
            ("a = { cid = \"bafy\" }", false),
        ] {
            assert_eq!(names_files(&table(text)), want, "{text}");
        }
    }

    #[test]
    fn base64_like_python() {
        for (data, text) in
            [(&b""[..], ""), (b"f", "Zg=="), (b"fo", "Zm8="), (b"foo", "Zm9v"), (b"\xfb\xff\xfe\x00", "+//+AA==")]
        {
            assert_eq!((base64(data), unbase64(text).as_deref()), (text.to_string(), Some(data)));
        }
        for bad in ["Z", "Zg", "Zg=", "Zh==", "Zg===", "Zm9v\n", "Zm-v", "=", "Zg==Zg=="] {
            assert_eq!(unbase64(bad), None, "{bad:?}");
        }
    }
}
