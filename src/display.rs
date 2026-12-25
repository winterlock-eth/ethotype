//! Presentation of public observations. No text here participates in verification.
use crate::{
    VERSION,
    catalog::{Catalog, Note},
    content::{hex, printable, sha256},
    error::Result,
    ethereum::Snapshot,
    inputs, json, lean_source,
    library::Overview,
    models::Rule,
    uint::U256,
    world::World,
};
use serde_json::json;
use std::{fmt::Write, path::Path};

/// ethotype --version. The digest covers every file that decides about a verdict.
pub fn version() -> String {
    let pin = lean_source!("lean-toolchain");
    let files: [&[u8]; 13] = [
        include_bytes!("verifier.rs"),
        include_bytes!("lean/check.rs"),
        include_bytes!("models.rs"),
        include_bytes!("identity.rs"),
        include_bytes!("composition.rs"),
        include_bytes!("inputs.rs"),
        pin,
        lean_source!("Bytecode.lean"),
        lean_source!("ExitModel.lean"),
        lean_source!("Verify.lean"),
        lean_source!("PccCodec.lean"),
        lean_source!("PccModel.lean"),
        lean_source!("Predicate.lean"),
    ];
    let digest = hex(&sha256(&files.map(sha256).concat()));
    format!("Ethotype {VERSION} (checker {}, {})", &digest[..12], String::from_utf8_lossy(pin).trim())
}

/// Text from a catalog, a file or a service must never look like a verdict. Move such a line by a space.
pub fn harmless(text: &str) -> String {
    let mut out = String::new();
    // Every character that ends a line for some reader, such as a form feed or the Unicode line separator.
    let ends = ['\n', '\r', '\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}', '\u{2029}'];
    for (index, line) in text.split_inclusive(ends).enumerate() {
        if index > 0 && ["PASS", "FAIL"].iter().any(|word| line.starts_with(word)) {
            out.push(' ');
        }
        out.push_str(line);
    }
    out
}

/// The same for a text that starts a line itself.
pub fn quoted(text: &str) -> String {
    harmless(&format!("\n{text}")).split_off(1)
}

/// A file name can hold anything, even line breaks.
pub fn filename(path: &Path) -> String {
    match path.to_str() {
        Some(text) if text.chars().all(printable) => text.into(),
        _ => escaped(&path.to_string_lossy()),
    }
}

/// One word for a shell, like shlex.quote in Python.
pub fn shell(word: &str) -> String {
    let safe = |c: char| c.is_ascii_alphanumeric() || "_@%+=:,./-".contains(c);
    if !word.is_empty() && word.chars().all(safe) {
        return word.into();
    }
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

/// A path that would be unsafe to print, like ascii() in Python.
fn escaped(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') { '"' } else { '\'' };
    let mut out = String::from(quote);
    for c in text.chars() {
        let _ = match c {
            '\\' => write!(out, "\\\\"),
            '\n' => write!(out, "\\n"),
            '\r' => write!(out, "\\r"),
            '\t' => write!(out, "\\t"),
            c if c == quote => write!(out, "\\{c}"),
            ' '..='~' => write!(out, "{c}"),
            c if (c as u32) < 0x100 => write!(out, "\\x{:02x}", c as u32),
            c if (c as u32) < 0x10000 => write!(out, "\\u{:04x}", c as u32),
            c => write!(out, "\\U{:08x}", c as u32),
        };
    }
    out.push(quote);
    out
}

/// Start with what a catalog says about the rule, if anything.
pub fn overview(rule: &Rule, reference: &str, about: Option<&(String, Note)>) -> Result<String> {
    let mut lines = vec![];
    if let Some((source, note)) = about {
        lines.extend(["summary", "details"].iter().filter_map(|part| note.get(*part)).map(|text| quoted(text)));
        lines.push(format!("This description comes from {source}. The Lean below is the exact rule."));
        lines.push(String::new());
    }
    let names = inputs::names(rule)?;
    let (paths, scalars) = inputs::split(&names);
    if !names.is_empty() {
        lines.push(format!("Arguments    runtime, {}", names.join(", ")));
    }
    let deployed = !paths.is_empty() || scalars.iter().any(|name| !name.starts_with("wallet:"));
    let wallet = scalars.iter().filter_map(|name| name.strip_prefix("wallet:"));
    let flags: String = wallet.map(|name| format!(" --input {name}=VALUE")).collect();
    let (target, hint) = if deployed {
        ("ADDRESS", "Ethotype asks a public Ethereum service, or yours if ETH_RPC_URL is set.")
    } else {
        ("TARGET", "TARGET is a contract address or a file with runtime bytecode.")
    };
    lines.push(format!("Check        ethotype check {reference} {target}{flags}"));
    lines.push(format!("             {hint}"));
    Ok(lines.join("\n"))
}

/// Everything that one check has found out.
#[derive(Debug, Default)]
pub struct Record {
    pub property: String,
    pub target: String,
    /// PASS, FAIL or UNKNOWN
    pub verdict: String,
    pub reason: Option<String>,
    pub proof: Option<String>,
    pub components: Vec<String>,
    pub codes: Vec<String>,
    pub observed: Option<Observations>,
}

#[derive(Debug)]
pub struct Observations {
    pub runtime: String,
    /// In the order of the declaration.
    pub inputs: Vec<(String, U256)>,
    /// Number and hash.
    pub block: Option<(String, String)>,
    pub service: Option<String>,
}

pub fn observations(world: &dyn World, snapshot: &Snapshot, row: &[U256], names: &[String]) -> Observations {
    let (_, scalars) = inputs::split(names);
    let block = snapshot.block.clone().zip(snapshot.block_hash.clone());
    // The snapshot names only a preset service. A configured address can hold a key.
    let service = world.provenance(snapshot).split_once(" rpc=").map(|(_, host)| host.to_string());
    Observations {
        runtime: hex(&sha256(&snapshot.code)),
        inputs: scalars.into_iter().zip(row.iter().copied()).collect(),
        service: service.filter(|_| block.is_some()),
        block,
    }
}

impl Record {
    /// One line of canonical JSON. Unknown fields are left out.
    pub fn json(&self) -> String {
        let mut record = json!({"property": self.property, "target": self.target, "verdict": self.verdict});
        if let Some(observed) = &self.observed {
            let inputs = observed.inputs.iter().map(|(name, value)| (name.clone(), value.hex().into()));
            record["runtime_sha256"] = json!(observed.runtime);
            record["inputs"] = serde_json::Value::Object(inputs.collect());
            record["checker"] = json!(version());
            if let Some((number, hash)) = &observed.block {
                record["block"] = json!(number);
                record["block_hash"] = json!(hash);
            }
            if let Some(service) = &observed.service {
                record["rpc"] = json!(service);
            }
        }
        for (name, value) in [("reason", &self.reason), ("proof", &self.proof)] {
            if let Some(value) = value {
                record[name] = json!(value);
            }
        }
        if !self.components.is_empty() {
            record["components"] = json!(self.components);
            record["codes"] = json!(self.codes);
        }
        json::canonical(&record)
    }

    /// The verdict for people. Scripts get one line or JSON instead.
    pub fn answer(&self, reference: &str, about: Option<&(String, Note)>) -> String {
        let note = |part: &str| about.and_then(|(_, note)| note.get(part)).map(String::as_str);
        let text = match self.verdict.as_str() {
            "UNKNOWN" => self.reason.as_deref().unwrap_or_default(),
            "PASS" if note("summary").is_some() => "Yes.",
            "PASS" => "The rule holds.",
            _ => note("fail").unwrap_or("The rule does not hold."),
        };
        let mut out = String::new();
        if let (Some(summary), Some((source, _))) = (note("summary"), about) {
            out += &format!("\n{}  ({source})\n", quoted(summary));
        }
        out += &format!("\n{}  {}\n\n", self.verdict, harmless(text));
        if self.verdict != "UNKNOWN" {
            out += "This is proved for exactly this bytecode.\n";
        }
        let same = reference == self.property;
        let rule = if same { reference.into() } else { format!("{reference}  {}", self.property) };
        let mut rows = vec![("Rule", rule), ("Target", self.target.clone())];
        if let Some(observed) = &self.observed {
            rows.extend(observed.inputs.iter().map(|(name, value)| (name.as_str(), value.hex())));
            rows.extend(observed.block.iter().map(|(number, _)| ("Block", number.clone())));
            rows.extend(observed.service.iter().map(|service| ("Ethereum", service.clone())));
            rows.push(("Code", format!("sha256 {}", observed.runtime)));
        }
        rows.extend(self.proof.iter().map(|proof| ("Proof", proof.clone())));
        let rows: Vec<_> = rows.iter().map(|(name, value)| format!("{name:<9}  {}", harmless(value))).collect();
        out + &rows.join("\n")
    }
}

/// Print usable names. Descriptions only go to people, so that scripts can split each line.
pub fn listing(catalog: &Catalog, source: Option<&str>, people: bool) -> String {
    let prefix = source.map_or(String::new(), |source| format!("{source}/"));
    let width = catalog.entries.keys().map(String::len).max().unwrap_or(0);
    let mut lines = vec![];
    for (label, key) in &catalog.entries {
        lines.push(format!("{prefix}{label:<width$}  {key}"));
        let summary = catalog.notes.get(label).and_then(|note| note.get("summary"));
        lines.extend(summary.filter(|_| people).map(|summary| format!("  {summary}")));
    }
    if source.is_none() {
        lines.push("\nUse ethotype list --all for known catalogs and fetched copies.".into());
    }
    lines.join("\n")
}

pub fn library_overview(data: &Overview) -> String {
    let mut lines: Vec<String> = vec![];
    if !data.fetched.is_empty() {
        lines.push("Fetched copies".into());
        for copy in &data.fetched {
            let path = copy.path.to_string_lossy();
            lines.push(if path.chars().all(printable) && copy.path.to_str().is_some() {
                format!("  cd {} && ethotype show {}", shell(&path), copy.name)
            } else {
                format!("  {}  {}", copy.name, escaped(&path))
            });
        }
        lines.push(String::new());
    }
    if data.catalogs.is_empty() {
        // No catalog comes with the program. The domain is only an example.
        lines.push(
            "No known catalogs. Read one with ethotype list DOMAIN, for example ethotype list winterlock.app.".into(),
        );
        return lines.join("\n");
    }
    lines.push("Known catalogs  ·  offline view".into());
    for (domain, properties) in &data.catalogs {
        lines.push(format!("  {domain}  (cached)"));
        lines.extend(properties.keys().map(|label| format!("    {domain}/{label}")));
    }
    lines.push("\nRefresh a catalog with ethotype list DOMAIN. Read a rule with ethotype show DOMAIN/NAME.".into());
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    #[test]
    fn file_names_stay_in_their_line() {
        assert_eq!(filename(Path::new("a b.pcc")), "a b.pcc");
        assert_eq!(filename(Path::new("a\nPASS \u{1b}[2J.pcc")), "'a\\nPASS \\x1b[2J.pcc'");
        assert_eq!(filename(Path::new("\u{202e}.pcc")), "'\\u202e.pcc'");
    }

    use super::*;
    use std::collections::BTreeMap;

    fn note(texts: &[(&str, &str)]) -> (String, Note) {
        let texts = texts.iter().map(|(name, text)| (name.to_string(), text.to_string()));
        ("example.org".into(), texts.collect())
    }

    #[test]
    fn foreign_lines_are_no_verdicts() {
        assert_eq!(harmless("PASS a"), "PASS a");
        assert_eq!(harmless("x\nPASS a\nFAIL\r\nPASSED\nok\rFAIL"), "x\n PASS a\n FAIL\r\n PASSED\nok\r FAIL");
        // Python's splitlines and other readers end a line at these too.
        for end in ['\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}', '\u{2029}'] {
            assert_eq!(harmless(&format!("x{end}PASS a")), format!("x{end} PASS a"));
        }
        assert_eq!(quoted("PASS a\nb\n"), " PASS a\nb\n");
        assert_eq!(quoted(""), "");
    }

    #[test]
    fn words_for_a_shell() {
        for (word, expected) in [
            ("a/b-1.hex", "a/b-1.hex"),
            ("", "''"),
            ("my copy", "'my copy'"),
            ("it's", "'it'\"'\"'s'"),
            ("$(x)", "'$(x)'"),
            ("é", "'é'"),
        ] {
            assert_eq!(shell(word), expected);
        }
        assert_eq!(escaped("a\n\u{1b}é\u{202e}\u{1f600}'\\"), r#""a\n\x1b\xe9\u202e\U0001f600'\\""#);
        assert_eq!(escaped("'\""), r#"'\'"'"#);
    }

    #[test]
    fn a_rule_is_shown_with_its_check() {
        let rule = |inputs: &str| Rule::plain(format!("predicate-v1{inputs}\nc True\n"));
        let text = overview(&rule(""), "winterlock.app/right-to-exit", None).unwrap();
        // The words of a catalog need a catalog. A name alone promises nothing.
        assert_eq!(
            text,
            "Check        ethotype check winterlock.app/right-to-exit TARGET\n             \
             TARGET is a contract address or a file with runtime bytecode."
        );
        let about = note(&[("summary", "Can the owner leave?"), ("details", "FAIL is no verdict here.")]);
        let text = overview(&rule(" storage:0 wallet:owner"), "exit", Some(&about)).unwrap();
        assert!(
            text.starts_with(
                "Can the owner leave?\n FAIL is no verdict here.\nThis description comes from example.org."
            )
        );
        assert!(text.contains(
            "\n\nArguments    runtime, storage:0, wallet:owner\nCheck        ethotype check exit \
                               ADDRESS --input owner=VALUE\n"
        ));
    }

    #[test]
    fn records() {
        let mut record = Record {
            property: "bafyx".into(),
            target: "0x01".into(),
            verdict: "PASS".into(),
            proof: Some("bafkx".into()),
            components: vec!["bafky".into()],
            codes: vec!["0x02".into()],
            observed: Some(Observations {
                runtime: "00".into(),
                inputs: vec![("storage:0".into(), 10.into())],
                block: Some(("0x7".into(), "0xef".into())),
                service: Some("node.example".into()),
            }),
            ..Record::default()
        };
        let value: serde_json::Value = serde_json::from_str(&record.json()).unwrap();
        let mut expected = json!({
            "property": "bafyx", "target": "0x01", "verdict": "PASS", "proof": "bafkx", "components": ["bafky"],
            "codes": ["0x02"], "runtime_sha256": "00", "inputs": {"storage:0": U256::from(10).hex()},
            "block": "0x7", "block_hash": "0xef", "rpc": "node.example",
        });
        expected["checker"] = version().into();
        assert_eq!(value, expected);
        assert!(!record.json().contains('\n'));
        let text = record.answer("rule", None);
        assert!(text.starts_with("\nPASS  The rule holds.\n\nThis is proved for exactly this bytecode.\n"), "{text}");
        assert!(text.contains("Rule       rule  bafyx\n") && text.contains("Ethereum   node.example\n"), "{text}");
        record.verdict = "FAIL".into();
        assert!(record.answer("bafyx", None).contains("\nFAIL  The rule does not hold.\n"));
        (record.verdict, record.reason) = ("UNKNOWN".into(), Some("No.\nPASS".into()));
        let text = record.answer("bafyx", None);
        assert!(text.contains("\nUNKNOWN  No.\n PASS\n") && !text.contains("proved"), "{text}");
    }

    #[test]
    fn lists() {
        let entries = BTreeMap::from([("a".to_string(), "bafyx".to_string()), ("long".into(), "bafyy".into())]);
        let notes = BTreeMap::from([("a".to_string(), note(&[("summary", "Is it?")]).1)]);
        let known = Catalog { entries, notes, indexes: vec![] };
        assert_eq!(listing(&known, Some("a.b"), false), "a.b/a     bafyx\na.b/long  bafyy");
        assert_eq!(listing(&known, Some("a.b"), true), "a.b/a     bafyx\n  Is it?\na.b/long  bafyy");
        assert!(
            listing(&known, None, false)
                .ends_with("\n\nUse ethotype list --all for known catalogs and fetched copies.")
        );
        let data = Overview { catalogs: BTreeMap::from([("a.b".to_string(), known.entries)]), fetched: vec![] };
        let text = library_overview(&data);
        assert!(
            text.starts_with("Known catalogs  ·  offline view\n  a.b  (cached)\n    a.b/a\n    a.b/long\n\n"),
            "{text}"
        );
    }

    #[test]
    fn version_names_the_checker_and_lean() {
        let text = version();
        let digest = text.split_once("(checker ").unwrap().1.split(',').next().unwrap();
        assert!(digest.len() == 12 && digest.bytes().all(|c| c.is_ascii_hexdigit()), "{text}");
        assert!(text.starts_with(&format!("Ethotype {VERSION} (")) && text.ends_with(')') && text.contains("lean4"));
    }
}
