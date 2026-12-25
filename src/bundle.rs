//! A movable, single-property copy. Only the installed checker interprets predicates.
use crate::{
    catalog,
    content::{Codec, cid, hex, sha256},
    error::{Error, Result},
    identity, invalid, ipfs,
    models::{self, Model, Rule},
    need, property_dag, sys,
};
use std::{
    collections::BTreeMap,
    fs, io,
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
};

const HEADER: &str = "# Saved by ethotype fetch\n";
/// The list of links of a model in several parts. A copy keeps it, because it names the Lean of the model.
pub const MODEL: &str = "model.cbor";
/// The preview wrote this one.
const OLD: &str = "# Saved by pcc fetch\n";

/// Digests of the reviewed, decompressed exports.
const EXPORTS: [(&str, &str); 2] = [
    ("Bytecode", "4ae97b0887e1cc18af7a5f758980edc30b1e1f89ce060814e51b14b8a306ab06"),
    ("ExitModel", "03c35fba35f614bad68add6545f51c737c97a1f8e1ee8b9a41750792d6867ca6"),
];

/// Whether ethotype.toml belongs to a saved copy.
pub fn marked(text: &str) -> bool {
    text.starts_with(HEADER) || text.starts_with(OLD)
}

/// Whether this folder holds a copy from ethotype fetch.
pub fn saved(path: &Path) -> Result<bool> {
    let manifest = path.join(catalog::FILE);
    Ok(manifest.is_file() && marked(&catalog::read_text(&manifest)?))
}

fn file(path: &Path, limit: usize) -> Result<Vec<u8>> {
    need!(sys::regular(path), "Expected a regular file at {}", path.display());
    sys::read_limited(path, limit)?.ok_or_else(|| invalid!("Oversized {}", path.display()))
}

fn check_export(model: &Model, data: Vec<u8>) -> Result<Vec<u8>> {
    match EXPORTS.iter().find(|(module, _)| *module == model.module) {
        Some((module, digest)) => {
            need!(hex(&sha256(&data)) == *digest, "definitions.ndjson differs from the reviewed {module} model")
        }
        None => need!(data == model.definitions()?, "definitions.ndjson differs from the model of this rule"),
    }
    Ok(data)
}

/// The decompressed export of the rule's model, without any network access.
pub fn definitions(rule: &Rule) -> Result<Vec<u8>> {
    let model = models::select(rule)?;
    check_export(model, model.definitions()?)
}

fn descriptor(key: &str, rule: &Rule) -> Result<Vec<u8>> {
    let data = identity::predicate(rule)?;
    need!(cid(&data, Codec::Dag) == key, "predicate.expr and its model do not match the property CID");
    Ok(data)
}

/// The rule by its name, or None for an ordinary catalog.
pub fn read(path: &Path) -> Result<Option<BTreeMap<String, Rule>>> {
    if !saved(path)? {
        return Ok(None);
    }
    let manifest = path.join(catalog::FILE);
    need!(!manifest.is_symlink(), "Expected a regular file at {}", manifest.display());
    let (entries, sources) = catalog::local(&manifest)?;
    let (Some((name, key)), 1, true) = (entries.first_key_value(), entries.len(), sources.is_empty()) else {
        return Err(invalid!("A saved copy needs one fixed property CID in ethotype.toml"));
    };
    let data = file(&path.join("predicate.expr"), models::MAX_EXPR)?;
    let root = file(&path.join("property.cbor"), 128)?;
    need!(cid(&root, Codec::Dag) == *key, "property.cbor does not match the property CID");
    // Decompression can't be undone reliably. So a copy also keeps the blocks that the CID covers, unless they
    // come with the program. Then the link in property.cbor says which model it is.
    let rule = if path.join(MODEL).exists() {
        large(path, data)?
    } else {
        let blocks = ["model.zlib", "tail.zlib"]
            .map(|part| path.join(part))
            .iter()
            .filter(|part| part.exists())
            .map(|part| file(part, ipfs::MAX_BLOCK))
            .collect::<Result<Vec<_>>>()?;
        if blocks.is_empty() { property_dag::seeded(data, &root)? } else { models::pin(data, blocks)? }
    };
    descriptor(key, &rule)?;
    let model = models::select(&rule)?;
    let size = model.parts.iter().map(|part| part.size).sum();
    check_export(model, file(&path.join("definitions.ndjson"), size)?)?;
    // statement.txt is a convenience rendering. Always inspect the checked term.
    Ok(Some(BTreeMap::from([(name.clone(), rule)])))
}

/// The rule of a copy whose model has several parts. Each part must be the block that model.cbor links.
fn large(path: &Path, data: Vec<u8>) -> Result<Rule> {
    let listed = property_dag::large(&file(&path.join(MODEL), property_dag::MAX_MANIFEST)?)?;
    let listed = listed.ok_or_else(|| invalid!("{MODEL} is not the list of the parts of a model"))?;
    let mut blocks = vec![];
    for (name, key) in models::PARTS.iter().zip(&listed) {
        let name = format!("{name}.zlib");
        let block = file(&path.join(&name), ipfs::MAX_BLOCK)?;
        need!(cid(&block, Codec::Raw) == *key, "{name} does not match its CID in {MODEL}");
        blocks.push(block);
    }
    models::pin_large(data, blocks)
}

/// Write a new directory only after checking all data. The caller renders Lean.
pub fn save(path: &Path, name: &str, key: &str, rule: &Rule, statement: &str, export: Option<Vec<u8>>) -> Result {
    catalog::validate(&BTreeMap::from([(name.to_string(), key.to_string())]))?;
    let descriptor = descriptor(key, rule)?;
    let export = match export {
        Some(data) => check_export(models::select(rule)?, data)?,
        None => definitions(rule)?,
    };
    let statement = format!("{}\n", statement.trim_end());
    let manifest = format!("{HEADER}[properties]\n{name} = \"{key}\"\n");
    let mut files: Vec<(String, &[u8])> = vec![
        ("property.cbor".into(), &descriptor),
        ("predicate.expr".into(), rule),
        ("definitions.ndjson".into(), &export),
        ("statement.txt".into(), statement.as_bytes()),
        (catalog::FILE.into(), manifest.as_bytes()),
    ];
    // The blocks of an installed model come with every installation.
    let blocks = rule.own().into_iter().flat_map(|model| model.parts.iter().zip(&model.blocks));
    files.extend(blocks.map(|(part, data)| (format!("{}.zlib", part.name), &data[..])));
    let listed = rule.own().filter(|model| model.encoding == models::Encoding::V1).map(identity::manifest);
    if let Some(listed) = &listed {
        files.push((MODEL.into(), listed));
    }
    // The new name must be free. Not even an empty directory or a dangling link may exist there.
    // Renaming the finished copy over our own empty directory makes it appear all at once.
    let parent =
        path.parent().filter(|parent| !parent.as_os_str().is_empty()).map_or(PathBuf::from("."), Path::to_path_buf);
    fs::DirBuilder::new().mode(0o700).create(path).map_err(|err| match err.kind() {
        io::ErrorKind::AlreadyExists => {
            invalid!("Refusing to overwrite {}. Choose a new directory with --out DIR", path.display())
        }
        _ => Error::file(path, err),
    })?;
    let result = sys::TempDir::within(&parent, ".ethotype-").and_then(|staged| {
        for (name, data) in files {
            sys::create_new(&staged.path().join(name), data)?;
        }
        fs::rename(staged.path(), path).map_err(|err| Error::file(path, err))
    });
    if result.is_err() {
        let _ = fs::remove_dir(path); // Only removes an empty directory, which is ours.
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    const TERM: &[u8] = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n";
    const KEY: &str = "bafyreifmyqfk4cquo7gqnnu2ra3npnutxtheqsesujb6emsltnamim2u6q";
    const EXIT: &[u8] = include_bytes!("../examples/quickstart/RightToExit.expr");
    const EXIT_KEY: &str = "bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4";

    fn terms(name: &str, rule: &Rule) -> Option<BTreeMap<String, Rule>> {
        Some(BTreeMap::from([(name.to_string(), rule.clone())]))
    }

    /// A rule with a model of its own.
    fn foreign() -> (Rule, String) {
        let rule = models::pin(TERM, vec![models::deflate(b"{}\n", 9), models::deflate(b"[]\n", 6)]).unwrap();
        let key = identity::property_id(&rule).unwrap();
        (rule, key)
    }

    #[test]
    fn move_and_read_all_models() {
        let home = sys::TempDir::new().unwrap();
        let (own, own_key) = foreign();
        for (name, key, rule, size) in [
            ("example", KEY, Rule::plain(TERM), 371317),
            ("right-to-exit", EXIT_KEY, Rule::plain(EXIT), 1298108),
            ("own-model", &own_key, own, 6),
        ] {
            let (path, moved) = (home.path().join("my copy"), home.path().join(name));
            save(&path, name, key, &rule, "rendered by Lean", None).unwrap();
            assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o700);
            fs::rename(&path, &moved).unwrap();
            assert!(saved(&moved).unwrap());
            let entries = BTreeMap::from([(name.to_string(), key.to_string())]);
            assert_eq!(catalog::local(&moved.join(catalog::FILE)).unwrap(), (entries, BTreeMap::new()));
            assert_eq!(read(&moved).unwrap(), terms(name, &rule));
            assert_eq!(fs::read_to_string(moved.join("statement.txt")).unwrap(), "rendered by Lean\n");
            assert_eq!(fs::read(moved.join("predicate.expr")).unwrap(), rule[..]);
            assert_eq!(fs::read(moved.join("property.cbor")).unwrap(), identity::predicate(&rule).unwrap());
            let export = definitions(&rule).unwrap();
            assert_eq!(export.len(), size);
            assert_eq!(fs::read(moved.join("definitions.ndjson")).unwrap(), export);
            // An edited rendering and arbitrary local Lean sources are never inputs.
            fs::write(moved.join("statement.txt"), "wrong").unwrap();
            fs::write(moved.join("Model.lean"), "invalid").unwrap();
            assert_eq!(read(&moved).unwrap(), terms(name, &rule));
        }
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 3);
    }

    #[test]
    fn the_link_in_a_copy_says_which_model_it_has() {
        // The same table with a link to the other installed model is another rule. Its copy keeps no blocks either.
        let home = sys::TempDir::new().unwrap();
        let root = identity::root(&identity::model_cid(models::exit()), &cid(TERM, Codec::Raw));
        let (key, rule) = (cid(&root, Codec::Dag), property_dag::seeded(TERM.to_vec(), &root).unwrap());
        assert!(models::select(&rule).unwrap() == models::exit() && rule != Rule::plain(TERM));
        let path = home.path().join("copy");
        save(&path, "x", &key, &rule, "statement", None).unwrap();
        assert_eq!(fs::read_dir(&path).unwrap().count(), 5);
        assert_eq!(fs::read(path.join("definitions.ndjson")).unwrap().len(), 1298108);
        assert_eq!(read(&path).unwrap(), terms("x", &rule));
        // A rule with a model of its own needs the blocks in its copy.
        let ((own, key), path) = (foreign(), home.path().join("own"));
        save(&path, "x", &key, &own, "statement", None).unwrap();
        fs::remove_file(path.join("model.zlib")).unwrap();
        assert!(read(&path).is_err());
        fs::remove_file(path.join("tail.zlib")).unwrap();
        assert_eq!(read(&path).unwrap_err().text, "This copy lacks the Lean definitions that property.cbor links");
    }

    #[test]
    fn a_copy_keeps_a_model_in_several_parts() {
        let home = sys::TempDir::new().unwrap();
        let text: Vec<u8> = (0..200_000).flat_map(|i| format!("{i:011}\n").into_bytes()).collect();
        let rule = models::pin_large(TERM, models::cut(&text).unwrap()).unwrap();
        let (key, path) = (identity::property_id(&rule).unwrap(), home.path().join("copy"));
        save(&path, "x", &key, &rule, "statement", None).unwrap();
        let mut names: Vec<_> = fs::read_dir(&path).unwrap().map(|entry| entry.unwrap().file_name()).collect();
        names.sort();
        let expected = [
            "definitions.ndjson",
            "ethotype.toml",
            "model.cbor",
            "part-00.zlib",
            "part-01.zlib",
            "part-02.zlib",
            "predicate.expr",
            "property.cbor",
            "statement.txt",
        ];
        assert_eq!(names, expected);
        assert_eq!(fs::read(path.join("definitions.ndjson")).unwrap(), text);
        assert_eq!(fs::read(path.join(MODEL)).unwrap(), identity::manifest(rule.own().unwrap()));
        assert_eq!(read(&path).unwrap(), terms("x", &rule));
        // Every file is checked against the CID, and the parts against their links.
        for name in ["model.cbor", "part-00.zlib", "part-02.zlib", "definitions.ndjson"] {
            let target = path.join(name);
            let original = fs::read(&target).unwrap();
            for changed in [&original[..original.len() - 1], &[&original[..], b"\n"].concat()] {
                fs::write(&target, changed).unwrap();
                assert!(read(&path).is_err(), "changed {name}");
            }
            fs::remove_file(&target).unwrap();
            assert!(read(&path).is_err(), "missing {name}");
            fs::write(&target, original).unwrap();
        }
        let (first, second) = (path.join("part-00.zlib"), path.join("part-01.zlib"));
        let (one, two) = (fs::read(&first).unwrap(), fs::read(&second).unwrap());
        fs::write(&first, &two).unwrap();
        fs::write(&second, &one).unwrap();
        assert_eq!(read(&path).unwrap_err().text, "part-00.zlib does not match its CID in model.cbor");
        fs::write(&first, one).unwrap();
        fs::write(&second, two).unwrap();
        // A list for another Lean is refused by name, whatever else the copy holds.
        let listed: Vec<_> = rule.own().unwrap().parts.iter().map(|part| part.cid.as_str()).collect();
        fs::write(path.join(MODEL), identity::large_index("4.40.0", &listed)).unwrap();
        let error = "These Lean definitions need Lean 4.40.0. This version of ethotype checks with Lean 4.36.0";
        assert_eq!(read(&path).unwrap_err().text, error);
        fs::write(path.join(MODEL), identity::manifest(rule.own().unwrap())).unwrap();
        assert_eq!(read(&path).unwrap(), terms("x", &rule));
    }

    #[test]
    fn a_copy_saved_by_the_preview_still_reads() {
        let home = sys::TempDir::new().unwrap();
        let path = home.path().join("copy");
        save(&path, "example", KEY, &Rule::plain(TERM), "rendered by Lean", None).unwrap();
        let manifest = path.join(catalog::FILE);
        let text = fs::read_to_string(&manifest).unwrap();
        assert_eq!(text, format!("# Saved by ethotype fetch\n[properties]\nexample = \"{KEY}\"\n"));
        fs::write(&manifest, text.replace("ethotype fetch", "pcc fetch")).unwrap();
        assert_eq!(read(&path).unwrap(), terms("example", &Rule::plain(TERM)));
    }

    #[test]
    fn an_ordinary_catalog_stays_ordinary() {
        let home = sys::TempDir::new().unwrap();
        assert_eq!(read(home.path()).unwrap(), None);
        fs::write(home.path().join(catalog::FILE), format!("[properties]\nx = \"{KEY}\"\n")).unwrap();
        fs::write(home.path().join("property.cbor"), "unrelated download").unwrap();
        assert_eq!(read(home.path()).unwrap(), None);
    }

    #[test]
    fn invalid_input_leaves_no_directory() {
        let home = sys::TempDir::new().unwrap();
        let (term, exit) = (Rule::plain(TERM), Rule::plain(EXIT));
        for (name, key, export) in [
            ("../x", KEY, None),
            ("x", EXIT_KEY, None),
            ("x", KEY, Some(definitions(&exit).unwrap())),
            ("x", KEY, Some(vec![])),
        ] {
            assert!(save(&home.path().join("copy"), name, key, &term, "statement", export).is_err());
        }
        let (own, key) = foreign();
        assert!(save(&home.path().join("copy"), "x", &key, &own, "", Some(b"{}\n".to_vec())).is_err());
        assert!(save(&home.path().join("absent/copy"), "x", KEY, &term, "statement", None).is_err());
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 0);
    }

    #[test]
    fn the_destination_must_be_free() {
        let home = sys::TempDir::new().unwrap();
        let (folder, link, dangling, existing) = (
            home.path().join("folder"),
            home.path().join("link"),
            home.path().join("dangling"),
            home.path().join("file"),
        );
        fs::create_dir(&folder).unwrap();
        symlink(&folder, &link).unwrap();
        symlink("nowhere", &dangling).unwrap();
        fs::write(&existing, "unchanged").unwrap();
        for path in [&folder, &link, &dangling, &existing] {
            let error = save(path, "x", KEY, &Rule::plain(TERM), "statement", None).unwrap_err();
            assert!(error.text.contains("Refusing to overwrite"), "{error}");
        }
        assert_eq!(fs::read_to_string(&existing).unwrap(), "unchanged");
        assert_eq!(fs::read_dir(&folder).unwrap().count(), 0);
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 4);
    }

    #[test]
    fn modified_missing_or_linked_files_are_rejected() {
        let home = sys::TempDir::new().unwrap();
        let path = home.path().join("copy");
        let (own, key) = foreign();
        save(&path, "x", &key, &own, "statement", None).unwrap();
        for name in
            ["property.cbor", "predicate.expr", "definitions.ndjson", "ethotype.toml", "model.zlib", "tail.zlib"]
        {
            let target = path.join(name);
            let original = fs::read(&target).unwrap();
            let mut changed = original.clone();
            if name == "ethotype.toml" {
                changed = String::from_utf8(changed).unwrap().replace(&key, EXIT_KEY).into_bytes();
            } else {
                *changed.last_mut().unwrap() ^= 1;
            }
            fs::write(&target, changed).unwrap();
            assert!(read(&path).is_err(), "changed {name}");
            fs::remove_file(&target).unwrap();
            if name != "ethotype.toml" {
                assert!(read(&path).is_err(), "missing {name}");
            }
            let other = home.path().join(name);
            fs::write(&other, &original).unwrap();
            symlink(&other, &target).unwrap();
            assert!(read(&path).is_err(), "linked {name}");
            fs::remove_file(&target).unwrap();
            fs::write(&target, original).unwrap();
        }
        assert_eq!(read(&path).unwrap(), terms("x", &own));
        fs::write(path.join("predicate.expr"), [TERM, &vec![0; models::MAX_EXPR]].concat()).unwrap();
        assert!(read(&path).unwrap_err().text.contains("Oversized"));
    }
}
