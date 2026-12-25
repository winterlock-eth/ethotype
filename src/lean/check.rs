//! Ask the unmodified verifier in a fresh private folder. A compiler error, crash or timeout must never be confused
//! with a checked negative result.
use super::{
    Limit, Log,
    layers::{self, Source},
    modules,
};
use crate::{
    content::{hex, sha256},
    error::Result,
    identity, invalid,
    models::{self, Encoding, Export, Layer, Rule, Shelf},
    need,
    sys::{self, Limits, TempDir},
    toolchain,
};
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
};

/// macOS cannot limit address space. Lean's own -M limit applies everywhere.
const LIMITS: Limits = Limits { cpu_seconds: Some(35), memory: Some(6 << 30) };
const MEMORY_MB: u64 = 3072;
/// For a rule on a model in several parts. The address space is twice Lean's own limit, as above.
const LARGE: Limits =
    Limits { cpu_seconds: Some(models::LARGE_CPU_SECONDS), memory: Some(models::LARGE_MEMORY_MB << 21) };
/// For a proof that names a library, which is loaded on such a model.
const SHELVED: Limits =
    Limits { cpu_seconds: Some(models::LIBRARY_CPU_SECONDS), memory: Some(models::LIBRARY_MEMORY_MB << 21) };

#[derive(Debug, Clone, Copy)]
pub enum Question<'a> {
    /// Print the rule, or a definition of its model.
    Inspect { rule: &'a Rule, name: Option<&'a str> },
    /// verify, validate or prepare an uncompressed proof. libraries are those that a proof-v3 names, from the
    /// model of the rule upwards, as `identity::chain` returns them.
    Proof {
        action: &'a str,
        rule: &'a Rule,
        code: &'a [u8],
        proof: &'a [u8],
        values: &'a [String],
        libraries: &'a [Layer],
    },
    /// link-check or link-validate a private folder, assembled from verified IPFS blocks and local observations.
    Link { action: &'a str, folder: &'a Path },
}

/// The answer of Lean without its line break. Everything else is an error, never a verdict.
/// A rule brings its own model along. definitions names the export of one for a rule that does not.
pub fn ask(question: Question, definitions: Option<Export>, log: &mut Log, limit: Limit) -> Result<String> {
    let work = TempDir::new()?;
    // The verifier gets private copies, so nobody can exchange a file between two steps.
    let file = |name: &str, data: &[u8]| -> Result<OsString> {
        let path = work.path().join(name);
        sys::create_new(&path, data)?;
        Ok(path.into())
    };
    let (action, mut args) = match question {
        Question::Inspect { name, .. } => ("inspect", name.map(OsString::from).into_iter().collect()),
        Question::Proof { action, code, proof, values, .. } => {
            let mut args = vec![
                file("runtime.hex", hex(code).as_bytes())?,
                hex(&sha256(code)).into(),
                file("evidence.pcc", proof)?,
            ];
            args.extend(values.iter().map(OsString::from));
            (action, args)
        }
        Question::Link { action, folder } => (action, vec![folder.into()]),
    };
    // The definitions of the rule, if they are no installed model: those that the caller names by a file, or
    // else the rule's own, whose text is written once Lean is known to need it.
    let mut own = definitions.map(|export| (export.path.to_path_buf(), export.encoding));
    let mut linked = None;
    let module = match question {
        Question::Inspect { rule, .. } | Question::Proof { rule, .. } => {
            args.insert(0, file("predicate.expr", rule)?);
            linked = rule.own().filter(|_| own.is_none()).map(|model| (rule, model));
            let model = models::select(rule)?;
            if own.is_some() || linked.is_some() { "Bytecode" } else { model.module }
        }
        Question::Link { .. } => "Bytecode",
    };
    // A model in several parts rests on Init and Std alone. Lean loads those for the kernel by itself.
    let encoding = own.as_ref().map(|(_, encoding)| *encoding).or(linked.map(|(_, model)| model.encoding));
    let large = encoding == Some(Encoding::V1);
    // The libraries of a proof follow such a model, each as a text of its own.
    let libraries = match question {
        Question::Proof { libraries, .. } => libraries,
        _ => &[],
    };
    need!(libraries.is_empty() || large, "A library needs a rule on a model in several parts");
    need!(libraries.len() <= models::MAX_LIBRARIES, "A proof names at most {} libraries", models::MAX_LIBRARIES);
    let checker = modules::stage(work.path(), log, limit)?;
    // Such a model and its libraries are layers. A check keeps those that it replays as modules, and the next
    // check gets the modules in place of the texts. A layer is known by the CID of its list of links.
    let mut model = None;
    if let (true, Some(_), Some((_, linked))) = (large, &checker, linked) {
        model = Some(identity::model_cid(linked));
    } else if let (true, Some(_), Some((path, _))) = (large, &checker, &own) {
        // Lean gets a copy of the file of a caller, so that it reads the text that this CID is of. A text that
        // has no parts, and so no CID, is left to Lean as it is.
        let text = sys::read_limited(path, models::MAX_LARGE).ok().flatten();
        if let Some((cid, text)) = text.and_then(|text| Some((identity::large_cid(&text).ok()?, text))) {
            own = Some((file("model.ndjson", &text)?.into(), Encoding::V1));
            model = Some(cid);
        }
    }
    let staged = layers::stage(checker.as_deref(), &chain(model, libraries), work.path(), log, limit);
    let source = |at: usize| staged.sources.get(at).unwrap_or(&Source::Replay(None));
    let replayed = |at: usize| !matches!(source(at), Source::Kept(_));
    if let Some((rule, _)) = linked.filter(|_| replayed(0)) {
        own = models::stage(rule, work.path())?;
    }
    // Importing takes longest, so Lean imports the model once, for the compiled verifier
    // and for the kernel. The model must come first. -t0 is the default of importModules.
    let program = file("Check.lean", format!("import {module}\nimport Verify\nexample := keepImports%\n").as_bytes())?;
    let mut command = toolchain::command("lean")?;
    super::imports(&mut command, work.path())?;
    command.current_dir(work.path());
    let (memory, limits) = limits(large, libraries.len(), staged.kept);
    command.args(["-t0", "-M", &memory.to_string(), "-j1", "-s", "65536", "--run"]).arg(program);
    match (source(0), &own) {
        (Source::Kept(name), _) if large => drop(command.args(["--kept", name])),
        (source, Some((path, encoding))) => {
            command.args(Export { path, encoding: *encoding }.args()).args(source.keep());
        }
        (_, None) => {}
    }
    for (at, layer) in libraries.iter().enumerate() {
        match source(at + 1) {
            Source::Kept(name) => drop(command.args(["--kept-library", &layer.cid, name])),
            source => {
                let path = PathBuf::from(file(&format!("library-{at}.ndjson"), &layer.library.text()?)?);
                command.args(Shelf { cid: &layer.cid, path: &path }.args()).args(source.keep());
            }
        }
    }
    let (status, output) = log.run(command.arg(module).arg(action).args(args), limit, limits, true)?;
    need!(status.success(), "Lean did not accept this. It ended with {status}");
    let answer = answer(action, &output).ok_or_else(|| invalid!("Lean gave an unexpected answer"))?;
    // Only now: every layer that Lean replayed has passed, within the limits of one check.
    staged.keep();
    Ok(answer)
}

/// What Lean may use in a check: its own limit in MB, and the limits of the process. kept is the size of the
/// modules that the check imports in place of texts.
///
/// A rule on a model in several parts has the limits of a replay, and so has a proof with libraries, whether the
/// kernel replays the texts or Lean imports their modules. The rule and the proof take their own time of that. So
/// a proof that has its answer on the first check has it on every later one, and does not lose it because its
/// layers are kept. Lean maps a module into its memory, so the modules add their size.
fn limits(large: bool, libraries: usize, kept: u64) -> (u64, Limits) {
    let (memory, limits) = match (libraries, large) {
        (1.., _) => (models::LIBRARY_MEMORY_MB, SHELVED),
        (0, true) => (models::LARGE_MEMORY_MB, LARGE),
        (0, false) => (MEMORY_MB, LIMITS),
    };
    let memory = memory + kept.div_ceil(1 << 20);
    (memory, Limits { memory: Some(memory << 21), ..limits })
}

/// The CIDs that the layers of a check are kept under: the model in several parts, and each library on it as long
/// as it rests on the layer before. They follow from the blocks, like the texts that Lean gets. So a kept module
/// is of exactly the text that Lean would replay in its place, on exactly these layers below.
fn chain(model: Option<String>, libraries: &[Layer]) -> Vec<String> {
    let mut cids: Vec<String> = model.into_iter().collect();
    for layer in libraries {
        let cid = identity::library_cid(&layer.library);
        if cids.last().is_none_or(|below| layer.library.base() != below) || cid != layer.cid {
            break;
        }
        cids.push(cid);
    }
    cids
}

/// The only outputs that count, after a clean end of Lean.
fn answer(action: &str, output: &[u8]) -> Option<String> {
    let text = std::str::from_utf8(output).ok()?.strip_suffix('\n')?;
    let expected = match action {
        "inspect" => !text.trim().is_empty(),
        "prepare" => text.strip_prefix("PROGRAM ").is_some_and(|program| !program.is_empty()),
        "verify" => matches!(text, "PASS" | "FAIL"),
        "validate" => matches!(text, "PASS" | "FAIL" | "CHECKED"),
        "link-validate" => text == "CHECKED",
        "link-check" => text.split('\n').all(|line| matches!(line, "PASS" | "FAIL")),
        _ => false,
    };
    expected.then(|| text.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::Library;
    use std::sync::Arc;

    #[test]
    fn a_check_has_the_same_limits_on_texts_and_on_their_modules() {
        let mb = 1u64 << 20;
        let all = |large, libraries, kept| {
            let (lean, process) = limits(large, libraries, kept);
            (process.cpu_seconds.unwrap(), lean, process.memory.unwrap())
        };
        // What a rule on a model in several parts may use, and what a proof with one library or with four.
        let kinds = [
            (0, models::LARGE_CPU_SECONDS, models::LARGE_MEMORY_MB),
            (1, models::LIBRARY_CPU_SECONDS, models::LIBRARY_MEMORY_MB),
            (models::MAX_LIBRARIES, models::LIBRARY_CPU_SECONDS, models::LIBRARY_MEMORY_MB),
        ];
        for (libraries, seconds, memory) in kinds {
            // The kernel replays every text: the limits from before layers were kept.
            assert_eq!(all(true, libraries, 0), (seconds, memory, 2 * memory * mb));
            // Lean imports modules of 67 MB and a byte. The proof has the same time, and the modules have room.
            assert_eq!(all(true, libraries, 67 * mb + 1), (seconds, memory + 68, 2 * (memory + 68) * mb));
        }
        assert_eq!(all(true, 0, 0), (120, 4096, 8 << 30));
        assert_eq!(all(true, 1, 0), (150, 8192, 16 << 30));
        // Nothing is kept of the other models, and a check on them has what it had.
        assert_eq!(all(false, 0, 0), (35, 3072, 6 << 30));
    }

    #[test]
    fn a_layer_is_kept_under_the_cid_of_its_own_chain() {
        let model = identity::large_cid(b"model\n").unwrap();
        let on = |base: &str, text: &[u8]| {
            let library = Arc::new(Library::new(base, models::cut(text).unwrap()).unwrap());
            Layer { cid: identity::library_cid(&library), library }
        };
        let low = on(&model, b"low\n");
        let top = on(&low.cid, b"top\n");
        let cids = |model: Option<&String>, libraries: &[&Layer]| {
            chain(model.cloned(), &libraries.iter().map(|&layer| layer.clone()).collect::<Vec<_>>())
        };
        let only = std::slice::from_ref::<String>;
        assert_eq!(cids(Some(&model), &[&low, &top]), [model.clone(), low.cid.clone(), top.cid.clone()]);
        assert_eq!(cids(Some(&model), &[]), only(&model));
        // The same texts on something else are other layers, with other CIDs.
        let other = identity::large_cid(b"other\n").unwrap();
        assert!(on(&other, b"low\n").cid != low.cid && on(&on(&other, b"low\n").cid, b"top\n").cid != top.cid);
        // No module stands for a library that does not rest on the layer before it, or for one above it. The
        // kernel replays those, and Lean has their CIDs as the program found them.
        assert_eq!(cids(Some(&other), &[&low, &top]), only(&other));
        assert_eq!(cids(Some(&model), &[&top, &low]), only(&model));
        assert_eq!(cids(Some(&model), &[&low, &low, &top]), [model.clone(), low.cid.clone()]);
        // Nor for a library under another CID than its own, or on a model without one.
        let named = Layer { cid: top.cid.clone(), library: low.library.clone() };
        assert_eq!(cids(Some(&model), &[&named]), only(&model));
        assert!(cids(None, &[&low, &top]).is_empty());
    }

    #[test]
    fn only_exact_answers_count() {
        for (action, good) in [
            ("inspect", "fun code => True\nmore"),
            ("prepare", "PROGRAM 01="),
            ("verify", "PASS"),
            ("verify", "FAIL"),
            ("validate", "PASS"),
            ("validate", "FAIL"),
            ("validate", "CHECKED"),
            ("link-validate", "CHECKED"),
            ("link-check", "PASS\nFAIL"),
        ] {
            assert_eq!(answer(action, format!("{good}\n").as_bytes()).as_deref(), Some(good));
            assert_eq!(answer(action, good.as_bytes()), None, "cut off {action}");
        }
        for (action, bad) in [
            ("inspect", " "),
            ("prepare", "PROGRAM "),
            ("prepare", "PASS"),
            ("verify", ""),
            ("verify", "CHECKED"),
            ("verify", "PASS\n"),
            ("verify", "PASS\nFAIL"),
            ("verify", "pass"),
            ("verify", " PASS"),
            ("verify", "PASS\r"),
            ("verify", "warning\nPASS"),
            ("validate", "PROGRAM 0"),
            ("link-validate", "PASS"),
            ("link-check", ""),
            ("link-check", "PASS\nUNKNOWN"),
            ("link-check", "PASS\n\nFAIL"),
            ("anything", "PASS"),
        ] {
            assert_eq!(answer(action, format!("{bad}\n").as_bytes()), None, "{action} {bad:?}");
        }
        assert_eq!(answer("verify", b"PASS\xff\n"), None);
    }
}
