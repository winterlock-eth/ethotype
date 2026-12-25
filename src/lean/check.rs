//! Ask the unmodified verifier in a fresh private folder. A compiler error, crash or timeout must never be confused
//! with a checked negative result.
use super::{Limit, Log, modules};
use crate::{
    content::{hex, sha256},
    error::Result,
    invalid,
    models::{self, Encoding, Export, Rule},
    need,
    sys::{self, Limits, TempDir},
    toolchain,
};
use std::{ffi::OsString, path::Path};

/// macOS cannot limit address space. Lean's own -M limit applies everywhere.
const LIMITS: Limits = Limits { cpu_seconds: Some(35), memory: Some(6 << 30) };
const MEMORY_MB: u64 = 3072;
/// For a rule on a model in several parts. The address space is twice Lean's own limit, as above.
const LARGE: Limits =
    Limits { cpu_seconds: Some(models::LARGE_CPU_SECONDS), memory: Some(models::LARGE_MEMORY_MB << 21) };

#[derive(Debug, Clone, Copy)]
pub enum Question<'a> {
    /// Print the rule, or a definition of its model.
    Inspect { rule: &'a Rule, name: Option<&'a str> },
    /// verify, validate or prepare an uncompressed proof.
    Proof { action: &'a str, rule: &'a Rule, code: &'a [u8], proof: &'a [u8], values: &'a [String] },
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
    let mut own = definitions.map(|export| (export.path.to_path_buf(), export.encoding));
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
    let module = match question {
        Question::Inspect { rule, .. } | Question::Proof { rule, .. } => {
            args.insert(0, file("predicate.expr", rule)?);
            own = own.or(models::stage(rule, work.path())?);
            let model = models::select(rule)?;
            if own.is_some() { "Bytecode" } else { model.module }
        }
        Question::Link { .. } => "Bytecode",
    };
    // A model in several parts rests on Init and Std alone. Lean loads those for the kernel by itself.
    let large = matches!(own, Some((_, Encoding::V1)));
    modules::stage(work.path(), log, limit)?;
    // Importing takes longest, so Lean imports the model once, for the compiled verifier
    // and for the kernel. The model must come first. -t0 is the default of importModules.
    let program = file("Check.lean", format!("import {module}\nimport Verify\nexample := keepImports%\n").as_bytes())?;
    let mut command = toolchain::command("lean")?;
    super::imports(&mut command, work.path())?;
    command.current_dir(work.path());
    let (memory, limits) = if large { (models::LARGE_MEMORY_MB, LARGE) } else { (MEMORY_MB, LIMITS) };
    command.args(["-t0", "-M", &memory.to_string(), "-j1", "-s", "65536", "--run"]).arg(program);
    if let Some((path, encoding)) = &own {
        command.args(Export { path, encoding: *encoding }.args());
    }
    let (status, output) = log.run(command.arg(module).arg(action).args(args), limit, limits, true)?;
    need!(status.success(), "Lean did not accept this. It ended with {status}");
    answer(action, &output).ok_or_else(|| invalid!("Lean gave an unexpected answer"))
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
