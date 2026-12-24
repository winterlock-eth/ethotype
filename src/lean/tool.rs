//! The two programs that version 0.1 kept beside the Lean files, for tests and wallets that call them directly.
use super::{
    Limit, Log,
    check::{self, Question},
    export::{self, Own},
    runtime::read_runtime,
};
use crate::{
    composition, display,
    error::Result,
    invalid,
    models::{self, Rule},
    need, sys,
};
use std::path::{Path, PathBuf};

/// Run lean-check or lean-export and return the exit status. None for any other command.
pub fn tool(args: &[String]) -> Option<i32> {
    let (name, args) = args.split_first()?;
    let (status, text) = match name.as_str() {
        "lean-check" => (check(args), ""),
        "lean-export" => (export(args), "Export failed: "),
        _ => return None,
    };
    Some(status.unwrap_or_else(|err| {
        // Without a text, Lean has already printed the reason.
        if !err.text.is_empty() {
            sys::progress(&format!("{text}{err}"));
        }
        2
    }))
}

const CHECK: &str = "Usage: ethotype lean-check inspect predicate.expr [NAME] OR ethotype lean-check verify \
                     predicate.expr runtime.hex evidence.pcc [values...]";
const EXPORT: &str = "Usage: ethotype lean-export predicate.expr runtime.hex Proof.lean output.pcc";

fn read(path: &str, limit: usize) -> Result<Vec<u8>> {
    let path = Path::new(path);
    sys::read_limited(path, limit)?
        .ok_or_else(|| invalid!("{} too large", path.file_name().unwrap_or_default().to_string_lossy()))
}

fn rule(path: &str) -> Result<Rule> {
    Ok(Rule::plain(read(path, models::MAX_EXPR)?))
}

/// Take --model and its values from the front. The verifier runs in another folder, so the paths become absolute.
fn model<const N: usize>(args: &[String]) -> Result<(Option<[PathBuf; N]>, &[String])> {
    match args {
        [flag, rest @ ..] if flag == "--model" && rest.len() > N => {
            let (paths, rest) = rest.split_at(N);
            let paths = paths.iter().map(std::path::absolute).collect::<std::io::Result<Vec<_>>>()?;
            Ok((paths.try_into().ok(), rest))
        }
        _ => Ok((None, args)),
    }
}

fn check(args: &[String]) -> Result<i32> {
    let (definitions, args) = model::<1>(args)?;
    let definitions = definitions.as_ref().map(|[path]| path.as_path());
    need!(definitions.is_none_or(Path::is_file), "Expected a file with Lean definitions");
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let ask = |question| check::ask(question, definitions, &mut Log::Live, Limit::none());
    let mut answer = match words[..] {
        [action @ ("link-check" | "link-validate"), folder] => {
            need!(definitions.is_none(), "Linked proofs use the installed definitions");
            ask(Question::Link { action, folder: &std::path::absolute(folder)? })?
        }
        ["inspect", path] => ask(Question::Inspect { rule: &rule(path)?, name: None })?,
        ["inspect", path, name] => ask(Question::Inspect { rule: &rule(path)?, name: Some(name) })?,
        [action @ ("verify" | "validate" | "prepare"), path, code, proof, ..]
            if args.len() == 4 || action == "verify" && args.len() <= 12 =>
        {
            let (rule, code) = (rule(path)?, read_runtime(Path::new(code))?);
            let proof = read(proof, composition::MAX_PROOF)?;
            ask(Question::Proof { action, rule: &rule, code: &code, proof: &proof, values: &args[4..] })?
        }
        _ => return Err(invalid!("{CHECK}")),
    };
    if words[0] == "inspect" {
        answer = display::quoted(&answer);
    }
    sys::out(&format!("{answer}\n"))?;
    Ok(i32::from(answer == "FAIL" && matches!(words[0], "verify" | "validate")))
}

fn export(args: &[String]) -> Result<i32> {
    let (own, args) = model::<2>(args)?;
    let own = own.as_ref().map(|[source, definitions]| Own { source, definitions });
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let (log, limit) = (&mut Log::Live, Limit::none());
    let (output, data, answer, marker) = match words[..] {
        ["--define", source, output] if own.is_none() => {
            fresh(output)?;
            (output, export::define(Path::new(source), log, limit)?, None, false)
        }
        ["--author", source, output, ..] => {
            fresh(output)?;
            let found = export::author(Path::new(source), &args[3..], own, log, limit)?;
            (output, found.table, Some(found.text), found.own)
        }
        ["--link", path, code, source, output, ref rest @ ..]
            if own.is_none() && !rest.is_empty() && rest.len().is_multiple_of(2) =>
        {
            fresh(output)?;
            let components = rest
                .chunks(2)
                .map(|pair| {
                    let index = pair[0].parse().map_err(|_| invalid!("Invalid evaluator index {}", pair[0]))?;
                    Ok((index, rule(pair[1])?))
                })
                .collect::<Result<Vec<_>>>()?;
            let code = read_runtime(Path::new(code))?;
            let (table, answer) = export::proof(&rule(path)?, &code, Path::new(source), &components, None, log, limit)?;
            (output, table, Some(answer), false)
        }
        [path, code, source, output] if !path.starts_with("--") => {
            fresh(output)?;
            let code = read_runtime(Path::new(code))?;
            let (table, answer) = export::proof(&rule(path)?, &code, Path::new(source), &[], own, log, limit)?;
            (output, table, Some(answer), false)
        }
        _ => return Err(invalid!("{EXPORT}")),
    };
    sys::create_new(Path::new(output), &data)?;
    if marker {
        // The rule uses the author's model.
        sys::create_new(Path::new(&format!("{output}.model")), b"")?;
    }
    if let Some(answer) = answer {
        sys::out(&format!("{answer}\n"))?;
    }
    Ok(0)
}

/// Fail before the work of a minute. create_new() decides in the end.
fn fresh(output: &str) -> Result {
    need!(!sys::present(Path::new(output)), "Refusing to overwrite {output}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(line: &str) -> Option<i32> {
        tool(&line.split(' ').map(String::from).collect::<Vec<_>>())
    }

    #[test]
    fn other_commands_are_not_ours() {
        assert_eq!(
            (tool(&[]), run("check a b"), run("lean check"), run("--model a lean-check")),
            (None, None, None, None)
        );
    }

    #[test]
    fn wrong_arguments_end_with_two() {
        for line in [
            "lean-check",
            "lean-check inspect",
            "lean-check inspect a b c",
            "lean-check verify a b",
            "lean-check verify a b c 1 2 3 4 5 6 7 8 9",
            "lean-check validate a b c 1",
            "lean-check prepare a b",
            "lean-check link-check",
            "lean-check --model absent inspect a",
            "lean-check --model a",
            "lean-check inspect /absent",
            "lean-check verify /absent /absent /absent",
            "lean-export",
            "lean-export a b c",
            "lean-export --define a",
            "lean-export --author a",
            "lean-export --link a b c d",
            "lean-export --link a b c d 0",
            "lean-export --define /absent /dev/null",
            "lean-export --surprise b c d",
        ] {
            assert_eq!(run(line), Some(2), "{line}");
        }
    }
}
