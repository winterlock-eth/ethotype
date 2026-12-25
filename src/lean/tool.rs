//! The two programs that version 0.1 kept beside the Lean files, for tests and wallets that call them directly.
use super::{
    Limit, Log,
    check::{self, Question},
    export::{self, Own},
    runtime::{read_bytes, read_runtime},
};
use crate::{
    composition,
    content::{Codec, valid},
    display,
    error::Result,
    identity, invalid,
    models::{self, Encoding, Export, Layer, Library, Rule},
    need, sys,
};
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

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

/// The contract that a rule is asked about. Only a rule about plain bytes can be asked about one without bytes.
fn runtime(rule: &Rule, path: &str) -> Result<Vec<u8>> {
    if crate::inputs::plain_bytes(rule) { read_bytes(Path::new(path)) } else { read_runtime(Path::new(path)) }
}

/// Take --model and its values from the front. The verifier runs in another folder, so the paths become absolute.
/// --large is the same for the definitions of a model in several parts, which leave out Init and Std.
fn model<const N: usize>(args: &[String]) -> Result<(Option<Paths<N>>, &[String])> {
    let encoding = match args.first().map(String::as_str) {
        Some("--model") => Encoding::V0,
        Some("--large") => Encoding::V1,
        _ => return Ok((None, args)),
    };
    if args.len() <= N + 1 {
        return Ok((None, args));
    }
    let (paths, rest) = args[1..].split_at(N);
    let paths = paths.iter().map(std::path::absolute).collect::<std::io::Result<Vec<_>>>()?;
    Ok((paths.try_into().ok().map(|paths| (paths, encoding)), rest))
}

/// The files of a model and how its definitions are written.
type Paths<const N: usize> = ([PathBuf; N], Encoding);

/// Take each --library and its values from the front, from the lowest library upwards. They follow --large.
fn shelves<const N: usize>(mut args: &[String]) -> Result<(Vec<[PathBuf; N]>, &[String])> {
    let mut found = vec![];
    while args.first().map(String::as_str) == Some("--library") && args.len() > N + 1 {
        let (paths, rest) = args[1..].split_at(N);
        let paths = paths.iter().map(std::path::absolute).collect::<std::io::Result<Vec<_>>>()?;
        found.extend(<[PathBuf; N]>::try_from(paths));
        args = rest;
    }
    Ok((found, args))
}

fn text(path: &Path) -> Result<Vec<u8>> {
    sys::read_limited(path, models::MAX_LARGE)?.ok_or_else(|| invalid!("{} exceeds 96 MiB", path.display()))
}

/// The CID of the model in several parts with this text.
fn model_cid(definitions: &Path) -> Result<String> {
    let rule = models::pin_large("predicate-v1\n", models::cut(&text(definitions)?)?)?;
    Ok(identity::model_cid(models::select(&rule)?))
}

/// The libraries in these texts, one on the other, on the model in several parts with that text. They are cut
/// and named as a wallet finds them in their blocks.
fn layers(definitions: Option<&Paths<1>>, texts: &[&Path]) -> Result<Vec<Layer>> {
    if texts.is_empty() {
        return Ok(vec![]);
    }
    let Some(([model], Encoding::V1)) = definitions else {
        return Err(invalid!("A library needs a model in several parts. Name it with --large before --library"));
    };
    need!(texts.len() <= models::MAX_LIBRARIES, "A proof names at most {} libraries", models::MAX_LIBRARIES);
    let (mut below, mut layers) = (model_cid(model)?, vec![]);
    for path in texts {
        let library = Arc::new(Library::new(&below, models::cut(&text(path)?)?)?);
        below = identity::library_cid(&library);
        layers.push(Layer { cid: below.clone(), library });
    }
    Ok(layers)
}

fn check(args: &[String]) -> Result<i32> {
    let (definitions, args) = model::<1>(args)?;
    let (libraries, args) = shelves::<1>(args)?;
    let libraries: Vec<&Path> = libraries.iter().map(|[path]| path.as_path()).collect();
    need!(libraries.iter().all(|path| path.is_file()), "Expected a file with the text of a library");
    let libraries = layers(definitions.as_ref(), &libraries)?;
    let definitions = definitions.as_ref().map(|([path], encoding)| Export { path, encoding: *encoding });
    need!(definitions.is_none_or(|export| export.path.is_file()), "Expected a file with Lean definitions");
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    need!(libraries.is_empty() || matches!(words[..], ["verify" | "validate" | "prepare", ..]), "{CHECK}");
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
            let rule = rule(path)?;
            let code = runtime(&rule, code)?;
            let proof = read(proof, composition::MAX_PROOF)?;
            let (rule, values, libraries) = (&rule, &args[4..], &libraries[..]);
            ask(Question::Proof { action, rule, code: &code, proof: &proof, values, libraries })?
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
    // The author's libraries, each as its source and its text.
    let (libraries, args) = shelves::<2>(args)?;
    let definitions = own.as_ref().map(|([_, definitions], encoding)| ([definitions.clone()], *encoding));
    let texts: Vec<&Path> = libraries.iter().map(|[_, text]| text.as_path()).collect();
    let libraries: Vec<(PathBuf, Layer)> =
        libraries.iter().map(|[source, _]| source.clone()).zip(layers(definitions.as_ref(), &texts)?).collect();
    let own = own.as_ref().map(|([source, definitions], encoding)| Own {
        source,
        definitions: Export { path: definitions, encoding: *encoding },
        libraries: &libraries,
    });
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let plain = libraries.is_empty();
    let (log, limit) = (&mut Log::Live, Limit::none());
    let (output, data, answer, marker) = match words[..] {
        ["--define", source, output] if own.is_none() => {
            fresh(output)?;
            (output, export::define(Path::new(source), log, limit)?, None, false)
        }
        ["--define-large", source, output] if own.is_none() => {
            fresh(output)?;
            (output, export::define_large(Path::new(source), log, limit)?, None, false)
        }
        ["--cut", definitions, folder] if own.is_none() => return cut(Path::new(definitions), Path::new(folder), None),
        ["--cut-library", library, base, folder] if own.is_none() => {
            return cut(Path::new(library), Path::new(folder), Some(base));
        }
        ["--define-library", source, output, ref roots @ ..] if !roots.is_empty() => {
            let Some(own) = own.filter(|own| own.definitions.encoding == Encoding::V1) else {
                return Err(invalid!("A library needs a model in several parts. Name it with --large before this"));
            };
            fresh(output)?;
            (output, export::define_library(own, Path::new(source), roots, log, limit)?, None, false)
        }
        ["--author", source, output, ..] if plain => {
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
            let rule = rule(path)?;
            let code = runtime(&rule, code)?;
            let (table, answer) = export::proof(&rule, &code, Path::new(source), &[], own, log, limit)?;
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

/// Cut definitions from --define-large into the blocks of a model in several parts. The new folder gets the
/// parts and the list of their links, under the names that a saved copy has for them. With base, the text is
/// that of a library from --define-library on the model or library with this CID, and the list is library.cbor.
fn cut(definitions: &Path, folder: &Path, base: Option<&str>) -> Result<i32> {
    let text = sys::read_limited(definitions, models::MAX_LARGE)?.ok_or_else(|| invalid!("Oversized definitions"))?;
    let blocks = models::cut(&text)?;
    let (parts, blocks, list, listed, key) = match base {
        Some(base) => {
            need!(valid(base, Codec::Dag), "Expected the CID of the model or library that this library rests on");
            let library = Library::new(base, blocks)?;
            let (listed, key) = (identity::library_manifest(&library), identity::library_cid(&library));
            (library.parts().to_vec(), library.blocks().to_vec(), LIBRARY, listed, key)
        }
        None => {
            let rule = models::pin_large("predicate-v1\n", blocks)?;
            let model = models::select(&rule)?;
            let (listed, key) = (identity::manifest(model), identity::model_cid(model));
            (model.parts.clone(), model.blocks.clone(), crate::bundle::MODEL, listed, key)
        }
    };
    std::fs::create_dir(folder).map_err(|err| crate::error::Error::file(folder, err))?;
    for (part, block) in parts.iter().zip(&blocks) {
        sys::create_new(&folder.join(format!("{}.zlib", part.name)), block)?;
    }
    sys::create_new(&folder.join(list), &listed)?;
    sys::out(&format!("{key}\n"))?;
    Ok(0)
}

/// The list of links of a library, beside its parts.
const LIBRARY: &str = "library.cbor";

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
            // A library is on a model in several parts, which --large names first.
            "lean-check --library /dev/null verify a b c",
            "lean-check --model /dev/null --library /dev/null verify a b c",
            "lean-check --large /dev/null --library /absent verify a b c",
            "lean-check --large /dev/null --library /dev/null inspect a",
            "lean-check --large /dev/null --library /dev/null link-check a",
            "lean-export --define-library a b",
            "lean-export --define-library a b Root",
            "lean-export --model a /dev/null --define-library a b Root",
            "lean-export --large a /dev/null --define-library a b",
            "lean-export --library a /dev/null a b c d",
            "lean-export --large a /dev/null --library a /dev/null --author a b",
            "lean-export --large a /dev/null --library a /dev/null --define-large a b",
            "lean-export --large a /dev/null --library a /dev/null --cut a b",
            "lean-export --cut-library a b",
            "lean-export --cut-library /absent bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu c",
            "lean-export --cut-library /dev/null bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu c",
        ] {
            assert_eq!(run(line), Some(2), "{line}");
        }
    }
}
