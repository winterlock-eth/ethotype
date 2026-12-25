//! Everything that runs Lean, and the Lean sources that are part of this program.
use crate::{
    error::{Error, Kind, Result},
    invalid,
    models::{self, Rule},
    need, project,
    sys::{self, Limits, TempDir},
    toolchain,
};
use std::{
    ffi::OsStr,
    io,
    path::Path,
    process::{Command, ExitStatus, Stdio},
    time::{Duration, Instant},
};

pub mod check;
pub mod export;
mod layers;
pub mod modules;
pub mod runtime;
mod tool;

pub use tool::tool;

/// A file of the Lean sources. They are part of the program, so nobody can change them on disk.
#[macro_export]
macro_rules! lean_source {
    ($name:literal) => {
        include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/lean/", $name))
    };
}

/// Files pinned by the property CIDs, with their SHA-256. Regenerate with tools/exit-model/check before changing these.
pub const PINNED: [(&str, &[u8], &str); 3] = [
    (
        "lean-toolchain",
        lean_source!("lean-toolchain"),
        "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    ),
    (
        "Bytecode.lean",
        lean_source!("Bytecode.lean"),
        "b29fdcf3266c84120e404e5dfdad04253d7432feae1c4e5442d03dcfe87c4b3c",
    ),
    (
        "ExitModel.lean",
        lean_source!("ExitModel.lean"),
        "9f9385a01524f6958cf432c2791b983110bcc99872680473815f5e4ca58894da",
    ),
];

/// One time limit for all processes of a task.
#[derive(Debug, Clone, Copy)]
pub struct Limit {
    seconds: u64,
    end: Instant,
}

impl Limit {
    pub fn seconds(seconds: u64) -> Self {
        Self { seconds, end: Instant::now() + Duration::from_secs(seconds) }
    }

    /// For work that the user watches and can cancel.
    pub fn none() -> Self {
        Self::seconds(u32::MAX.into())
    }

    fn left(self) -> Duration {
        self.end.saturating_duration_since(Instant::now())
    }

    fn passed(self) -> Error {
        let text = format!("Local processing timed out after {}s. Retry with fewer simultaneous jobs.", self.seconds);
        Error::new(Kind::Timeout, text)
    }
}

/// Where the messages of a compilation go.
#[derive(Debug)]
pub enum Log {
    /// To stderr, as they come.
    Live,
    /// Kept for an error text.
    Kept(Vec<u8>),
}

impl Log {
    pub fn quiet() -> Self {
        Self::Kept(vec![])
    }

    fn say(&mut self, text: &str) {
        match self {
            Self::Live => sys::progress(text),
            Self::Kept(kept) => kept.extend(format!("{text}\n").bytes()),
        }
    }

    /// What was kept, without the end of the last line.
    pub fn text(&self) -> String {
        match self {
            Self::Live => String::new(),
            Self::Kept(kept) => String::from_utf8_lossy(kept).trim().to_string(),
        }
    }

    /// Run a child and log its messages. With answer, stdout is returned and only stderr is a message.
    fn run(
        &mut self,
        command: &mut Command,
        limit: Limit,
        limits: Limits,
        answer: bool,
    ) -> Result<(ExitStatus, Vec<u8>)> {
        let live = matches!(self, Self::Live);
        let stdout = if live && !answer { Stdio::from(io::stderr()) } else { Stdio::piped() };
        let stderr = if live { Stdio::inherit() } else { Stdio::piped() };
        let done = sys::run_with(command, b"", limit.left(), limits, stdout, stderr)
            .map_err(|err| if err.kind == Kind::Timeout { limit.passed() } else { err })?;
        if let Self::Kept(kept) = self {
            if !answer {
                kept.extend(&done.stdout);
            }
            kept.extend(&done.stderr);
        }
        Ok((done.status, done.stdout))
    }
}

/// Let Lean import the modules in this folder. LEAN_PATH is a list, so a colon would add a folder of somebody else.
fn imports(command: &mut Command, modules: &Path) -> Result {
    let colon = modules.as_os_str().as_encoded_bytes().contains(&b':');
    need!(!colon, "Lean cannot use {}, because the path has a colon", modules.display());
    command.env("LEAN_PATH", modules);
    Ok(())
}

/// Lean as authors run it. modules is the folder with the compiled modules that a file can import.
fn compiler(modules: &Path) -> Result<Command> {
    let mut command = toolchain::command("lean")?;
    imports(&mut command, modules)?;
    command.args(["-j1", "-s", "65536"]);
    Ok(command)
}

/// The rule as Lean prints it, or the definition of a name in its model.
pub fn inspect(rule: &Rule, name: Option<&str>) -> Result<String> {
    if name.is_none() {
        toolchain::require()?;
    } else {
        need!(name.is_some_and(definition), "Expected a model definition such as Exit.ExitWithin or Demo.Code.read");
    }
    let (mut log, limit) = (Log::quiet(), Limit::seconds(240));
    let result = check::ask(check::Question::Inspect { rule, name }, None, &mut log, limit);
    match (result, name) {
        (Ok(text), _) => Ok(text.trim().to_string()),
        (Err(err), Some(name)) if err.kind == Kind::Timeout => {
            Err(invalid!("Lean timed out after {}s while inspecting {name}", limit.seconds))
        }
        (Err(err), _) if err.kind != Kind::Invalid => Err(err),
        (Err(_), None) => Err(invalid!("Lean rejected this predicate")),
        (Err(_), Some(name)) if log.text().contains("expected an installed model definition") => {
            Err(invalid!("{name} is not a definition in this property's model"))
        }
        (Err(_), Some(_)) => Err(invalid!("Lean could not check the predicate and print the model definition")),
    }
}

/// The name of a declaration, never other Lean code.
fn definition(name: &str) -> bool {
    name.len() <= 256
        && name.split('.').all(|part| {
            part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        })
}

/// Compile a trusted proof and return the checked, uncompressed table. components are evaluator index and rule.
pub fn prove(rule: &Rule, code: &[u8], source: &Path, components: &[(usize, Rule)]) -> Result<Vec<u8>> {
    toolchain::require()?;
    let work = TempDir::new()?;
    let definitions = models::stage(rule, work.path())?;
    let model = match &definitions {
        Some(_) => project::model()?,
        None => None,
    };
    let own = match (&model, &definitions) {
        (Some(source), Some((path, encoding))) => {
            Some(export::Own { source, definitions: models::Export { path, encoding: *encoding }, libraries: &[] })
        }
        (None, Some(_)) => {
            return Err(invalid!(
                "This rule brings its own Lean definitions. To write a proof, put their source file \
                 in this directory and add the line model = \"NAME.lean\" at the top of ethotype.toml"
            ));
        }
        _ => None,
    };
    let mut log = Log::quiet();
    match export::proof(rule, code, source, components, own, &mut log, Limit::seconds(360)) {
        Ok((table, _)) => Ok(table),
        Err(err) if err.kind == Kind::Timeout => Err(err),
        Err(err) => {
            export::explain(&err, &mut log);
            let text = shorten(&log.text());
            let start = text.char_indices().rev().nth(1499).map_or(0, |(start, _)| start);
            Err(invalid!("{}", format!("Lean did not accept this proof.\n{}", &text[start..]).trim_end()))
        }
    }
}

/// Lean prints the whole contract as one number.
fn shorten(text: &str) -> String {
    let mut out = String::new();
    for part in text.split_inclusive(|c: char| !c.is_ascii_digit()) {
        let digits = part.trim_end_matches(|c: char| !c.is_ascii_digit());
        out.push_str(if digits.len() < 50 { digits } else { "…" });
        out.push_str(&part[digits.len()..]);
    }
    out.trim().to_string()
}

/// ethotype env lean FILE. Type-check one trusted local source. Returns the exit status: 0, or 2 for
/// whatever Lean reports. Lean ends with 1 for an error, which stands for FAIL in Ethotype.
/// It can import Bytecode, ExitModel and the project's own model.
pub fn env(source: &Path) -> Result<i32> {
    need!(source.extension() == Some(OsStr::new("lean")) && source.is_file(), "Expected a trusted local .lean file");
    let source = source.canonicalize().map_err(|err| Error::file(source, err))?;
    let work = TempDir::new()?;
    modules::stage(work.path(), &mut Log::Live, Limit::none())?;
    let run = |command: &mut Command| {
        let limits = Limits::default();
        sys::run_with(command, b"", Limit::none().left(), limits, Stdio::inherit(), Stdio::inherit())
    };
    if let Some(own) = project::model()?.filter(|own| own.canonicalize().ok().as_ref() != Some(&source)) {
        let module = work.path().join(&own).with_extension("olean");
        let done = run(compiler(work.path())?.arg("-o").arg(module).arg(std::path::absolute(&own)?))?;
        need!(done.status.success(), "Lean did not accept {}", own.display());
    }
    Ok(if run(compiler(work.path())?.arg(source))?.status.success() { 0 } else { 2 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_files_are_unchanged() {
        for (name, data, digest) in PINNED {
            assert_eq!(crate::content::hex(&crate::content::sha256(data)), digest, "{name}");
        }
    }

    #[test]
    fn a_colon_adds_no_folder() {
        let mut command = Command::new("lean");
        assert!(imports(&mut command, Path::new("/tmp/a:b/c")).is_err());
        assert_eq!(command.get_envs().count(), 0);
        assert!(imports(&mut command, Path::new("/tmp/a b/c")).is_ok());
    }

    #[test]
    fn only_names_are_inspected() {
        for good in ["Exit.ExitWithin", "Demo.Code.read", "_a.b'"] {
            assert!(definition(good), "{good}");
        }
        for bad in ["", ".", "A.", "a..b", "1a", "a b", "Exit.Policy\n#eval IO.println 1", "é", &"a".repeat(257)] {
            assert!(!definition(bad), "{bad:?}");
        }
    }

    #[test]
    fn long_numbers_are_left_out() {
        let (short, long) = ("7".repeat(49), "7".repeat(50));
        assert_eq!(shorten(&format!(" a{long}b {short} é{long}\n")), format!("a…b {short} é…"));
        assert_eq!(shorten(&long), "…");
        assert_eq!(shorten(""), "");
    }

    #[test]
    fn messages() {
        let mut log = Log::quiet();
        let mut run = |script: &str, limit, answer| {
            log.run(Command::new("/bin/sh").args(["-c", script]), limit, Limits::default(), answer)
        };
        let (status, output) = run("echo PASS; echo why >&2; exit 3", Limit::none(), true).unwrap();
        assert_eq!((status.code(), &output[..]), (Some(3), &b"PASS\n"[..]));
        run("echo more", Limit::none(), false).unwrap();
        let err = run("sleep 9", Limit { seconds: 240, end: Instant::now() }, true).unwrap_err();
        assert_eq!(err.text, "Local processing timed out after 240s. Retry with fewer simultaneous jobs.");
        log.say("end");
        assert_eq!(log.text(), "why\nmore\nend");
    }
}
