//! Everything that runs Lean, and the Lean sources that are part of this program.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{error::Result, models::Rule};
use std::path::Path;

pub mod runtime;

/// A file of the Lean sources. They are part of the program, so nobody can change them on disk.
#[macro_export]
macro_rules! lean_source {
    ($name:literal) => {
        include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/ethotype/lean/", $name))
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

/// Undocumented commands that other programs of ours start. None for every ordinary command line.
pub fn tool(args: &[String]) -> Option<i32> {
    None // The Lean part replaces this.
}

/// The rule as Lean prints it, or the definition of a name in its model.
pub fn inspect(rule: &Rule, name: Option<&str>) -> Result<String> {
    todo!()
}

/// Compile a trusted proof and return the checked, uncompressed table. components are evaluator index and rule.
pub fn prove(rule: &Rule, code: &[u8], source: &Path, components: &[(usize, Rule)]) -> Result<Vec<u8>> {
    todo!()
}

/// ethotype env lean FILE. Type-check one trusted local source. Returns the exit status.
pub fn env(source: &Path) -> Result<i32> {
    todo!()
}

#[cfg(test)]
mod tests {
    #[test]
    fn pinned_files_are_unchanged() {
        for (name, data, digest) in super::PINNED {
            assert_eq!(crate::content::hex(&crate::content::sha256(data)), digest, "{name}");
        }
    }
}
