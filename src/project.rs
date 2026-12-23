//! Offline compilation of trusted author projects. Publishing never compiles a project.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{catalog::Catalog, error::Result, models::Rule};
use std::{collections::BTreeMap, path::PathBuf};

pub type Terms = BTreeMap<String, Rule>;

/// ethotype init
pub fn init() -> Result {
    todo!()
}

/// The Lean file with the author's own definitions, if ethotype.toml names one.
pub fn model() -> Result<Option<PathBuf>> {
    todo!()
}

/// Name to property CID.
pub fn entries(terms: &Terms) -> Result<BTreeMap<String, String>> {
    todo!()
}

/// The catalog to publish, with the descriptions and proof indexes from ethotype.toml.
pub fn described(terms: &Terms) -> Result<Catalog> {
    todo!()
}

/// Compile all rules. Returns the catalog CID. quiet shows the output of Lean only if it fails.
pub fn build(quiet: bool) -> Result<String> {
    todo!()
}

/// The rules of the last build, if it matches the sources.
pub fn read() -> Result<Terms> {
    todo!()
}

/// The rules as they are now. Compiles them if they changed, like any build tool does.
pub fn current() -> Result<Terms> {
    todo!()
}

/// Whether ethotype.toml in this directory names Lean files.
pub fn authored() -> Result<bool> {
    todo!()
}
