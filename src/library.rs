//! Offline hints from catalogs: names, descriptions and proof indexes. Never use them to resolve a property.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{
    catalog::{Catalog, Note},
    error::Result,
};
use std::path::Path;

/// Remember a catalog that this command has read.
pub fn saw(source: &str, catalog: &Catalog) {
    todo!()
}

/// Who describes this rule, and how. The words come from a catalog and nobody verifies them.
pub fn about(key: &str) -> Option<(String, Note)> {
    todo!()
}

/// Proof indexes from the catalogs read by this command, then the installed and remembered ones.
pub fn indexes() -> (Vec<String>, Vec<String>) {
    todo!()
}

pub fn remember_catalog(domain: &str, raw: &[u8]) -> Result {
    todo!()
}

pub fn remember_copy(path: &Path) -> Result {
    todo!()
}
