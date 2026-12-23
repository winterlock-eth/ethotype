//! An IPFS catalog is canonical JSON. It names rules, describes them and says where to look for proofs.
//!
//! The first format is a plain map from names to property CIDs. A catalog that also carries descriptions
//! or proof indexes uses the second one. Only local TOML remembers update sources.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::error::Result;
use std::{collections::BTreeMap, path::Path};

pub const LIMIT: usize = 32768;
pub const FILE: &str = "ethotype.toml";
/// What the publisher says about a rule, in characters. The summary is a question that PASS answers with yes.
/// FAIL proves the opposite of the rule, and "fail" says what that means. It must be true each time.
pub const TEXT: [(&str, usize); 3] = [("summary", 160), ("fail", 160), ("details", 1200)];

/// The publisher's texts about one rule. Nobody verifies them.
pub type Note = BTreeMap<String, String>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Catalog {
    /// Name to property CID.
    pub entries: BTreeMap<String, String>,
    pub notes: BTreeMap<String, Note>,
    /// Proof indexes. Hints as well, because Lean checks every proof.
    pub indexes: Vec<String>,
}

impl Catalog {
    /// Checks everything that a published catalog must meet.
    pub fn new(entries: BTreeMap<String, String>, notes: BTreeMap<String, Note>, indexes: Vec<String>) -> Result<Self> {
        todo!()
    }

    pub fn raw(&self) -> Vec<u8> {
        todo!()
    }
}

pub fn decode(raw: &[u8]) -> Result<Catalog> {
    todo!()
}

/// Read a catalog from a domain, a CID or, without a source, from ethotype.toml. library remembers its texts.
pub fn load(source: Option<&str>, browse: bool) -> Result<Catalog> {
    todo!()
}

/// The property CID behind a CID, a local name or DOMAIN/NAME.
pub fn lookup(reference: &str, browse: bool) -> Result<String> {
    todo!()
}

/// Read a local TOML file with its size limit.
pub fn read_text(path: &Path) -> Result<String> {
    todo!()
}

/// The [properties] table of a local file.
pub fn table(text: &str) -> Result<toml::Table> {
    todo!()
}

/// The whole local file, after checking its top level.
pub fn document(text: &str) -> Result<toml::Table> {
    todo!()
}

/// The descriptions and proof indexes in a local file, for any kind of entry.
pub fn extras(path: &Path) -> Result<(BTreeMap<String, Note>, Vec<String>)> {
    todo!()
}

/// Fixed CIDs and the domains they came from.
pub fn local(path: &Path) -> Result<(BTreeMap<String, String>, BTreeMap<String, String>)> {
    todo!()
}

/// A local file with fixed CIDs as a catalog.
pub fn described(path: &Path) -> Result<Catalog> {
    todo!()
}
