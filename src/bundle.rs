//! A movable, single-property copy. Only the installed checker interprets predicates.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{error::Result, models::Rule};
use std::{collections::BTreeMap, path::Path};

/// Whether this folder holds a copy from ethotype fetch.
pub fn saved(path: &Path) -> Result<bool> {
    todo!()
}

/// The rule by its name, or None for an ordinary catalog.
pub fn read(path: &Path) -> Result<Option<BTreeMap<String, Rule>>> {
    todo!()
}

/// Read an offline export from a saved copy or the installation.
pub fn definitions(rule: &Rule) -> Result<Vec<u8>> {
    todo!()
}

/// Write a new directory only after checking all data.
pub fn save(path: &Path, name: &str, key: &str, rule: &Rule, statement: &str, definitions: Option<Vec<u8>>) -> Result {
    todo!()
}
