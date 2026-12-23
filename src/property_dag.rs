//! Transfer a property and its model as bounded, explicit IPFS links.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{
    error::Result,
    models::{Model, Rule},
};

/// Fetch a rule and, if it brings one, its model. The CID covers both.
pub fn fetch(key: &str) -> Result<Rule> {
    todo!()
}

/// The decompressed export of the rule's model.
pub fn definitions(key: &str) -> Result<Vec<u8>> {
    todo!()
}

pub fn publish_definitions(required: &[Model]) -> Result {
    todo!()
}
