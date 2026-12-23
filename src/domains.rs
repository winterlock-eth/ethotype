//! Look up a single catalog under pcc.<domain>. Never follow offchain redirects.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::error::Result;

/// Check and normalize a domain.
pub fn name(domain: &str) -> Result<String> {
    todo!()
}

/// Instructions for pointing a domain at a catalog.
pub fn record(domain: &str, key: &str) -> Result<String> {
    todo!()
}

/// The CID of the domain's catalog. browse accepts unsigned DNS after a warning.
pub fn resolve(domain: &str, browse: bool) -> Result<String> {
    todo!()
}
