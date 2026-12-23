//! Offline Lean replay. The caller chooses the property and supplies trusted observations.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{error::Result, models::Rule, uint::U256};

pub const MAX_BATCH: usize = 100;

/// One predicate table and compressed proof block, applied to ordered code positions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    pub positions: Vec<usize>,
    pub rule: Rule,
    pub proof: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Pass,
    Fail,
    Unknown,
}

/// One verdict per observation row. The expected property CID is independent of the untrusted claims,
/// in dependency order with the root last. Codes and rows follow the property's input order.
pub fn verify(prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], claims: &[Claim]) -> Result<Vec<Verdict>> {
    todo!()
}

/// Check a standalone scalar theorem and its extracted program once. Returns the packet for ethotype evaluate.
pub fn prepare(prop: &str, code: &[u8], claim: &Claim) -> Result<Vec<u8>> {
    todo!()
}
