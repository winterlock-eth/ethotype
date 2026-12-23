//! Small offline evaluator. Only a trusted preparation step can supply the pin.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{error::Result, uint::U256};
use std::collections::BTreeMap;

pub const MAX_BYTES: usize = 2048;

/// Called after the kernel accepts the exact program. No observed values.
pub fn package(prop: &str, code: &[u8], names: &[String], proof: &[u8], program: &str) -> Result<Vec<u8>> {
    todo!()
}

/// PASS (true) or FAIL and the property CID. Every error means UNKNOWN.
pub fn evaluate(
    packet: &[u8],
    pin: &str,
    code: &[u8],
    observations: &BTreeMap<String, U256>,
) -> Result<(bool, String)> {
    todo!()
}
