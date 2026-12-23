//! Read an ENS contenthash through the Universal Resolver. Never follow offchain redirects.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::error::Result;

pub fn keccak256(data: &[u8]) -> [u8; 32] {
    todo!()
}

/// Ask through call(params), an eth_call. Empty bytes mean that no record is set.
pub fn contenthash(name: &str, call: &dyn Fn(serde_json::Value) -> Result<String>) -> Result<Vec<u8>> {
    todo!()
}
