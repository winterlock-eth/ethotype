//! Read verified blocks via HTTPS. Use a Kubo node only when the user has configured one.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{content::Codec, error::Result};

pub const MAX_BLOCK: usize = 1 << 20;

/// Fail before compiling a proof or creating a key.
pub fn require_publisher() -> Result {
    todo!()
}

/// Pin one block. Returns its CID.
pub fn put(data: &[u8], codec: Codec) -> Result<String> {
    todo!()
}

/// Read one raw or DAG-CBOR block and check it against its CID.
pub fn get(key: &str, limit: usize) -> Result<Vec<u8>> {
    todo!()
}

pub fn is_index(value: &str) -> bool {
    todo!()
}

/// Create a new secondary IPNS name. Never publish under the node identity.
pub fn init_index() -> Result<String> {
    todo!()
}

/// Pin an immutable index. Updating a separate publisher name is opt-in.
pub fn announce(property_cid: &str, runtime_sha256: &str, proof_cid: &str) -> Result<String> {
    todo!()
}

/// Proof CIDs from the indexes, one after the other, until visit returns false. Only the verifier accepts a proof.
/// named: indexes of the catalog in use. known: those of other known catalogs.
pub fn discover(
    property_cid: &str,
    runtime_sha256: &str,
    named: &[String],
    known: &[String],
    visit: &mut dyn FnMut(String) -> Result<bool>,
) -> Result {
    todo!()
}
