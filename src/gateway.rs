//! Read bounded IPFS blocks over HTTPS. Only immutable blocks are cached, and every read checks the CID.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{content::Codec, error::Result};

/// Read one verified block. Without a codec, key is an IPNS name of an index.
pub fn read(key: &str, codec: Option<Codec>, limit: usize) -> Result<(Vec<u8>, Codec)> {
    todo!()
}

/// Find the proof for key in a proof index.
pub fn lookup(source: &str, codec: Option<Codec>, key: &str, limit: usize) -> Result<Option<String>> {
    todo!()
}
