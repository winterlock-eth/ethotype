//! Compile trusted developer sources into the same checked proof blocks used on IPFS.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{error::Result, models::Rule};
use std::path::{Path, PathBuf};

/// The exact runtime bytes and one compressed, checked proof. using lists evaluator index and property CID.
pub fn compile_proof(
    rule: &Rule,
    runtime: &Path,
    source: &Path,
    using: &[(usize, String)],
) -> Result<(Vec<u8>, Vec<u8>)> {
    todo!()
}

/// Proofs in this directory for exactly this runtime. The checker decides whether they are valid.
pub fn saved(reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
    todo!()
}

/// ethotype prove. Without a source, start with one that lets Lean compute the answer.
pub fn prove(
    prop: &str,
    rule: &Rule,
    runtime: &Path,
    source: Option<&Path>,
    out: Option<&Path>,
    reference: &str,
) -> Result {
    todo!()
}
