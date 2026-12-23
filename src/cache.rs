//! Private files under the user's cache directory. Losing them only costs time.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::error::Result;
use std::path::{Path, PathBuf};

/// None if caching is off or someone else could change the folder.
pub fn directory(name: &str) -> Option<PathBuf> {
    todo!()
}

/// One atomic file per item. Concurrent commands never see a partial one.
pub fn write(root: &Path, filename: &str, data: &[u8]) -> Result {
    todo!()
}

/// Unverified bytes. The caller must check them against the CID.
pub fn load_block(key: &str, limit: usize) -> Option<Vec<u8>> {
    todo!()
}

pub fn save_block(key: &str, data: &[u8]) {
    todo!()
}
