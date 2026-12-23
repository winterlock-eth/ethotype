//! Find the pinned Lean. The first command that needs it installs it.
//!
//! A complete toolchain from Elan is used where it exists. Otherwise Ethotype unpacks the part of the
//! official release that Ethotype needs into its own folder. Elan's folder is shared with other Lean
//! projects, which would miss the rest.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::error::Result;

/// Make sure that Lean is there. Installs it if needed.
pub fn require() -> Result {
    todo!()
}

/// ethotype setup
pub fn setup() -> Result {
    todo!()
}
