//! The few HTTP requests that Ethotype makes. Bounded, with checked certificates.
#![allow(unused_variables)] // Remove with the last todo!().

/// Write the body to sink. progress receives the bytes so far and the total if the server says it.
pub fn download(
    url: &str,
    sink: &mut dyn std::io::Write,
    progress: &mut dyn FnMut(u64, Option<u64>),
) -> crate::error::Result {
    todo!()
}
