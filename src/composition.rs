//! Proof encoding and subject binding shared by publishers, discovery and offline replay.
use crate::{
    content::{Codec, hex, sha256, valid},
    error::Result,
    inputs, invalid,
    models::{self, Rule},
    need,
};

pub const MAX_NODES: usize = 32;
pub const MAX_PREMISES: usize = 8;
/// Same limit as the Lean verifier.
pub const MAX_PROOF: usize = 1 << 20;

/// Exactly one complete zlib stream.
pub fn unpack(data: &[u8]) -> Result<Vec<u8>> {
    models::inflate(data, MAX_PROOF).ok_or_else(|| invalid!("Invalid or oversized proof stream"))
}

/// The start of a proof's first line. kind is PASS, FAIL or LINK.
pub fn header(code: &[u8], kind: &str) -> String {
    format!("proof-v2 {kind} {} {}", code.len(), hex(&sha256(code)))
}

/// The library that a proof names. A proof-v3 has its CID after the contract in the first line: `proof-v3 SIGN
/// size sha256 LIBRARY`. A proof-v2 names none and cannot use what a library declares.
pub fn library(raw: &[u8]) -> Result<Option<String>> {
    if !raw.starts_with(b"proof-v3 ") {
        return Ok(None);
    }
    let end = raw.iter().take(151).position(|&c| c == b'\n').unwrap_or(raw.len().min(151));
    let named = raw[..end].split(|&c| c == b' ').nth(4).and_then(|key| std::str::from_utf8(key).ok());
    let named = named.filter(|key| valid(key, Codec::Dag));
    Ok(Some(named.ok_or_else(|| invalid!("A proof-v3 names a library by its CID after the contract"))?.to_string()))
}

/// Resolve the premise's relative paths within the parent's declared subjects.
pub fn bind(paths: &[String], index: usize, term: &Rule) -> Result<Vec<usize>> {
    let (child, scalars) = inputs::split(&inputs::names(term)?);
    need!(!inputs::plain_bytes(term), "A rule about plain bytes cannot be a premise yet");
    need!(
        scalars.is_empty() && models::select(term)? == models::bytecode(),
        "Premises must be Bytecode properties without scalar inputs"
    );
    need!(index <= paths.len(), "Unknown premise subject");
    let prefix = if index == 0 { String::new() } else { format!("{}/", paths[index - 1]) };
    let mut binding = vec![index];
    for path in child {
        let full = format!("{prefix}{path}");
        binding.push(
            paths
                .iter()
                .position(|known| *known == full)
                .ok_or_else(|| invalid!("Premise requires an undeclared code path"))?
                + 1,
        );
    }
    Ok(binding)
}

pub fn csv(items: &[usize]) -> String {
    items.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
}

pub fn reference(binding: &[usize], key: &str) -> String {
    format!("{}:{key}", csv(binding))
}

/// Parse hints only. The offline verifier rechecks the bindings before Lean replay.
pub fn premises(raw: &[u8], code: &[u8]) -> Result<Vec<(Vec<usize>, String)>> {
    let wrong = || invalid!("Wrong link target");
    let end = raw.iter().take(715).position(|&c| c == b'\n').ok_or_else(wrong)?;
    let line = std::str::from_utf8(&raw[..end]).map_err(|_| wrong())?;
    let rest = line.strip_prefix(&format!("{} ", header(code, "LINK"))).ok_or_else(wrong)?;
    let mut refs = rest.split(' ');
    let index = refs.next().unwrap_or("");
    need!(
        index == "-" || (1..=5).contains(&index.len()) && index.bytes().all(|c| c.is_ascii_digit()),
        "Invalid evaluator index"
    );
    let refs: Vec<&str> = refs.collect();
    need!((1..=MAX_PREMISES).contains(&refs.len()), "Expected 1–8 premise references");
    refs.into_iter()
        .map(|reference| {
            let (field, key) = reference.split_once(':').unwrap_or((reference, ""));
            let mut binding = Vec::new();
            for item in field.split(',') {
                let value = match item.as_bytes() {
                    [c @ b'0'..=b'8'] => usize::from(c - b'0'),
                    _ => usize::MAX,
                };
                need!(
                    value != usize::MAX && !binding.contains(&value) && valid(key, Codec::Dag),
                    "Invalid premise reference"
                );
                binding.push(value);
            }
            Ok((binding, key.to_string()))
        })
        .collect()
}

/// Map one premise into the original wallet observations.
pub fn subjects(paths: &[String], positions: &[usize], local: &[usize], term: &Rule) -> Result<Vec<usize>> {
    need!(bind(paths, local[0], term)? == local, "Premise subject mismatch");
    local.iter().map(|&i| positions.get(i).copied().ok_or_else(|| invalid!("Premise subject mismatch"))).collect()
}
