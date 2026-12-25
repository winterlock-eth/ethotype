//! Derive the property CID from a predicate and its model, entirely offline.
use crate::{
    content::{Codec, binary, cid},
    error::Result,
    models::{self, Encoding, Model, Rule},
};

/// DAG-CBOR tag 42, byte string of length 37, identity prefix and binary CID.
pub fn link(key: &str) -> Vec<u8> {
    [&b"\xd8\x2a\x58\x25\x00"[..], &binary(key).expect("a CID computed or validated here")].concat()
}

/// The manifest of a model. Canonical DAG-CBOR key order is tail (when present), model, encoding.
pub fn index(parts: &[(&str, &str)]) -> Vec<u8> {
    let mut out = vec![0xa1 + parts.len() as u8];
    for (name, key) in parts.iter().rev() {
        out.push(0x60 + name.len() as u8);
        out.extend(name.as_bytes());
        out.extend(link(key));
    }
    out.extend(b"\x68encoding\x72pcc-ndjson-zlib-v0");
    out
}

/// The manifest of a model in several parts, which leaves out what Init and Std of this Lean declare. Canonical
/// DAG-CBOR key order is lean, parts, encoding. The parts are a list, so their order is part of the CID.
pub fn large_index(lean: &str, parts: &[&str]) -> Vec<u8> {
    let mut out = vec![0xa3];
    out.extend(b"\x64lean");
    out.push(0x60 + lean.len() as u8);
    out.extend(lean.as_bytes());
    out.extend(b"\x65parts");
    out.push(0x80 + parts.len() as u8);
    out.extend(parts.iter().flat_map(|key| link(key)));
    out.extend(b"\x68encoding\x72pcc-ndjson-zlib-v1");
    out
}

pub fn manifest(model: &Model) -> Vec<u8> {
    match model.encoding {
        Encoding::V0 => index(&model.parts.iter().map(|part| (part.name, part.cid.as_str())).collect::<Vec<_>>()),
        Encoding::V1 => {
            large_index(models::LEAN, &model.parts.iter().map(|part| part.cid.as_str()).collect::<Vec<_>>())
        }
    }
}

pub fn model_cid(model: &Model) -> String {
    cid(&manifest(model), Codec::Dag)
}

/// The block behind a property CID links exactly two things.
pub fn root(model: &str, expression: &str) -> Vec<u8> {
    [&b"\xa2\x65model"[..], &link(model), b"\x69predicate", &link(expression)].concat()
}

pub fn predicate(rule: &Rule) -> Result<Vec<u8>> {
    Ok(root(&model_cid(models::select(rule)?), &cid(rule, Codec::Raw)))
}

pub fn property_id(rule: &Rule) -> Result<String> {
    Ok(cid(&predicate(rule)?, Codec::Dag))
}
