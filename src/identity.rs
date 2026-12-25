//! Derive the property CID from a predicate and its model, entirely offline.
use crate::{
    content::{Codec, binary, cid},
    error::Result,
    models::{self, Encoding, Layer, Library, Model, Rule},
    need,
};
use std::sync::Arc;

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

/// The manifest of a library. Canonical DAG-CBOR key order is base, parts, encoding. base links what the library
/// rests on: a model in several parts, or another library. The parts are a list, as those of such a model.
pub fn library_index(base: &str, parts: &[&str]) -> Vec<u8> {
    let mut out = b"\xa3\x64base".to_vec();
    out.extend(link(base));
    out.extend(b"\x65parts");
    out.push(0x80 + parts.len() as u8);
    out.extend(parts.iter().flat_map(|key| link(key)));
    out.extend(b"\x68encoding\x72pcc-ndjson-zlib-v1");
    out
}

pub fn library_manifest(library: &Library) -> Vec<u8> {
    library_index(library.base(), &library.parts().iter().map(|part| part.cid.as_str()).collect::<Vec<_>>())
}

pub fn library_cid(library: &Library) -> String {
    cid(&library_manifest(library), Codec::Dag)
}

/// The libraries of a proof with their CIDs, from the model upwards. They must be what the proof names and
/// nothing else: the lowest one rests on the model of the rule, which is a model in several parts, each further
/// one on the one before, and the proof names the last. All CIDs follow from the blocks.
pub fn chain(rule: &Rule, libraries: &[Arc<Library>], named: &str) -> Result<Vec<Layer>> {
    let model = models::select(rule)?;
    need!(
        model.encoding == Encoding::V1,
        "This proof names a library. Only a rule on a model in several parts can have such a proof"
    );
    let count = libraries.len();
    need!(count > 0, "This proof names the library {named}, which is missing");
    need!(count <= models::MAX_LIBRARIES, "This proof needs {count} libraries. {} is the most", models::MAX_LIBRARIES);
    let (mut below, mut layers) = (model_cid(model), vec![]);
    for library in libraries {
        let base = library.base();
        if layers.is_empty() {
            need!(base == below, "The lowest library of this proof rests on {base}. The model of this rule is {below}");
        }
        need!(base == below, "A library of this proof rests on {base}. The library below it is {below}");
        below = library_cid(library);
        layers.push(Layer { cid: below.clone(), library: library.clone() });
    }
    need!(below == named, "This proof names the library {named}, and the library {below} came with it");
    Ok(layers)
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

/// The CID of the model in several parts with this text, which says where its parts end.
pub fn large_cid(text: &[u8]) -> Result<String> {
    let rule = models::pin_large("predicate-v1\n", models::cut(text)?)?;
    Ok(model_cid(models::select(&rule)?))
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
