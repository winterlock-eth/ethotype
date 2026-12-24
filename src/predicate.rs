//! Small offline evaluator. Only a trusted preparation step can supply the pin.
use crate::{
    content::{Codec, cid, hex, sha256, valid},
    error::Result,
    inputs, json,
    lean::runtime::MAX_RUNTIME,
    need,
    uint::U256,
};
use serde_json::{Value, json};
use std::collections::BTreeMap;

pub const MAX_BYTES: usize = 2048;
const FORMAT: &str = "pcc-guard-v1";

#[derive(Clone, Copy)]
enum Word {
    Number(U256),
    Truth(bool),
}

/// Mirrors readProgram in lean/PccCodec.lean.
fn run(program: &str, words: &[U256]) -> Result<bool> {
    use Word::{Number, Truth};
    need!((1..=127).contains(&program.chars().count()), "Invalid predicate length");
    let mut stack = vec![];
    for op in program.chars() {
        let word = op.to_digit(8).and_then(|index| words.get(index as usize));
        let next = match (op, word, &stack[..]) {
            ('z', ..) => Number(U256::ZERO),
            (_, Some(word), _) => Number(*word),
            ('=' | '!' | '&' | '|', _, [.., x, y]) => {
                let result = match (op, *x, *y) {
                    ('=', Number(x), Number(y)) => x == y,
                    ('!', Number(x), Number(y)) => x != y,
                    ('&', Truth(x), Truth(y)) => x && y,
                    ('|', Truth(x), Truth(y)) => x || y,
                    _ => return Err(crate::invalid!("Invalid operand types")),
                };
                stack.truncate(stack.len() - 2);
                Truth(result)
            }
            _ => return Err(crate::invalid!("Invalid instruction or stack")),
        };
        stack.push(next);
    }
    match stack[..] {
        [Truth(result)] => Ok(result),
        _ => Err(crate::invalid!("Expected one Boolean")),
    }
}

fn encode(record: &Value) -> Vec<u8> {
    (json::canonical(record) + "\n").into_bytes()
}

/// Called after the kernel accepts the exact program. No observed values.
pub fn package(prop: &str, code: &[u8], names: &[String], proof: &[u8], program: &str) -> Result<Vec<u8>> {
    run(program, &vec![U256::ZERO; names.len()])?;
    Ok(encode(&json!({"format": FORMAT, "property": prop, "runtime_sha256": hex(&sha256(code)),
                      "proof": cid(proof, Codec::Raw), "inputs": names, "program": program})))
}

/// PASS (true) or FAIL and the property CID. Every error means UNKNOWN.
///
/// pin must come from the trusted wallet build or local preparation, never from the supplier of the packet.
/// The caller authenticates the observations. No Lean, network or disk access.
pub fn evaluate(
    packet: &[u8],
    pin: &str,
    code: &[u8],
    observations: &BTreeMap<String, U256>,
) -> Result<(bool, String)> {
    need!(
        packet.len() <= MAX_BYTES && cid(packet, Codec::Raw) == pin,
        "Prepared predicate differs from the trusted CID"
    );
    let record = json::parse(packet)?;
    let text = |name: &str| record.get(name).and_then(Value::as_str).unwrap_or_default();
    let keys = record.as_object().into_iter().flat_map(|record| record.keys());
    need!(
        keys.eq(["format", "inputs", "program", "proof", "property", "runtime_sha256"])
            && text("format") == FORMAT
            && encode(&record) == packet
            && valid(text("property"), Codec::Dag)
            && valid(text("proof"), Codec::Raw),
        "Malformed prepared predicate"
    );
    need!(
        (1..=MAX_RUNTIME).contains(&code.len()) && hex(&sha256(code)) == text("runtime_sha256"),
        "Different runtime bytecode"
    );
    let names = record.get("inputs").and_then(Value::as_array);
    let names = names.ok_or_else(|| crate::invalid!("Expected a list of at most eight input sources"))?;
    let names: Option<Vec<String>> = names.iter().map(|name| name.as_str().map(String::from)).collect();
    let names = names.ok_or_else(|| crate::invalid!("Expected a string input source"))?;
    inputs::header(&names)?;
    let words: Option<Vec<U256>> = names.iter().map(|name| observations.get(name).copied()).collect();
    let Some(words) = words
        .filter(|words| !words.is_empty() && words.len() == observations.len() && inputs::split(&names).0.is_empty())
    else {
        return Err(crate::invalid!("Supply exactly the named observations from the prepared predicate"));
    };
    Ok((run(text("program"), &words)?, text("property").into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{identity, models::Rule};

    const CODE: &[u8] = b"\x00\x01";
    const PROGRAM: &str = "2z!02=1z=12=|&&";

    fn names() -> Vec<String> {
        ["storage:0", "storage:1", "wallet:signer"].map(String::from).to_vec()
    }

    fn prop() -> String {
        identity::property_id(&Rule::plain(*b"predicate-v1 storage:0 storage:1 wallet:signer\n")).unwrap()
    }

    fn packet() -> Vec<u8> {
        package(&prop(), CODE, &names(), b"proof", PROGRAM).unwrap()
    }

    fn observed(values: [U256; 3]) -> BTreeMap<String, U256> {
        names().into_iter().zip(values).collect()
    }

    fn sample() -> BTreeMap<String, U256> {
        observed([42, 0, 42].map(U256::from))
    }

    fn replaced(old: &str, new: &str) -> Vec<u8> {
        let text = String::from_utf8(packet()).unwrap();
        assert!(text.contains(old));
        text.replace(old, new).into_bytes()
    }

    #[test]
    fn decisions_cover_bounds_and_aliases() {
        let (packet, zero) = (packet(), U256::ZERO);
        let pin = cid(&packet, Codec::Raw);
        let numbers = [zero, U256::from(1), U256::from(42), U256([255; 32])];
        for x in numbers {
            for y in numbers {
                for key in numbers {
                    let expected = key != zero && x == key && (y == zero || y == key);
                    let result = evaluate(&packet, &pin, CODE, &observed([x, y, key])).unwrap();
                    assert_eq!(result, (expected, prop()));
                }
            }
        }
    }

    #[test]
    fn wrong_bindings_are_unknown() {
        let pin = cid(&packet(), Codec::Raw);
        let proof = cid(b"proof", Codec::Raw);
        for field in ["storage:0", "wallet:signer", "runtime_sha256", &prop(), &proof, PROGRAM, FORMAT] {
            let changed = replaced(field, "x");
            assert!(evaluate(&changed, &pin, CODE, &sample()).is_err(), "{field}");
            // Not even the matching CID makes other fields valid.
            assert!(evaluate(&changed, &cid(&changed, Codec::Raw), CODE, &sample()).is_err(), "{field}");
        }
        for (pin, code) in [(pin.as_str(), &CODE[1..]), ("", CODE), (&pin, b"")] {
            assert!(evaluate(&packet(), pin, code, &sample()).is_err());
        }
        for old in ["{", "\"program\"", ",\"proof\""] {
            let changed = replaced(old, &format!(" {old}"));
            assert!(evaluate(&changed, &cid(&changed, Codec::Raw), CODE, &sample()).is_err(), "{old}");
        }
    }

    #[test]
    fn bad_programs_fail_closed_even_with_a_matching_digest() {
        let long = "z".repeat(128);
        for program in ["", "2", "7z=", "z=", "01&", "02=!", "02=22==", "02=z", "02=X", "3z=", "8", &long] {
            let changed = replaced(PROGRAM, program);
            assert!(evaluate(&changed, &cid(&changed, Codec::Raw), CODE, &sample()).is_err(), "{program}");
            assert!(package(&prop(), CODE, &names(), b"proof", program).is_err(), "{program}");
        }
    }

    #[test]
    fn no_default_inputs() {
        let (packet, sample) = (packet(), sample());
        let pin = cid(&packet, Codec::Raw);
        let mut extra = sample.clone();
        extra.insert("extra".into(), U256::ZERO);
        let mut missing = sample.clone();
        missing.remove("storage:1");
        let mut other = missing.clone();
        other.insert("storage:2".into(), U256::ZERO);
        for observations in [BTreeMap::new(), extra, missing, other] {
            assert!(evaluate(&packet, &pin, CODE, &observations).is_err());
        }
        assert!(evaluate(&packet, &pin, CODE, &sample).unwrap().0);
    }
}
