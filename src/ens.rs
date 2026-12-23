//! Read an ENS contenthash through the Universal Resolver. Never follow offchain redirects.
use crate::{content, error::Result, invalid, need, uint::U256};
use serde_json::{Value, json};

const UNIVERSAL: &str = "0xeEeEEEeE14D718C2B47D9923Deab1335E144EeEe";
const RESOLVE: [u8; 4] = [0x90, 0x61, 0xb9, 0x23]; // resolve(bytes,bytes)
const CONTENTHASH: [u8; 4] = [0xbc, 0x1c, 0x58, 0xd1]; // contenthash(bytes32)
const WORD: usize = 32;
const ROUNDS: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// Ethereum's hash. The later standard SHA3-256 pads differently.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    const RATE: usize = 136;
    let mut padded = data.to_vec();
    padded.push(1);
    padded.resize(padded.len().next_multiple_of(RATE), 0);
    *padded.last_mut().expect("at least one block") |= 0x80;
    let mut a = [0u64; 25];
    for block in padded.chunks(RATE) {
        for (lane, bytes) in a.iter_mut().zip(block.chunks(8)) {
            *lane ^= u64::from_le_bytes(bytes.try_into().expect("the rate is a multiple of 8"));
        }
        ROUNDS.iter().for_each(|constant| round(&mut a, *constant));
    }
    let mut out = [0; 32];
    for (bytes, lane) in out.chunks_mut(8).zip(a) {
        bytes.copy_from_slice(&lane.to_le_bytes());
    }
    out
}

fn round(a: &mut [u64; 25], constant: u64) {
    let c: [u64; 5] = std::array::from_fn(|x| (0..5).fold(0, |sum, y| sum ^ a[x + 5 * y]));
    for (i, lane) in a.iter_mut().enumerate() {
        *lane ^= c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1);
    }
    let (mut b, mut x, mut y) = (*a, 1, 0);
    for t in 0..24 {
        let next = (2 * x + 3 * y) % 5;
        b[y + 5 * next] = a[x + 5 * y].rotate_left((t + 1) * (t + 2) / 2 % 64);
        (x, y) = (y, next);
    }
    *a = std::array::from_fn(|i| b[i] ^ (!b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5]));
    a[0] ^= constant;
}

fn namehash(name: &str) -> [u8; WORD] {
    name.rsplit('.').fold([0; WORD], |node, label| keccak256(&[node, keccak256(label.as_bytes())].concat()))
}

fn number(value: usize) -> [u8; WORD] {
    U256::from(value as u64).0
}

fn packed(data: &[u8]) -> Vec<u8> {
    let mut out = [&number(data.len()), data].concat();
    out.resize(out.len().next_multiple_of(WORD), 0);
    out
}

/// The dynamic bytes value whose offset is stored at this position.
fn bytes(data: &[u8], position: usize) -> Option<&[u8]> {
    let read = |position: usize| {
        let word = data.get(position..position.checked_add(WORD)?)?;
        let (high, low) = word.split_at(WORD - 8);
        let value = u64::from_be_bytes(low.try_into().ok()?);
        high.iter().all(|&byte| byte == 0).then_some(value)?.try_into().ok()
    };
    let offset: usize = read(position)?;
    data.get(offset.checked_add(WORD)?..)?.get(..read(offset)?)
}

/// name is a valid domain, so each label is short.
fn request(name: &str) -> Value {
    let mut wire: Vec<u8> =
        name.split('.').flat_map(|label| [&[label.len() as u8], label.as_bytes()].concat()).collect();
    wire.push(0);
    let first = packed(&wire);
    let second = packed(&[&CONTENTHASH[..], &namehash(name)].concat());
    let data = [&RESOLVE[..], &number(2 * WORD), &number(2 * WORD + first.len()), &first, &second].concat();
    json!({"to": UNIVERSAL, "data": format!("0x{}", content::hex(&data))})
}

/// Ask through call(params), an eth_call. Empty bytes mean that no record is set.
pub fn contenthash(name: &str, call: &dyn Fn(Value) -> Result<String>) -> Result<Vec<u8>> {
    let raw = call(json!([request(name), "latest"]))?;
    let bad = || invalid!("Invalid ENS response");
    let data = raw.strip_prefix("0x").and_then(|digits| content::unhex(digits.as_bytes())).ok_or_else(bad)?;
    let answer = bytes(&data, 0).ok_or_else(bad)?;
    let resolver = data.get(WORD..2 * WORD).ok_or_else(bad)?;
    need!(resolver.iter().any(|&byte| byte != 0), "No ENS resolver for {name}");
    Ok(bytes(answer, 0).ok_or_else(bad)?.to_vec())
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::cell::RefCell;

    #[test]
    fn known_hashes() {
        for (data, hash) in [
            (&b""[..], "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
            (b"abc", "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"),
            (b"testing", "5f16f4c7f149ac4f9510d9cf8cf384038ad348b3bcdc01915f95de12df9d1b02"),
            (b"Transfer(address,address,uint256)", "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"),
        ] {
            assert_eq!(content::hex(&keccak256(data)), hash);
        }
        // Made with the Python version, which was compared with Foundry. Sizes around the block length.
        let all: Vec<u8> = (0..1000).map(|i| (i % 251) as u8).collect();
        let hashes: Vec<u8> = [0, 1, 31, 135, 136, 137, 272, 1000].iter().flat_map(|&n| keccak256(&all[..n])).collect();
        assert_eq!(
            content::hex(&keccak256(&hashes)),
            "a8ef571680431fce145287d85601547515fc96e733ab3e46ef75b42e43974a7d"
        );
        let eth = "93cdeb708b7545dc668eb9280176169d1c33cfd8ed6f04690a0bcc88a93fc4ae";
        assert_eq!(content::hex(&namehash("eth")), eth);
    }

    /// What the Universal Resolver returns for a record with these bytes.
    pub fn response(payload: &[u8]) -> String {
        let inner = [&number(WORD)[..], &packed(payload)].concat();
        format!("0x{}", content::hex(&[&number(2 * WORD)[..], &number(123), &packed(&inner)].concat()))
    }

    #[test]
    fn requests_and_responses() {
        let asked = RefCell::new(Value::Null);
        let read = |answer: String| {
            contenthash("pcc.example.eth", &|params| {
                asked.replace(params);
                Ok(answer.clone())
            })
        };
        let payload = [&b"\xe3\x01"[..], &[7; 36]].concat();
        let whole = response(&payload);
        assert_eq!(read(whole.clone()).unwrap(), payload);
        assert_eq!(read(response(b"")).unwrap(), b"");
        let wire = packed(b"\x03pcc\x07example\x03eth\0");
        let node = "bc1c58d180951d4f1b0705529d5d0a6f89c2937990b5687ecd3bcf6a9e5322600378e481";
        let query = packed(&content::unhex(node.as_bytes()).unwrap());
        let data = [&number(64)[..], &number(64 + wire.len()), &wire, &query].concat();
        let expected = json!([{"to": UNIVERSAL, "data": format!("0x9061b923{}", content::hex(&data))}, "latest"]);
        assert_eq!(*asked.borrow(), expected);
        let mut unset = whole.clone();
        unset.replace_range(2 + 64..2 + 128, &"0".repeat(64));
        assert_eq!(read(unset).unwrap_err().text, "No ENS resolver for pcc.example.eth");
        for bad in [
            "",
            "0x",
            "0",
            "0x0",
            &whole[2..],
            &whole[..200],
            &whole[..whole.len() - 64],
            &format!("0x{}", "ff".repeat(64)),
        ] {
            assert_eq!(read(bad.into()).unwrap_err().text, "Invalid ENS response", "{bad}");
        }
        // Offsets and sizes near the largest numbers must not overflow.
        for word in 0..5 {
            for digits in ["f".repeat(64), format!("{:0>64}", "f".repeat(16)), format!("{:0>64}", "f".repeat(15) + "0")]
            {
                let mut bad = whole.clone();
                bad.replace_range(2 + 64 * word..2 + 64 * (word + 1), &digits);
                assert_eq!(read(bad).is_ok(), word == 1);
            }
        }
    }
}
