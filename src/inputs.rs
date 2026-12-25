//! Ordered, CID-bound sources for runtime bytes and uint256 observations.
use crate::{content, error::Result, invalid, need, uint::U256};
use std::collections::BTreeMap;

pub const MAX_INPUTS: usize = 8;
/// The first argument of such a rule is the contract as Demo.Code.
const CODE: &str = "predicate-v1";
/// The first argument of such a rule is the contract as plain bytes, Lean's ByteArray.
const BYTES: &str = "predicate-v2";
const MAX_HEADER: usize = CODE.len() + MAX_INPUTS * (6 + 79 * MAX_INPUTS);

/// Encode the first line without a newline. Order determines argument order. Lean writes the other first word if
/// the rule that it compiles takes plain bytes.
pub fn header(names: &[String]) -> Result<Vec<u8>> {
    line(CODE, names)
}

fn line(version: &str, names: &[String]) -> Result<Vec<u8>> {
    need!(names.len() <= MAX_INPUTS, "Expected a list of at most eight input sources");
    for (index, name) in names.iter().enumerate() {
        if let Some(path) = name.strip_prefix("code:") {
            need!(index == 0 || names[index - 1].starts_with("code:"), "Declare code inputs before scalar values");
            if let Some((parent, _)) = name.rsplit_once('/') {
                need!(names[..index].iter().any(|known| known == parent), "Declare the parent code path first");
            }
            U256::decimal(path.rsplit('/').next().unwrap_or(""))?;
        } else if let Some(slot) = name.strip_prefix("storage:") {
            U256::decimal(slot)?;
        } else if let Some(label) = name.strip_prefix("wallet:") {
            content::validate_name(label)?;
        } else {
            need!(
                name == "address" || name == "chainid",
                "Expected code:SLOT, storage:SLOT, wallet:NAME, address or chainid"
            );
        }
        need!(!names[..index].contains(name), "Duplicate input source");
    }
    let mut line = version.as_bytes().to_vec();
    for name in names {
        line.push(b' ');
        line.extend(name.as_bytes());
    }
    Ok(line)
}

/// Parse only the canonical header. Lean checks the expression rows.
pub fn names(table: &[u8]) -> Result<Vec<String>> {
    let end = table
        .iter()
        .take(MAX_HEADER + 1)
        .position(|&c| c == b'\n')
        .ok_or_else(|| invalid!("Missing or oversized predicate header"))?;
    let line = std::str::from_utf8(&table[..end]).map_err(|_| invalid!("Invalid predicate header"))?;
    let mut words = line.split(' ');
    let version = words.next().filter(|word| [CODE, BYTES].contains(word));
    let version = version.ok_or_else(|| invalid!("Invalid predicate header"))?;
    let sources: Vec<String> = words.map(String::from).collect();
    need!(self::line(version, &sources)? == line.as_bytes(), "Invalid predicate header");
    need!(
        version == CODE || !sources.iter().any(|name| name.starts_with("code:")),
        "A rule about plain bytes cannot take code:SLOT inputs yet"
    );
    Ok(sources)
}

/// Whether a rule takes the contract as plain bytes. Only for a table that `names` accepts.
pub fn plain_bytes(table: &[u8]) -> bool {
    table.starts_with(BYTES.as_bytes())
}

/// Code paths form a prefix. Each expands to two Nat arguments. Returns the paths without code: and the scalars.
pub fn split(sources: &[String]) -> (Vec<String>, Vec<String>) {
    let n = sources.iter().filter(|name| name.starts_with("code:")).count();
    (sources[..n].iter().map(|name| name["code:".len()..].to_string()).collect(), sources[n..].to_vec())
}

/// Decimal, or hex with 0x and optional leading zeros.
pub fn uint256(text: &str) -> Result<U256> {
    match text.strip_prefix("0x").and_then(U256::from_hex) {
        Some(value) => Ok(value),
        None => U256::decimal(text),
    }
}

pub type Wallet = BTreeMap<String, U256>;

/// Parse local --input NAME=VALUE flags.
pub fn wallet_values(items: &[String]) -> Result<Wallet> {
    let mut wallet = Wallet::new();
    for item in items {
        let (label, value) = item.split_once('=').map_or((item.as_str(), None), |(label, value)| (label, Some(value)));
        content::validate_name(label)?;
        match value {
            Some(value) if !wallet.contains_key(label) => wallet.insert(label.to_string(), uint256(value)?),
            _ => return Err(invalid!("Supply each --input NAME=VALUE exactly once")),
        };
    }
    Ok(wallet)
}

/// Validate all local arguments before reading any chain observations.
pub fn collect(names: &[String], wallet: &Wallet, mut observe: impl FnMut(&str) -> Result<U256>) -> Result<Vec<U256>> {
    header(names)?;
    for label in names.iter().filter_map(|name| name.strip_prefix("wallet:")) {
        need!(wallet.contains_key(label), "Expected --input {label}=VALUE (unsigned 256-bit integer)");
    }
    names
        .iter()
        .map(|name| match name.strip_prefix("wallet:") {
            Some(label) => Ok(wallet[label]),
            None => observe(name),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn list(text: &str) -> Vec<String> {
        text.split(' ').filter(|part| !part.is_empty()).map(String::from).collect()
    }

    #[test]
    fn headers() {
        for good in ["", "code:0 code:0/1 storage:7 wallet:owner address chainid", "wallet:a storage:0"] {
            let line = header(&list(good)).unwrap();
            assert_eq!(names(&[&line[..], b"\nc True\n"].concat()).unwrap(), list(good));
        }
        for bad in [
            "code:0/1",
            "storage:0 code:0",
            "storage:01",
            "storage:0 storage:0",
            "wallet:A",
            "wallet:",
            "code:",
            "block",
            "code:0 code:0",
            "a b c d e f g h i",
        ] {
            assert!(header(&list(bad)).is_err(), "{bad}");
        }
        for bad in ["predicate-v1", "predicate-v3\n", "predicate-v1 \n", "predicate-v1  address\n", "x\n", "\n"] {
            assert!(names(bad.as_bytes()).is_err(), "{bad:?}");
        }
        let (paths, scalars) = split(&list("code:0 code:0/1 address"));
        assert_eq!((paths, scalars), (list("0 0/1"), list("address")));
    }

    #[test]
    fn plain_bytes_take_no_other_code() {
        for (table, sources) in [
            ("predicate-v2\n", ""),
            ("predicate-v2 storage:7 wallet:owner address\n", "storage:7 wallet:owner address"),
        ] {
            assert_eq!(names(table.as_bytes()).unwrap(), list(sources));
            assert!(plain_bytes(table.as_bytes()));
        }
        assert!(!plain_bytes(b"predicate-v1 address\n"));
        let refused = names(b"predicate-v2 code:0 address\n").unwrap_err();
        assert_eq!(refused.text, "A rule about plain bytes cannot take code:SLOT inputs yet");
        for bad in ["predicate-v2", "predicate-v2 \n", "predicate-v2 storage:01\n", "predicate-v2 address address\n"] {
            assert!(names(bad.as_bytes()).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn values() {
        let wallet = wallet_values(&list("a=0x0A b=7")).unwrap();
        assert_eq!((wallet["a"], wallet["b"]), (U256::from(10), U256::from(7)));
        for bad in ["a", "a=", "a=0x", "a=-1", "A=1", "a=1 a=1", "a=0X1"] {
            assert!(wallet_values(&list(bad)).is_err(), "{bad}");
        }
        let mut seen = vec![];
        let row = collect(&list("address wallet:a"), &wallet, |name| {
            seen.push(name.to_string());
            Ok(U256::from(1))
        })
        .unwrap();
        assert_eq!(row, [U256::from(1), U256::from(10)]);
        assert_eq!(seen, ["address"]);
        assert!(
            collect(&list("address wallet:c"), &wallet, |_| panic!("observed before the arguments were checked"))
                .is_err()
        );
    }
}
