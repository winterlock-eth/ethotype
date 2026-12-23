//! Resolve one contract and share its pinned observations across a wallet check.
use crate::{
    content,
    error::Result,
    http, invalid, json,
    lean::runtime::{MAX_RUNTIME, read_runtime},
    need,
    uint::U256,
};
use serde_json::{Value, json};
use std::{cell::RefCell, collections::BTreeMap, path::PathBuf, sync::OnceLock};

/// Ethereum mainnet, four independent operators without registration. ETH_RPC_URL replaces them.
pub const PUBLIC: [&str; 4] = [
    "https://ethereum-rpc.publicnode.com",
    "https://mainnet.gateway.tenderly.co",
    "https://ethereum.public.blockpi.network/v1/rpc/public",
    "https://eth-mainnet.public.blastapi.io",
];

/// The public service that this command uses.
static CHOSEN: OnceLock<&str> = OnceLock::new();

/// What to check: a contract on the chain, or a file with runtime bytecode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    Address(String),
    File(PathBuf),
}

/// A nonempty environment variable.
pub fn endpoint(name: &str) -> Option<String> {
    std::env::var_os(name).map(|url| url.to_string_lossy().into_owned()).filter(|url| !url.is_empty())
}

/// The first service that answers. One command reads everything there, so that all of it is one chain.
pub fn public() -> Result<&'static str> {
    match CHOSEN.get() {
        Some(url) => Ok(url),
        None => first(&PUBLIC, exchange).map(|url| *CHOSEN.get_or_init(|| url)),
    }
}

fn first<'a>(urls: &[&'a str], ask: impl Fn(&str, &str, Value) -> Result<Value>) -> Result<&'a str> {
    urls.iter().find(|url| ask(url, "eth_chainId", json!([])).is_ok_and(|chain| chain == "0x1")).copied().ok_or_else(
        || invalid!("No public Ethereum service answered. Try again or set ETH_RPC_URL to your own RPC endpoint"),
    )
}

/// Name the preset service that was used. A configured address can hold a key, so never print that.
pub fn service() -> Option<&'static str> {
    CHOSEN.get().filter(|_| endpoint("ETH_RPC_URL").is_none())?.split('/').nth(2)
}

/// url: ENS_RPC_URL for lookups of names, otherwise None.
pub fn rpc(method: &str, params: Value, url: Option<&str>) -> Result<Value> {
    match url.map(String::from).or_else(|| endpoint("ETH_RPC_URL")) {
        Some(url) => exchange(&url, method, params),
        None => exchange(public()?, method, params),
    }
}

fn exchange(url: &str, method: &str, params: Value) -> Result<Value> {
    need!(
        url.starts_with("http://") || url.starts_with("https://"),
        "ETH_RPC_URL and ENS_RPC_URL must start with https:// or http://"
    );
    let limit = match method {
        "eth_getCode" => 4096 + 2 * MAX_RUNTIME,
        "eth_getBlockByNumber" => 1 << 20,
        _ => 4096,
    };
    let request = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
    result(method, json::parse(&http::post(url, &request, limit)?)?)
}

fn result(method: &str, mut answer: Value) -> Result<Value> {
    if let Some(error) = answer.get("error").and_then(Value::as_object) {
        // Name the reason, for example a refused call or a request limit. Never print control characters.
        return Err(match error.get("message") {
            None | Some(Value::Null) => invalid!("{method} failed"),
            Some(Value::String(text)) => invalid!("{method} failed: {}", http::escaped(text, 100)),
            Some(other) => invalid!("{method} failed: {}", http::escaped(&other.to_string(), 100)),
        });
    }
    let result = answer.get_mut("result").map(Value::take).unwrap_or_default();
    let expected = if method == "eth_getBlockByNumber" { result.is_object() } else { result.is_string() };
    need!(answer["jsonrpc"] == "2.0" && answer["id"] == json!(1) && expected, "{method} failed");
    Ok(result)
}

/// One request to the chain that a snapshot belongs to.
type Call<'a> = &'a dyn Fn(&str, Value) -> Result<Value>;

fn chain(method: &str, params: Value) -> Result<Value> {
    rpc(method, params, None)
}

#[derive(Debug, Clone, Default)]
pub struct Snapshot {
    pub code: Vec<u8>,
    pub address: Option<String>,
    pub block: Option<String>,
    pub block_hash: Option<String>,
    observed: RefCell<BTreeMap<String, U256>>,
}

impl Snapshot {
    /// Runtime bytecode without a deployment.
    pub fn local(code: Vec<u8>) -> Self {
        Self { code, ..Self::default() }
    }

    /// source=runtime, or the block and the preset service that was used.
    pub fn provenance(&self) -> String {
        match (&self.block, service()) {
            (None, _) => "source=runtime".into(),
            (Some(block), None) => format!("block={block}"),
            (Some(block), Some(host)) => format!("block={block} rpc={host}"),
        }
    }

    /// Only chain sources reach here. Local expectations are never cached.
    pub fn observe(&self, source: &str) -> Result<U256> {
        self.observe_with(source, &chain)
    }

    fn observe_with(&self, source: &str, call: Call) -> Result<U256> {
        let address = self.address.as_deref().ok_or_else(|| invalid!("{source} requires a deployed address"))?;
        if let Some(value) = self.observed.borrow().get(source) {
            return Ok(*value);
        }
        let value = if source == "address" {
            number(address).ok_or_else(|| invalid!("Expected a 20-byte contract address"))?
        } else if source == "chainid" {
            let raw = call("eth_chainId", json!([]))?;
            raw.as_str().filter(|raw| quantity(raw)).and_then(number).ok_or_else(|| invalid!("Invalid RPC chain ID"))?
        } else if let Some(slot) = source.strip_prefix("storage:") {
            let at = U256::decimal(slot)?.hex();
            let raw = call("eth_getStorageAt", json!([address, at, selector(self.block_hash.as_deref())?]))?;
            raw.as_str()
                .filter(|raw| digits(raw, 64))
                .and_then(number)
                .ok_or_else(|| invalid!("Expected a 32-byte storage word for slot {slot}"))?
        } else {
            return Err(invalid!("Unknown observation"));
        };
        self.observed.borrow_mut().insert(source.into(), value);
        Ok(value)
    }

    /// The address in the slot of a source like code:SLOT. Refuse truncation, packed pointers and self-links.
    pub fn dependency(&self, source: &str) -> Result<String> {
        self.dependency_with(source, &chain)
    }

    fn dependency_with(&self, source: &str, call: Call) -> Result<String> {
        let slot = source.strip_prefix("code:").unwrap_or(source);
        let value = self.observe_with(&format!("storage:{slot}"), call)?;
        need!(
            value != U256::ZERO && value.0[..12] == [0; 12] && Some(value) != self.address.as_deref().and_then(number),
            "Expected a nonzero, distinct implementation address"
        );
        Ok(format!("0x{}", content::hex(&value.0[12..])))
    }

    /// Read a related deployment at this exact block, never at a new head.
    pub fn at(&self, address: &str) -> Result<Snapshot> {
        deployed(address, self.block.as_deref(), self.block_hash.as_deref(), &chain)
    }
}

pub fn subject(target: &Target) -> Result<Snapshot> {
    match target {
        Target::File(path) => Ok(Snapshot::local(read_runtime(path)?)),
        Target::Address(address) => latest(address, &chain),
    }
}

fn latest(address: &str, call: Call) -> Result<Snapshot> {
    validate(address)?;
    let head = call("eth_getBlockByNumber", json!(["latest", false]))?;
    deployed(address, head["number"].as_str(), head["hash"].as_str(), call)
}

fn deployed(address: &str, block: Option<&str>, hash: Option<&str>, call: Call) -> Result<Snapshot> {
    validate(address)?;
    let code = call("eth_getCode", json!([address, selector(hash)?]))?;
    if code == "0x" {
        let hint = " on Ethereum mainnet. Set ETH_RPC_URL for another chain";
        let place = if endpoint("ETH_RPC_URL").is_some() { "" } else { hint };
        return Err(invalid!("No deployed code at this address{place}"));
    }
    let code = runtime(code.as_str().unwrap_or_default())?;
    need!(block.is_some_and(quantity), "Invalid RPC block number");
    Ok(Snapshot {
        code,
        address: Some(address.into()),
        block: block.map(String::from),
        block_hash: hash.map(String::from),
        observed: RefCell::default(),
    })
}

/// Runtime code as a service returns it.
fn runtime(text: &str) -> Result<Vec<u8>> {
    text.strip_prefix("0x")
        .and_then(|digits| content::unhex(digits.as_bytes()))
        .filter(|code| (1..=MAX_RUNTIME).contains(&code.len()))
        .ok_or_else(|| invalid!("Expected 1–{MAX_RUNTIME} bytes of runtime code"))
}

fn validate(address: &str) -> Result {
    need!(digits(address, 40), "Expected a 20-byte contract address");
    Ok(())
}

/// Ask for a block by its hash, and only while it belongs to the chain.
fn selector(hash: Option<&str>) -> Result<Value> {
    let hash = hash.filter(|hash| digits(hash, 64)).ok_or_else(|| invalid!("Invalid RPC block hash"))?;
    Ok(json!({"blockHash": hash, "requireCanonical": true}))
}

/// 0x and exactly this many hex digits.
fn digits(text: &str, count: usize) -> bool {
    text.strip_prefix("0x").is_some_and(|hex| hex.len() == count && hex.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// A number in the RPC notation, up to 256 bits without leading zeros.
fn quantity(text: &str) -> bool {
    (3..=66).contains(&text.len()) && digits(text, text.len() - 2) && (text == "0x0" || !text.starts_with("0x0"))
}

fn number(text: &str) -> Option<U256> {
    U256::from_hex(text.strip_prefix("0x")?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        http::testing::{answer, serve},
        sys::TempDir,
    };
    use std::cell::Cell;

    const ADDRESS: &str = "0x00000000000000000000000000000000000000aA";
    const HASH: &str = "0x0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a";

    fn snapshot() -> Snapshot {
        let call = |method: &str, _| Ok(json!(if method == "eth_getCode" { "0x6001" } else { "" }));
        deployed(ADDRESS, Some("0x10"), Some(HASH), &call).unwrap()
    }

    #[test]
    fn answers() {
        let good = json!({"jsonrpc": "2.0", "id": 1, "result": "0x1"});
        assert_eq!(result("eth_call", good.clone()).unwrap(), "0x1");
        for (key, value) in [
            ("id", json!(true)),
            ("id", json!("1")),
            ("id", json!(1.0)),
            ("id", json!(2)),
            ("jsonrpc", json!(2.0)),
            ("jsonrpc", Value::Null),
            ("result", json!(1)),
            ("result", json!({})),
            ("result", Value::Null),
            ("error", json!({})),
        ] {
            let mut bad = good.clone();
            bad[key] = value;
            assert_eq!(result("eth_call", bad.clone()).unwrap_err().text, "eth_call failed", "{bad}");
        }
        for bad in [json!([]), json!("0x1"), json!({}), Value::Null] {
            assert!(result("eth_call", bad).is_err());
        }
        assert!(result("eth_getBlockByNumber", good).is_err());
        let refused = |message: &str| result("eth_call", json!({"error": {"message": message}})).unwrap_err().text;
        assert_eq!(refused("execution reverted"), "eth_call failed: execution reverted");
        assert_eq!(refused("\n\u{1b}[2JPASS"), "eth_call failed: \\n\\x1b[2JPASS");
        assert_eq!(refused(&"\n".repeat(999)).len(), "eth_call failed: ".len() + 100);
    }

    #[test]
    fn requests() {
        let reply = |body: &[u8]| answer("200 OK", "", body);
        let code = format!(r#"{{"jsonrpc":"2.0","id":1,"result":"0x{}"}}"#, "ff".repeat(MAX_RUNTIME));
        let (address, asked) = serve(vec![
            reply(code.as_bytes()),
            reply(code.as_bytes()),
            reply(b"{"),
            reply(&[b' '; 4097]),
            reply(&[0xff]),
        ]);
        let ask = |method: &str| exchange(&format!("http://{address}"), method, json!([ADDRESS]));
        assert_eq!(runtime(ask("eth_getCode").unwrap().as_str().unwrap()).unwrap(), [255; MAX_RUNTIME]);
        for reason in ["Oversized RPC response", "Invalid JSON", "Oversized RPC response", "Invalid JSON"] {
            assert!(ask("eth_chainId").unwrap_err().text.starts_with(reason));
        }
        let first = asked.recv().unwrap();
        let sent = json::parse(first.split_once("\r\n\r\n").unwrap().1.as_bytes()).unwrap();
        assert_eq!(sent, json!({"jsonrpc": "2.0", "id": 1, "method": "eth_getCode", "params": [ADDRESS]}));
        for bad in ["file:///etc/passwd", "node.example", "ws://node"] {
            assert!(exchange(bad, "eth_chainId", json!([])).unwrap_err().text.contains("must start with"));
        }
    }

    #[test]
    fn the_first_public_service_on_mainnet_serves_the_command() {
        let asked = RefCell::new(vec![]);
        let ask = |url: &str, method: &str, _| {
            asked.borrow_mut().push(url.to_string());
            match (url, method) {
                ("a", _) => Err(invalid!("down")),
                ("b", _) => Ok(json!("0x5")),
                (_, "eth_chainId") => Ok(json!("0x1")),
                _ => panic!("another method"),
            }
        };
        assert_eq!(first(&["a", "b", "c", "d"], ask).unwrap(), "c");
        assert_eq!(*asked.borrow(), ["a", "b", "c"]);
        assert!(first(&["a", "b"], ask).unwrap_err().text.starts_with("No public Ethereum service answered"));
    }

    #[test]
    fn deployments() {
        let calls = RefCell::new(vec![]);
        let run = |target: &str, number: Value, hash: Value, code: &str| {
            calls.borrow_mut().clear();
            latest(target, &|method, params| {
                calls.borrow_mut().push((method.to_string(), params));
                Ok(match method {
                    "eth_getBlockByNumber" => json!({"number": number, "hash": hash}),
                    "eth_getCode" => json!(code),
                    _ => panic!("{method}"),
                })
            })
        };
        let found = run(ADDRESS, json!("0x10"), json!(HASH), "0x00ff").unwrap();
        assert_eq!((&found.code[..], found.address.as_deref()), (&[0, 255][..], Some(ADDRESS)));
        assert_eq!((found.block.as_deref(), found.block_hash.as_deref()), (Some("0x10"), Some(HASH)));
        assert_eq!(found.provenance(), "block=0x10");
        let pinned = json!([ADDRESS, {"blockHash": HASH, "requireCanonical": true}]);
        let head = ("eth_getBlockByNumber".to_string(), json!(["latest", false]));
        assert_eq!(*calls.borrow(), [head, ("eth_getCode".to_string(), pinned)]);
        for (number, hash, code) in [
            (json!("0x010"), json!(HASH), "0x00"),
            (json!("0x"), json!(HASH), "0x00"),
            (json!(16), json!(HASH), "0x00"),
            (Value::Null, json!(HASH), "0x00"),
            (json!("0x10"), json!(&HASH[..65]), "0x00"),
            (json!("0x10"), Value::Null, "0x00"),
            (json!("0x10"), json!(HASH), "0x"),
            (json!("0x10"), json!(HASH), "0x0"),
            (json!("0x10"), json!(HASH), "00"),
            (json!("0x10"), json!(HASH), "0x+1"),
        ] {
            assert!(run(ADDRESS, number.clone(), hash.clone(), code).is_err(), "{number} {hash} {code}");
        }
        for bad in [
            "",
            "0x",
            &ADDRESS[2..],
            &ADDRESS[..41],
            &format!("{ADDRESS}0"),
            "0x+0000000000000000000000000000000000000aa",
        ] {
            assert!(run(bad, json!("0x10"), json!(HASH), "0x00").is_err(), "{bad}");
            assert!(calls.borrow().is_empty());
        }
    }

    #[test]
    fn runtimes() {
        let full = format!("0x{}", "00".repeat(MAX_RUNTIME));
        assert_eq!(runtime(&full).unwrap().len(), MAX_RUNTIME);
        for bad in ["0x", "0x1", "00", "0x0 0", "0xzz", "", &format!("{full}00")] {
            assert!(runtime(bad).is_err());
        }
        let folder = TempDir::new().unwrap();
        let path = folder.path().join("runtime.hex");
        std::fs::write(&path, format!("{full}\r\n")).unwrap();
        let local = subject(&Target::File(path)).unwrap();
        assert_eq!((local.code.len(), local.provenance()), (MAX_RUNTIME, "source=runtime".into()));
        assert_eq!(local.observe("address").unwrap_err().text, "address requires a deployed address");
        assert!(local.dependency("code:0").is_err() && local.at(ADDRESS).is_err());
    }

    #[test]
    fn observations_are_read_once() {
        let (snapshot, count) = (snapshot(), Cell::new(0));
        let word = format!("0x{:064x}", 7);
        let call = |method: &str, params: Value| {
            count.set(count.get() + 1);
            Ok(match method {
                "eth_chainId" => json!("0x2105"),
                "eth_getStorageAt" => {
                    assert_eq!(params, json!([ADDRESS, "0x100", {"blockHash": HASH, "requireCanonical": true}]));
                    json!(word)
                }
                _ => panic!("{method}"),
            })
        };
        for _ in 0..2 {
            for (source, value) in [("address", 0xaa), ("chainid", 0x2105), ("storage:256", 7)] {
                assert_eq!(snapshot.observe_with(source, &call).unwrap(), U256::from(value));
            }
        }
        assert_eq!(count.get(), 2);
        for bad in ["storage:-1", "storage:01", "storage:", "wallet:a", "code:0", ""] {
            assert!(snapshot.observe_with(bad, &call).is_err(), "{bad}");
        }
        assert_eq!(count.get(), 2);
        for (source, bad) in [
            ("storage:1", json!("0x7")),
            ("storage:1", json!(&word[2..])),
            ("storage:1", json!(format!("{word}0"))),
            ("storage:1", json!(7)),
            ("chainid", json!("0x01")),
            ("chainid", json!("0x")),
            ("chainid", json!(format!("0x1{}", "0".repeat(64)))),
        ] {
            assert!(super::tests::snapshot().observe_with(source, &|_, _| Ok(bad.clone())).is_err(), "{source} {bad}");
        }
    }

    #[test]
    fn dependencies() {
        let read = |word: String| snapshot().dependency_with("code:3", &|_, _| Ok(json!(format!("0x{word:0>64}"))));
        assert_eq!(read("Bb".into()).unwrap(), format!("0x{:0>40}", "bb"));
        assert_eq!(read("f".repeat(40)).unwrap(), format!("0x{}", "f".repeat(40)));
        for bad in ["0".into(), "aa".into(), format!("1{}", "0".repeat(40)), format!("1{:0>63}", "bb")] {
            assert_eq!(read(bad).unwrap_err().text, "Expected a nonzero, distinct implementation address");
        }
    }
}
