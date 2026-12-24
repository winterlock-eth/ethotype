//! Look up a single catalog under pcc.<domain>. Never follow offchain redirects.
use crate::{
    content::{Codec, binary, hex, text, valid},
    dnssec::{self, Status},
    ens,
    error::Result,
    ethereum, invalid, ipfs, need, sys,
};
use serde_json::{Value, json};
use std::{net::IpAddr, process::Command, time::Duration};

const IPFS_NS: [u8; 2] = [0xe3, 0x01]; // ERC-1577 IPFS multicodec
const PUBLIC_DNS: &str = "1.1.1.1";
const TIMEOUT: Duration = Duration::from_secs(12);

/// Check and normalize a domain.
pub fn name(domain: &str) -> Result<String> {
    let labels: Vec<_> = domain.split('.').collect();
    let last = labels.last().copied().unwrap_or_default();
    let plain = |label: &&str| {
        (1..=63).contains(&label.len())
            && label.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
            && !label.starts_with('-')
            && !label.ends_with('-')
    };
    need!(
        labels.len() >= 2
            && domain.len() <= 240
            && labels.iter().all(plain)
            && !last.bytes().all(|c| c.is_ascii_digit())
            && !(last == "eth" && labels.iter().any(|label| label.get(2..4) == Some("--"))),
        "Expected a lowercase ASCII domain or ENS name"
    );
    Ok(format!("pcc.{domain}"))
}

/// Instructions for pointing a domain at a catalog.
pub fn record(domain: &str, key: &str) -> Result<String> {
    let host = name(domain)?;
    if !host.ends_with(".eth") {
        return Ok(format!("_dnslink.{host}. IN TXT \"dnslink=/ipfs/{key}\""));
    }
    let value = binary(key).ok_or_else(|| invalid!("Expected a catalog CID"))?;
    Ok(format!("{host} contenthash ipfs://{key} (0x{})", hex(&[&IPFS_NS[..], &value].concat())))
}

/// The CID of the domain's catalog. browse accepts unsigned DNS after a warning.
pub fn resolve(domain: &str, browse: bool) -> Result<String> {
    let host = name(domain)?;
    if host.ends_with(".eth") {
        return catalog(&host, ethereum::endpoint("ENS_RPC_URL"), ethereum::endpoint("ETH_RPC_URL"), &rpc);
    }
    let server = match sys::setting("DNS_SERVER").filter(|server| !server.is_empty()) {
        Some(server) => Some(address(&server)?),
        None => None,
    };
    let installed = sys::which("delv").is_some();
    Dns {
        delv: if installed { Some(&delv) } else { None },
        builtin: &|query, server| {
            dnssec::lookup(query, server.map(String::from).or_else(dnssec::system_resolver).as_deref())
        },
        server,
        private: ipfs::use_kubo(),
    }
    .link(&host, browse)
}

/// The records in delv's notation, and whether they are signed.
type Answer = (Status, Vec<String>);

/// Takes the query and the server.
type Ask<'a, T> = &'a dyn Fn(&str, Option<&str>) -> Option<T>;

struct Dns<'a> {
    /// Whether BIND delv succeeded, and its output.
    delv: Option<Ask<'a, (bool, String)>>,
    builtin: Ask<'a, Answer>,
    /// The user's choice.
    server: Option<String>,
    /// Never tell a public resolver what the user looks up.
    private: bool,
}

fn address(text: &str) -> Result<String> {
    // IPv6 addresses of the local network can name the interface.
    let (plain, scope) = text.split_once('%').map_or((text, None), |(plain, scope)| (plain, Some(scope)));
    let valid = match plain.parse() {
        Ok(IpAddr::V4(_)) => scope.is_none(),
        Ok(IpAddr::V6(_)) => scope.is_none_or(|scope| !scope.is_empty() && !scope.contains('%')),
        Err(_) => false,
    };
    need!(valid, "ETHOTYPE_DNS_SERVER must be the IP address of a DNSSEC-capable resolver");
    Ok(text.into())
}

fn delv(query: &str, server: Option<&str>) -> Option<(bool, String)> {
    let mut command = Command::new("delv");
    command.args(server.map(|server| format!("@{server}")));
    command.args(["+nottl", "+noclass", "+nodnssec", "+trust", "-q", query, "-t", "TXT"]);
    let output = sys::run(&mut command, b"", TIMEOUT, sys::Limits::default()).ok()?;
    // delv escapes everything else, so other bytes are no answer of delv.
    Some((output.status.success(), String::from_utf8(output.stdout).ok().filter(|text| text.is_ascii())?))
}

/// Separate the first word from the rest.
fn word(text: &str) -> (&str, &str) {
    let text = text.trim_start();
    let (word, rest) = text.split_once(char::is_whitespace).unwrap_or((text, ""));
    (word, rest.trim_start())
}

impl Dns<'_> {
    /// Ask one resolver and check the signatures here. None means the answer did not validate.
    fn delv(&self, query: &str, server: Option<&str>) -> Result<Option<Answer>> {
        let Some((success, output)) = self.delv.and_then(|delv| delv(query, server)) else { return Ok(None) };
        let mut lines = output.lines();
        let status = match lines.next() {
            Some("; negative response, fully validated") => {
                return Err(invalid!("No catalog is published at {query} Check the domain name."));
            }
            // Accept a direct TXT record only. Associate the trust marker with its own RRset.
            Some("; fully validated") => Status::Validated,
            Some("; unsigned answer") => Status::Unsigned,
            _ => return Ok(None),
        };
        Ok(success.then(|| (status, lines.map(String::from).collect())))
    }

    /// The same without delv. It cannot prove that a domain is unsigned, so it never returns such an answer.
    fn builtin(&self, query: &str, server: Option<&str>) -> Result<Option<Answer>> {
        match (self.builtin)(query, server) {
            Some(answer) if answer.0 == Status::Validated => Ok(Some(answer)),
            Some((Status::Missing, _)) if server.is_some() => {
                Err(invalid!("No catalog found at {query} Check the domain name."))
            }
            Some(_) if server.is_some() => Err(invalid!(
                "The answer for {query} is not signed and may be forged. Ask the publisher to enable \
                 DNSSEC, install BIND delv to browse unsigned domains, or use a reviewed catalog CID."
            )),
            _ => Ok(None),
        }
    }

    /// Either check may accept an answer. macOS brings a delv that cannot verify anything.
    fn ask(&self, query: &str, server: Option<&str>) -> Result<Option<Answer>> {
        match self.delv(query, server)? {
            None => self.builtin(query, server),
            answer => Ok(answer),
        }
    }

    fn link(&self, host: &str, browse: bool) -> Result<String> {
        let query = format!("_dnslink.{host}.");
        let mut answer = self.ask(&query, self.server.as_deref())?;
        // Many routers and Ubuntu's default resolver drop signatures. A public resolver only carries
        // the signed answer, but it sees the name. Never ask it in private mode or against a choice.
        if answer.is_none() && self.server.is_none() && !self.private {
            answer = self.ask(&query, Some(PUBLIC_DNS))?;
        }
        let (status, lines) = answer.ok_or_else(|| {
            invalid!(
                "No validated DNS response for {query} Set ETHOTYPE_DNS_SERVER to a \
                 DNSSEC-capable resolver IP or use a reviewed catalog CID."
            )
        })?;
        if status != Status::Validated {
            need!(browse, "Unsigned DNSLink. Verify the CID independently or enable DNSSEC");
            sys::progress("WARNING unsigned DNSLink, verify the CID independently");
        }
        let mut found = Vec::new();
        for line in &lines {
            let (owner, rest) = word(line);
            let (kind, value) = word(rest);
            need!(
                owner.eq_ignore_ascii_case(&query) && kind == "TXT" && !value.is_empty(),
                "Expected direct TXT records at {query}"
            );
            let value = value.replace("\" \"", "");
            if let Some(link) = value.strip_prefix("\"dnslink=") {
                let key = link.strip_prefix("/ipfs/").and_then(|link| link.strip_suffix('"'));
                let key = key.filter(|key| valid(key, Codec::Raw));
                found.push(
                    key.ok_or_else(|| invalid!("Expected a direct DNSLink to an Ethotype catalog CID"))?.to_string(),
                );
            }
        }
        match &found[..] {
            [key] => Ok(key.clone()),
            _ => Err(invalid!("Expected one DNSLink at {query}")),
        }
    }
}

/// Asks an Ethereum service, or the public one that this command uses.
type Rpc<'a> = &'a dyn Fn(&str, Value, Option<&str>) -> Result<Value>;

fn rpc(method: &str, params: Value, url: Option<&str>) -> Result<Value> {
    let url = match url {
        Some(url) => url,
        None => ethereum::public()?,
    };
    ethereum::rpc(method, params, Some(url))
}

fn contenthash(host: &str, ens: Option<String>, eth: Option<String>, rpc: Rpc) -> Result<Vec<u8>> {
    let chosen = ens.is_some();
    let mut url = ens.or(eth);
    if url.is_some() && rpc("eth_chainId", json!([]), url.as_deref())? != "0x1" {
        need!(!chosen, "ENS_RPC_URL must point to Ethereum mainnet");
        url = None; // ETH_RPC_URL serves the contract's chain. ENS lives on mainnet.
    }
    ens::contenthash(host, &|params| {
        Ok(rpc("eth_call", params, url.as_deref())?.as_str().unwrap_or_default().to_string())
    })
}

fn catalog(host: &str, ens: Option<String>, eth: Option<String>, rpc: Rpc) -> Result<String> {
    let content = contenthash(host, ens, eth, rpc)
        .map_err(|err| invalid!("No catalog found at {host}, or its ENS record could not be read. {err}"))?;
    need!(!content.is_empty(), "No catalog is published at {host}. Check the name.");
    content
        .strip_prefix(&IPFS_NS)
        .map(text)
        .filter(|key| valid(key, Codec::Raw))
        .ok_or_else(|| invalid!("Expected ENS contenthash to point to an Ethotype catalog CID"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::cid, ens::tests::response};
    use std::cell::RefCell;

    const DOMAIN: &str = "example.org";
    const QUERY: &str = "_dnslink.pcc.example.org.";

    fn key() -> String {
        cid(b"{}", Codec::Raw)
    }

    fn txt() -> String {
        format!("{QUERY} TXT \"dnslink=/ipfs/{}\"", key())
    }

    fn servers(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// Both ways to ask, with prepared answers. Returns the result and the servers that were asked.
    fn run(
        delv: Option<&[Option<&str>]>,
        builtin: &[Option<Answer>],
        browse: bool,
        server: Option<&str>,
        private: bool,
    ) -> (std::result::Result<String, String>, Vec<String>, Vec<String>) {
        let (one, two) = (RefCell::new(vec![]), RefCell::new(vec![]));
        let log = |list: &RefCell<Vec<String>>, query: &str, server: Option<&str>| {
            assert_eq!(query, QUERY);
            list.borrow_mut().push(server.unwrap_or("system").to_string());
            list.borrow().len() - 1
        };
        let run = |query: &str, server: Option<&str>| {
            let at = log(&one, query, server);
            delv.and_then(|answers| answers.get(at).copied().flatten()).map(|text| (true, text.to_string()))
        };
        let lookup = |query: &str, server: Option<&str>| builtin.get(log(&two, query, server)).cloned().flatten();
        let dns = Dns {
            delv: if delv.is_some() { Some(&run) } else { None },
            builtin: &lookup,
            server: server.map(String::from),
            private,
        };
        let found = dns.link(&name(DOMAIN).unwrap(), browse).map_err(|err| err.text);
        (found, one.into_inner(), two.into_inner())
    }

    #[test]
    fn names() {
        assert_eq!(name("a-b.example.org").unwrap(), "pcc.a-b.example.org");
        assert!(name("xn--test.org").is_ok() && name(&format!("{}.com", "a".repeat(63))).is_ok());
        for bad in [
            "test",
            "",
            ".",
            "example.org.",
            "@server.org",
            "bad..name",
            "a/example.org",
            "127.0.0.1",
            "xn--test.eth",
            "ab--c.eth",
            "-a.org",
            "a-.org",
            "XX.eth",
            "a_b.org",
            "ä.org",
            "a.org\n",
            &format!("{}.com", "a".repeat(64)),
            &format!("{}com", "a.".repeat(119)),
        ] {
            assert!(name(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn records() {
        assert_eq!(record(DOMAIN, &key()).unwrap(), txt().replace(" TXT", " IN TXT"));
        let expected =
            format!("pcc.example.eth contenthash ipfs://{0} (0xe301{1})", key(), hex(&binary(&key()).unwrap()));
        assert_eq!(record("example.eth", &key()).unwrap(), expected);
        assert!(record("example.eth", "x").is_err() && record("test", &key()).is_err());
    }

    #[test]
    fn strict_records() {
        let read = |text: &str, browse| run(Some(&[Some(text)]), &[], browse, Some("192.0.2.1"), false).0;
        let (valid, unsigned) = (format!("; fully validated\n{}", txt()), format!("; unsigned answer\n{}", txt()));
        assert_eq!(read(&valid, false), Ok(key()));
        let split = valid.replace(&key(), &format!("{}\" \"{}", &key()[..30], &key()[30..]));
        assert_eq!(read(&split, false), Ok(key()));
        assert_eq!(read(&format!("{valid}\n{QUERY}\tTXT  \"v=spf1\""), false), Ok(key()));
        assert_eq!(read(&valid.replace("example.org", "Example.ORG"), false), Ok(key()));
        assert_eq!(read(&unsigned, true), Ok(key()));
        for bad in [
            unsigned.clone(),
            txt(),
            format!("{valid}\n{}", txt()),
            valid.replace("/ipfs/", "/ipns/"),
            valid.replace(&key(), &format!("{}/file", key())),
            valid.replace(&key(), &cid(b"{}", Codec::Dag)),
            valid.replace(&key(), &key().to_uppercase()),
            valid.replace(DOMAIN, "wrong.org"),
            valid.replace(" TXT ", " CNAME "),
            valid.replace(" TXT ", " IN TXT "),
            format!("; fully validated\n; unsigned answer\n{}", txt()),
            format!("; fully validated\n{QUERY} TXT"),
            format!("; fully validated\n{QUERY} TXT \"v=spf1\""),
            "; fully validated".into(),
        ] {
            assert!(read(&bad, false).is_err(), "{bad}");
        }
    }

    /// A resolver that drops signatures must not end the lookup or weaken the check.
    #[test]
    fn servers_with_delv() {
        let (valid, unsigned) = (format!("; fully validated\n{}", txt()), format!("; unsigned answer\n{}", txt()));
        let missing = "; negative response, fully validated\n";
        let ask = |replies: &[Option<&str>], server, private| {
            let (found, asked, _) = run(Some(replies), &[], false, server, private);
            (found, asked)
        };
        let both = servers(&["system", PUBLIC_DNS]);
        assert_eq!(ask(&[Some(&valid)], None, false), (Ok(key()), both[..1].to_vec()));
        for first in [Some(""), Some(&*txt()), None] {
            assert_eq!(ask(&[first, Some(&valid)], None, false), (Ok(key()), both.clone()));
        }
        for (second, reason) in [
            (Some(""), "No validated"),
            (Some(&*txt()), "No validated"),
            (None, "No validated"),
            (Some(&*unsigned), "Unsigned"),
            (Some(missing), "No catalog"),
        ] {
            let (found, asked) = ask(&[Some(""), second], None, false);
            assert!(found.unwrap_err().starts_with(reason));
            assert_eq!(asked, both);
        }
        // A signed "no such record" is final. Private mode and an explicit choice stay private.
        assert!(ask(&[Some(missing)], None, false).0.unwrap_err().starts_with("No catalog is published"));
        for (server, private, asked) in [(Some("192.0.2.1"), false, "192.0.2.1"), (None, true, "system")] {
            let (found, servers) = ask(&[Some(""), Some(&valid)], server, private);
            assert!(found.unwrap_err().starts_with("No validated DNS response"));
            assert_eq!(servers, [asked]);
        }
        // The output of a failed delv does not count.
        let failed = |_: &str, _: Option<&str>| Some((false, valid.clone()));
        let dns = Dns { delv: Some(&failed), builtin: &|_, _| None, server: None, private: true };
        assert!(dns.link("pcc.example.org", true).is_err());
    }

    #[test]
    fn servers_without_delv() {
        let good = Some((Status::Validated, vec![txt()]));
        let unsigned = Some((Status::Unsigned, vec![txt()]));
        let missing = Some((Status::Missing, vec![]));
        let ask = |replies: &[Option<Answer>], browse, server, private| {
            let (found, _, asked) = run(None, replies, browse, server, private);
            (found, asked)
        };
        let both = servers(&["system", PUBLIC_DNS]);
        assert_eq!(ask(std::slice::from_ref(&good), false, None, false), (Ok(key()), both[..1].to_vec()));
        for first in [&None, &unsigned, &missing] {
            assert_eq!(ask(&[first.clone(), good.clone()], false, None, false), (Ok(key()), both.clone()));
        }
        // Without delv nothing proves that a domain is unsigned, so browsing refuses it as well.
        for browse in [false, true] {
            for (second, reason) in [(&None, "No validated"), (&unsigned, "may be forged"), (&missing, "No catalog")] {
                let (found, asked) = ask(&[None, second.clone()], browse, None, false);
                assert!(found.unwrap_err().contains(reason));
                assert_eq!(asked, both);
            }
            let (found, _) = ask(std::slice::from_ref(&unsigned), browse, Some("192.0.2.1"), false);
            assert!(found.unwrap_err().contains("may be forged"));
        }
        for (server, private, asked) in [(Some("192.0.2.1"), false, "192.0.2.1"), (None, true, "system")] {
            let (found, servers) = ask(&[None, good.clone()], false, server, private);
            assert!(found.unwrap_err().starts_with("No validated"));
            assert_eq!(servers, [asked]);
        }
        // What /usr/bin/delv does on every Mac must not end the lookup.
        let broken = [Some(";; none:29: no crypto support\n")];
        let (found, _, asked) = run(Some(&broken), &[good], false, Some("192.0.2.1"), false);
        assert_eq!((found, asked), (Ok(key()), servers(&["192.0.2.1"])));
    }

    #[test]
    fn chosen_servers() {
        for good in ["192.0.2.1", "::1", "fe80::1%eth0"] {
            assert_eq!(address(good).unwrap(), good);
        }
        for bad in [
            "localhost",
            "192.0.2.1:53",
            "192.0.2.01",
            "192.0.2.1%eth0",
            "fe80::1%",
            "fe80::1%a%b",
            "[::1]",
            " ::1",
            "+x",
        ] {
            assert!(address(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn ens_names() {
        let content = [&IPFS_NS[..], &binary(&key()).unwrap()].concat();
        let whole = response(&content);
        let ask = |ens: Option<&str>, eth: Option<&str>, chain: &str, answer: &str| {
            let calls = RefCell::new(vec![]);
            let rpc = |method: &str, _, url: Option<&str>| {
                calls.borrow_mut().push(format!("{method} {}", url.unwrap_or("public")));
                Ok(json!(if method == "eth_chainId" { chain } else { answer }))
            };
            let found = catalog("pcc.example.eth", ens.map(String::from), eth.map(String::from), &rpc);
            (found.map_err(|err| err.text), calls.into_inner())
        };
        let calls = |chain: &str, used: &str| vec![format!("eth_chainId {chain}"), format!("eth_call {used}")];
        // Another chain's endpoint is no reason to fail, but an explicit ENS endpoint must be right.
        assert_eq!(ask(Some("ens"), Some("node"), "0x1", &whole), (Ok(key()), calls("ens", "ens")));
        assert_eq!(ask(None, Some("node"), "0x1", &whole), (Ok(key()), calls("node", "node")));
        assert_eq!(ask(None, Some("node"), "0x2105", &whole), (Ok(key()), calls("node", "public")));
        assert_eq!(ask(None, None, "", &whole), (Ok(key()), vec!["eth_call public".into()]));
        let (found, asked) = ask(Some("ens"), Some("node"), "0x5", &whole);
        assert!(found.unwrap_err().ends_with("ENS_RPC_URL must point to Ethereum mainnet"));
        assert_eq!(asked, ["eth_chainId ens"]);
        let error = |answer: &str| ask(None, None, "", answer).0.unwrap_err();
        assert_eq!(error(&response(b"")), "No catalog is published at pcc.example.eth. Check the name.");
        assert_eq!(
            error("0x"),
            "No catalog found at pcc.example.eth, or its ENS record could not be read. Invalid ENS response"
        );
        let other = [&IPFS_NS[..], &binary(&cid(b"{}", Codec::Dag)).unwrap()].concat();
        for bad in [[b"\xe5", &content[1..]].concat(), content[..37].to_vec(), [&content[..], b"\0"].concat(), other] {
            let text = "Expected ENS contenthash to point to an Ethotype catalog CID";
            assert_eq!(error(&response(&bad)), text);
        }
    }
}
