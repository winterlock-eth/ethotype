//! Ask the pinned QED reader which rows to keep and which hashes to reproduce.
use qed_verify::export::{Export, Limits, hx};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::{env, fs};

fn inspect(x: &Export, name: &str) -> serde_json::Value {
    let root = x.index_of(name).expect("missing model root");
    let mut visit = vec![root];
    let mut blocks = BTreeSet::new();
    let mut lines = BTreeSet::new();
    let mut hashes = BTreeMap::new();
    while let Some(i) = visit.pop() {
        let c = &x.consts[i];
        if hashes.contains_key(&c.name) {
            continue;
        }
        hashes.insert(&c.name, hx(&x.closure_hash(i)));
        lines.insert(c.line);
        visit.extend(x.refs(i));
        // A reachable member requires the entire inductive block.
        if let Some(b) = c.block {
            if blocks.insert(b) {
                for (j, other) in x.consts.iter().enumerate() {
                    if other.block == Some(b) {
                        visit.push(j);
                    }
                }
            }
        }
    }
    json!({"lines":lines, "axioms":x.axioms(root), "hashes":hashes})
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = env::args_os().nth(1).expect("expected a full Lean export");
    let x = Export::parse(fs::File::open(path)?, Limits::default())?;
    assert!(!x.is_delta() && x.is_settled() && x.externs().next().is_none());
    let mut info = json!({"count": x.consts.len()});
    for name in env::args().skip(2) {
        info[&name] = inspect(&x, &name);
    }
    println!("{info}");
    Ok(())
}
