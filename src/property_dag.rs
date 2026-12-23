//! Transfer a property and its model as bounded, explicit IPFS links.
use crate::{
    content::{Codec, cid, text, valid},
    error::Result,
    identity::{index, manifest, model_cid, predicate, root},
    invalid, ipfs, lean_source,
    models::{self, MAX_EXPR, Model, Rule},
    need,
};
use std::collections::BTreeSet;

/// Reads one verified block of limited size.
pub type Get<'a> = &'a dyn Fn(&str, usize) -> Result<Vec<u8>>;

/// The compressed blocks of a model, in decompression order. Those of the installed ones are part of this program.
pub fn blocks(model: &Model) -> Vec<&[u8]> {
    match model.module {
        "Bytecode" => vec![lean_source!("bytecode/model.zlib")],
        "ExitModel" => vec![lean_source!("exit/model.zlib"), lean_source!("exit/tail.zlib")],
        _ => model.blocks.iter().map(Vec::as_slice).collect(),
    }
}

/// Fetch the blocks of a model that is not installed. Accept only the canonical list of links.
fn foreign(get: Get, key: &str) -> Result<Vec<Vec<u8>>> {
    let raw = get(key, 256)?;
    for names in models::NAMES {
        let mut start = 1;
        let mut parts = vec![];
        for name in names.iter().rev() {
            start += 1 + name.len() + 5;
            parts.insert(0, (*name, raw.get(start..start + 36).map(text).unwrap_or_default()));
            start += 36;
        }
        let parts: Vec<_> = parts.iter().map(|(name, key)| (*name, key.as_str())).collect();
        if parts.iter().all(|(_, key)| valid(key, Codec::Raw)) && index(&parts) == raw {
            return parts.iter().map(|(_, key)| get(key, ipfs::MAX_BLOCK)).collect();
        }
    }
    Err(invalid!("Unknown kind of Lean definitions"))
}

/// Fetch a rule and, if it brings one, its model. The CID covers both.
pub fn fetch(key: &str) -> Result<Rule> {
    read(&ipfs::get, key)
}

pub fn read(get: Get, key: &str) -> Result<Rule> {
    need!(valid(key, Codec::Dag), "Expected a DAG-CBOR property CID");
    let raw = get(key, 128)?;
    let model = raw.get(12..48).map(text).unwrap_or_default();
    let expression = raw.last_chunk::<36>().map(|link| text(link)).unwrap_or_default();
    need!(
        valid(&expression, Codec::Raw) && valid(&model, Codec::Dag) && raw == root(&model, &expression),
        "Invalid property. Expected links to a predicate and its model"
    );
    let data = get(&expression, MAX_EXPR)?;
    let rule = if models::installed().iter().any(|known| model_cid(known) == model) {
        Rule::plain(data)
    } else {
        models::pin(data, foreign(get, &model)?)?
    };
    need!(predicate(&rule)? == raw, "Mismatched predicate or model");
    Ok(rule)
}

/// The decompressed export of the rule's model.
pub fn definitions(get: Get, key: &str) -> Result<Vec<u8>> {
    let model = models::select(&read(get, key)?)?;
    if !model.blocks.is_empty() {
        return model.definitions();
    }
    let manifest = manifest(&model);
    need!(get(&model_cid(&model), manifest.len())? == manifest, "Incorrect definitions manifest");
    let mut export = vec![];
    for part in &model.parts {
        let data = models::unpack(&get(&part.cid, ipfs::MAX_BLOCK)?, part.size)?;
        need!(data.len() == part.size, "Invalid Lean export chunk");
        export.extend(data);
    }
    Ok(export)
}

/// Pin every block of these models once, and then their lists of links.
pub fn publish_definitions(put: &dyn Fn(&[u8], Codec) -> Result<String>, required: &[Model]) -> Result {
    let mut done = BTreeSet::new();
    for block in required.iter().flat_map(blocks) {
        if done.insert(cid(block, Codec::Raw)) {
            put(block, Codec::Raw)?;
        }
    }
    for model in required {
        put(&manifest(model), Codec::Dag)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::hex, content::sha256, world::World, world::fake::Fake};

    const TERM: &[u8] = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n";
    const EXIT: &[u8] = b"predicate-v1\nc Exit.NoOutsiderWrites\n";

    fn own() -> Rule {
        models::pin(TERM, vec![models::deflate(b"{}\n", 9), models::deflate(b"[]\n", 6)]).unwrap()
    }

    fn get(world: &Fake) -> impl Fn(&str, usize) -> Result<Vec<u8>> {
        |key, limit| world.get(key, limit)
    }

    /// A published rule with all its definitions.
    fn publish(world: &Fake, rule: &Rule) -> String {
        publish_definitions(&|data, codec| world.put(data, codec), &[models::select(rule).unwrap()]).unwrap();
        world.publish(rule)
    }

    #[test]
    fn installed_blocks_are_the_pinned_ones() {
        for model in models::installed() {
            let cids: Vec<_> = blocks(&model).iter().map(|block| cid(block, Codec::Raw)).collect();
            assert_eq!(cids, model.parts.iter().map(|part| part.cid.clone()).collect::<Vec<_>>());
        }
        let exit = "bafyreihkv6igf7gicjma6duva3h7ycv3cwecmy7w726xpn7ih5mxcstere";
        assert_eq!(model_cid(&models::exit()), exit);
    }

    #[test]
    fn roundtrip() {
        for (rule, digest) in [
            (Rule::plain(TERM), "4ae97b0887e1cc18af7a5f758980edc30b1e1f89ce060814e51b14b8a306ab06"),
            (Rule::plain(EXIT), "03c35fba35f614bad68add6545f51c737c97a1f8e1ee8b9a41750792d6867ca6"),
            (own(), "OWN"),
        ] {
            let world = Fake::new();
            let key = publish(&world, &rule);
            let found = read(&get(&world), &key).unwrap();
            assert_eq!((&found, found.own()), (&rule, rule.own()));
            let export = definitions(&get(&world), &key).unwrap();
            if digest == "OWN" {
                assert_eq!(export, b"{}\n[]\n");
            } else {
                assert_eq!(hex(&sha256(&export)), digest);
            }
        }
    }

    #[test]
    fn property_identity() {
        let world = Fake::new();
        let raw = predicate(&Rule::plain(TERM)).unwrap();
        assert_eq!(raw.len(), 99);
        assert!(read(&get(&world), &world.block(&raw, Codec::Raw)).is_err());
        assert_eq!(world.called("get"), 0);
        // Original 48-hour root, kept as a rejection fixture only.
        let legacy = "a365636c61696d6b457869742e506f6c696379677365636f6e64731a0002a300\
                      6b646566696e6974696f6e73d82a58250001711220eaaf9062fcc812580f0e95\
                      06cffc0abb15882663f6febd77b7e83f59714a6489";
        let legacy = crate::content::unhex(legacy.as_bytes()).unwrap();
        assert!(read(&get(&world), &world.block(&legacy, Codec::Dag)).is_err());
        assert_eq!(world.called("get"), 1);
        let long = [&raw[..], b"x"].concat();
        assert!(read(&get(&world), &world.block(&long, Codec::Dag)).is_err());
    }

    #[test]
    fn model_is_bound_to_the_expression() {
        for (term, wrong) in [(TERM, models::exit()), (EXIT, models::bytecode())] {
            let world = Fake::new();
            let expression = world.block(term, Codec::Raw);
            let forged = world.block(&root(&model_cid(&wrong), &expression), Codec::Dag);
            assert!(read(&get(&world), &forged).is_err());
        }
        // Links to something that is no list of definitions.
        let world = Fake::new();
        publish(&world, &own());
        let expression = world.block(TERM, Codec::Raw);
        for model in [&b"other"[..], &manifest(own().own().unwrap())[..80], &[0xa2; 200]] {
            let forged = world.block(&root(&world.block(model, Codec::Dag), &expression), Codec::Dag);
            assert_eq!(read(&get(&world), &forged).unwrap_err().text, "Unknown kind of Lean definitions");
        }
    }

    #[test]
    fn corrupt_definitions() {
        let model = models::bytecode();
        let part = &model.parts[0].cid;
        for bad in [models::deflate(b"z", 9), models::deflate(&vec![b'x'; 1_300_000], 9), b"no zlib".to_vec()] {
            let world = Fake::new();
            let key = publish(&world, &Rule::plain(TERM));
            assert!(definitions(&get(&world), &key).is_ok());
            world.blocks.borrow_mut().insert(part.clone(), bad);
            assert!(definitions(&get(&world), &key).is_err());
            world.blocks.borrow_mut().insert(model_cid(&model), b"wrong".to_vec());
            assert_eq!(definitions(&get(&world), &key).unwrap_err().text, "Incorrect definitions manifest");
        }
    }

    #[test]
    fn shared_blocks_are_pinned_once() {
        let world = Fake::new();
        let put = |data: &[u8], codec| world.put(data, codec);
        publish_definitions(&put, &[models::exit(), models::exit()]).unwrap();
        assert_eq!(world.called("put"), models::exit().parts.len() + 2);
        publish_definitions(&put, &[]).unwrap();
        assert_eq!(world.called("put"), 0);
    }
}
