//! Transfer a property and its model as bounded, explicit IPFS links.
use crate::{
    content::{Codec, cid, text, valid},
    error::Result,
    identity::{index, manifest, model_cid, predicate, root},
    invalid, ipfs,
    models::{self, MAX_EXPR, Model, Rule},
    need,
};
use std::collections::BTreeSet;

/// Reads one verified block of limited size.
pub type Get<'a> = &'a dyn Fn(&str, usize) -> Result<Vec<u8>>;

/// A block that comes with the program, so that nobody needs to fetch it: definitions of an installed model, or
/// the list of their links. The CIDs follow from the bytes, so this is the block with this CID or none, like a
/// block from anywhere else.
fn seed(key: &str, limit: usize) -> Option<Vec<u8>> {
    let found = models::installed().iter().find_map(|model| {
        let part = model.parts.iter().position(|part| part.cid == key);
        part.map(|at| model.blocks[at].clone()).or_else(|| (model_cid(model) == key).then(|| manifest(model)))
    });
    found.filter(|block| block.len() <= limit)
}

/// The model and the predicate that the block behind a property CID links.
fn links(raw: &[u8]) -> Result<(String, String)> {
    let model = raw.get(12..48).map(text).unwrap_or_default();
    let expression = raw.last_chunk::<36>().map(|link| text(link)).unwrap_or_default();
    need!(
        valid(&expression, Codec::Raw) && valid(&model, Codec::Dag) && raw == root(&model, &expression),
        "Invalid property. Expected links to a predicate and its model"
    );
    Ok((model, expression))
}

/// The blocks of the model behind this link. Accept only the canonical list of links.
fn blocks(get: Get, key: &str) -> Result<Vec<Vec<u8>>> {
    let get = |key: &str, limit: usize| seed(key, limit).map_or_else(|| get(key, limit), Ok);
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

/// Fetch a rule and its model. The CID covers both.
pub fn fetch(key: &str) -> Result<Rule> {
    read(&ipfs::get, key)
}

/// The rule behind a property CID, in the model that its block links. Nothing in the predicate chooses the model.
pub fn read(get: Get, key: &str) -> Result<Rule> {
    need!(valid(key, Codec::Dag), "Expected a DAG-CBOR property CID");
    let raw = get(key, 128)?;
    let (model, expression) = links(&raw)?;
    let data = get(&expression, MAX_EXPR)?;
    let rule = models::pin(data, blocks(get, &model)?)?;
    need!(predicate(&rule)? == raw, "Mismatched predicate or model");
    Ok(rule)
}

/// The rule of a saved copy without blocks. A copy keeps none of an installed model. raw is its property.cbor.
pub fn seeded(data: Vec<u8>, raw: &[u8]) -> Result<Rule> {
    let absent = |_: &str, _: usize| Err(invalid!("This copy lacks the Lean definitions that property.cbor links"));
    models::pin(data, blocks(&absent, &links(raw)?.0)?)
}

/// The decompressed export of the rule's model.
pub fn definitions(get: Get, key: &str) -> Result<Vec<u8>> {
    models::select(&read(get, key)?)?.definitions()
}

/// Pin every block of these models once, and then their lists of links.
pub fn publish_definitions(put: &dyn Fn(&[u8], Codec) -> Result<String>, required: &[&Model]) -> Result {
    let mut done = BTreeSet::new();
    for block in required.iter().flat_map(|model| &model.blocks) {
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
        // Every published rule of these two models links these CIDs. The program works them out from the blocks,
        // so only this test says what they have to be.
        let parts = |model: &Model| -> Vec<_> {
            model.parts.iter().map(|part| (part.name, part.cid.clone(), part.size)).collect()
        };
        let bytecode = ("model", "bafkreigpnpt3rknao5nsh7obvhy6hsylzg7lhi76cabfg5jefgfq7e5shm".to_string(), 371317);
        assert_eq!((models::bytecode().module, parts(models::bytecode())), ("Bytecode", vec![bytecode]));
        let exit = [
            ("model", "bafkreiexek4nvu2bhmmtgejgp2pdnz27m45fdb4kyw3dn2v7synqamjmee".to_string(), 1255301),
            ("tail", "bafkreiaoyqkyuc7udk4ud4qrsle4etnnigq73gnbd7yixwj6ibt3khgntm".to_string(), 42807),
        ];
        assert_eq!((models::exit().module, parts(models::exit())), ("ExitModel", exit.to_vec()));
        assert_eq!(model_cid(models::bytecode()), "bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu");
        assert_eq!(model_cid(models::exit()), "bafyreihkv6igf7gicjma6duva3h7ycv3cwecmy7w726xpn7ih5mxcstere");
    }

    #[test]
    fn the_program_brings_the_blocks_of_its_models() {
        for model in models::installed() {
            for (part, block) in model.parts.iter().zip(&model.blocks) {
                assert_eq!(seed(&part.cid, ipfs::MAX_BLOCK).as_ref(), Some(block));
                assert_eq!(cid(block, Codec::Raw), part.cid);
                assert_eq!(seed(&part.cid, block.len() - 1), None);
            }
            assert_eq!(seed(&model_cid(model), 256), Some(manifest(model)));
        }
        assert_eq!(seed(&cid(b"other", Codec::Raw), ipfs::MAX_BLOCK), None);
        // So a rule of such a model takes two blocks from the network, and one of another model takes all of them.
        let world = Fake::new();
        for (rule, fetched) in [(Rule::plain(TERM), 2), (Rule::plain(EXIT), 2), (own(), 5)] {
            let key = publish(&world, &rule);
            world.called("get");
            assert_eq!(read(&get(&world), &key).unwrap(), rule);
            assert_eq!(world.called("get"), fetched);
        }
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
    fn the_link_chooses_the_model() {
        // The same table with another link is another rule. No name in the table says which model it has. Lean
        // refuses the last one later, because Bytecode has no Exit.NoOutsiderWrites.
        for (term, linked) in
            [(TERM, models::bytecode()), (EXIT, models::exit()), (TERM, models::exit()), (EXIT, models::bytecode())]
        {
            let world = Fake::new();
            let expression = world.block(term, Codec::Raw);
            let key = world.block(&root(&model_cid(linked), &expression), Codec::Dag);
            let rule = read(&get(&world), &key).unwrap();
            assert_eq!((models::select(&rule).unwrap(), &rule[..]), (linked, term));
            assert_eq!(crate::identity::property_id(&rule).unwrap(), key);
            // build gives a table the first two links.
            assert_eq!(rule == Rule::plain(term), linked == models::select(&Rule::plain(term)).unwrap());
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
        let model = own();
        let model = model.own().unwrap();
        for bad in [models::deflate(b"z", 9), models::deflate(&vec![b'x'; 1_300_000], 9), b"no zlib".to_vec()] {
            let world = Fake::new();
            let key = publish(&world, &own());
            assert!(definitions(&get(&world), &key).is_ok());
            world.blocks.borrow_mut().insert(model.parts[0].cid.clone(), bad);
            assert!(read(&get(&world), &key).is_err());
            assert!(definitions(&get(&world), &key).is_err());
            world.blocks.borrow_mut().insert(model_cid(model), b"wrong".to_vec());
            assert_eq!(definitions(&get(&world), &key).unwrap_err().text, "Unknown kind of Lean definitions");
        }
        // The blocks of an installed model come with the program. A wrong copy elsewhere changes nothing.
        let world = Fake::new();
        let key = publish(&world, &Rule::plain(TERM));
        world.blocks.borrow_mut().insert(models::bytecode().parts[0].cid.clone(), b"no zlib".to_vec());
        world.blocks.borrow_mut().insert(model_cid(models::bytecode()), b"wrong".to_vec());
        assert_eq!(definitions(&get(&world), &key).unwrap().len(), 371317);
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
