//! Transfer a property and its model as bounded, explicit IPFS links.
use crate::{
    content::{Codec, cid, text, valid},
    error::Result,
    identity::{index, large_index, manifest, model_cid, predicate, root},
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

/// The largest list of links: sixteen parts and the name of a Lean.
pub const MAX_MANIFEST: usize = 1024;

/// The parts that the manifest of a model in several parts lists, in order. None if the bytes are no canonical
/// manifest of that kind. Such a model means something only on the Lean that it names, so another Lean than
/// ours is refused here, before anything is fetched or checked.
pub fn large(raw: &[u8]) -> Result<Option<Vec<String>>> {
    let version = raw.get(6).and_then(|head| raw.get(7..7 + usize::from(head.wrapping_sub(0x60)))).unwrap_or_default();
    let count = raw.get(13 + version.len()).map_or(0, |head| usize::from(head.wrapping_sub(0x80)));
    let plain = |c: &u8| c.is_ascii_digit() || c.is_ascii_lowercase() || b".-".contains(c);
    if !(1..24).contains(&version.len()) || !version.iter().all(plain) || !(1..=models::MAX_PARTS).contains(&count) {
        return Ok(None);
    }
    let links = raw.get(14 + version.len()..).unwrap_or_default().chunks(41).take(count);
    let parts: Vec<_> = links.map(|link| link.get(5..).map(text).unwrap_or_default()).collect();
    let version = String::from_utf8_lossy(version);
    let listed: Vec<_> = parts.iter().map(String::as_str).collect();
    if !parts.iter().all(|key| valid(key, Codec::Raw)) || large_index(&version, &listed) != raw {
        return Ok(None);
    }
    let ours = models::LEAN;
    need!(
        version == ours,
        "These Lean definitions need Lean {version}. This version of ethotype checks with Lean {ours}"
    );
    Ok(Some(parts))
}

/// Bind the table to the model behind this link. Accept only the canonical list of links.
fn bind(get: Get, key: &str, data: Vec<u8>) -> Result<Rule> {
    let get = |key: &str, limit: usize| seed(key, limit).map_or_else(|| get(key, limit), Ok);
    let raw = get(key, MAX_MANIFEST)?;
    if let Some(parts) = large(&raw)? {
        let blocks = parts.iter().map(|key| get(key, ipfs::MAX_BLOCK)).collect::<Result<Vec<_>>>()?;
        return models::pin_large(data, blocks);
    }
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
            let blocks = parts.iter().map(|(_, key)| get(key, ipfs::MAX_BLOCK)).collect::<Result<Vec<_>>>()?;
            return models::pin(data, blocks);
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
    let rule = bind(get, &model, data)?;
    need!(predicate(&rule)? == raw, "Mismatched predicate or model");
    Ok(rule)
}

/// The rule of a saved copy without blocks. A copy keeps none of an installed model. raw is its property.cbor.
pub fn seeded(data: Vec<u8>, raw: &[u8]) -> Result<Rule> {
    let absent = |_: &str, _: usize| Err(invalid!("This copy lacks the Lean definitions that property.cbor links"));
    bind(&absent, &links(raw)?.0, data)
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

    /// A rule on a model in several parts, and the text of that model.
    fn large(lines: usize) -> (Rule, Vec<u8>) {
        let text: Vec<u8> = (0..lines).flat_map(|i| format!("{i:011}\n").into_bytes()).collect();
        (models::pin_large(TERM, models::cut(&text).unwrap()).unwrap(), text)
    }

    fn listed(model: &Model) -> Vec<&str> {
        model.parts.iter().map(|part| part.cid.as_str()).collect()
    }

    #[test]
    fn a_model_in_several_parts() {
        for (lines, parts) in [(1, 1), (200_000, 3), (16 * 87381, 16)] {
            let (world, (rule, text)) = (Fake::new(), large(lines));
            let model = rule.own().unwrap();
            // One list of links for these parts: the Lean, the parts in order, the encoding.
            let links: Vec<u8> = model.parts.iter().flat_map(|part| crate::identity::link(&part.cid)).collect();
            let head = [&b"\xa3\x64lean\x664.36.0\x65parts"[..], &[0x80 + parts as u8]].concat();
            assert_eq!(manifest(model), [&head[..], &links, b"\x68encoding\x72pcc-ndjson-zlib-v1"].concat());
            assert_eq!((model.parts.len(), manifest(model).len()), (parts, 48 + 41 * parts));
            assert!(manifest(model).len() <= MAX_MANIFEST);
            let key = publish(&world, &rule);
            world.called("get");
            let found = read(&get(&world), &key).unwrap();
            assert_eq!((&found, found.own()), (&rule, rule.own()));
            assert_eq!(world.called("get"), 3 + parts);
            assert_eq!(definitions(&get(&world), &key).unwrap(), text);
            // A part that is cut off or changed is another block than the one that the list links.
            let part = &model.parts[parts - 1].cid;
            let good = world.blocks.borrow()[part].clone();
            let flipped = [&good[..good.len() - 1], &[good[good.len() - 1] ^ 1]].concat();
            for bad in [&good[..good.len() - 1], &flipped, &models::deflate(b"other\n", 9)] {
                world.blocks.borrow_mut().insert(part.clone(), bad.to_vec());
                assert!(read(&get(&world), &key).is_err());
            }
        }
    }

    #[test]
    fn the_order_of_the_parts_is_part_of_the_cid() {
        let (world, (rule, text)) = (Fake::new(), large(200_000));
        let model = rule.own().unwrap();
        publish(&world, &rule);
        let expression = world.block(TERM, Codec::Raw);
        let parts = listed(model);
        let swapped = large_index(models::LEAN, &[parts[1], parts[0], parts[2]]);
        assert_ne!(cid(&swapped, Codec::Dag), model_cid(model));
        let key = world.block(&root(&world.block(&swapped, Codec::Dag), &expression), Codec::Dag);
        let other = read(&get(&world), &key).unwrap();
        assert_ne!(other, rule);
        let size = model.parts[0].size;
        assert_eq!(
            other.own().unwrap().definitions().unwrap(),
            [&text[size..2 * size], &text[..size], &text[2 * size..]].concat()
        );
        // Parts of other sizes in another order are not cut like a model.
        let moved = large_index(models::LEAN, &[parts[0], parts[2], parts[1]]);
        let key = world.block(&root(&world.block(&moved, Codec::Dag), &expression), Codec::Dag);
        assert!(read(&get(&world), &key).unwrap_err().text.contains("not cut into their parts"));
    }

    #[test]
    fn only_the_canonical_list_of_parts() {
        let (rule, _) = large(200_000);
        let model = rule.own().unwrap();
        let parts = listed(model);
        let good = manifest(model);
        assert_eq!(super::large(&good).unwrap().unwrap(), parts);
        let links = &good[14 + models::LEAN.len()..good.len() - 28];
        let (lean, list, encoding) = (&good[1..13], &good[13..good.len() - 28], &good[good.len() - 28..]);
        let cases: Vec<Vec<u8>> = vec![
            // The keys in another order.
            [b"\xa3", encoding, lean, list].concat(),
            [b"\xa3", list, lean, encoding].concat(),
            // The length of the list in two bytes, and a list without an end.
            [b"\xa3", lean, &b"\x65parts\x98\x03"[..], links, encoding].concat(),
            [b"\xa3", lean, &b"\x65parts\x9f"[..], links, b"\xff", encoding].concat(),
            // More or less than it says.
            [&good[..], b"\0"].concat(),
            good[..good.len() - 1].to_vec(),
            [b"\xa4", lean, list, encoding, &b"\x61x\x61y"[..]].concat(),
            [b"\xa3", lean, &b"\x65parts\x83"[..], &links[..82], encoding].concat(),
            // No parts, too many parts, and a part that is no raw block.
            [b"\xa3", lean, &b"\x65parts\x80"[..], encoding].concat(),
            large_index(models::LEAN, &[parts[0]; 17]),
            large_index(models::LEAN, &[&model_cid(model)]),
            // The first encoding has no such list, and nothing else is known.
            [&good[..good.len() - 1], b"0"].concat(),
            [&good[..good.len() - 1], b"2"].concat(),
            // A Lean that is no version.
            large_index("", &parts),
            large_index("4.36.0 ", &parts),
            large_index("V4.36.0", &parts),
            large_index("4.36.0-rc1-and-much-more", &parts),
        ];
        for bad in cases {
            assert_eq!(super::large(&bad).unwrap(), None, "{}", hex(&bad));
            let world = Fake::new();
            publish(&world, &rule);
            let key = world.block(&root(&world.block(&bad, Codec::Dag), &world.block(TERM, Codec::Raw)), Codec::Dag);
            assert_eq!(read(&get(&world), &key).unwrap_err().text, "Unknown kind of Lean definitions");
        }
        assert!(super::large(&manifest(models::exit())).unwrap().is_none());
    }

    #[test]
    fn another_lean_is_refused_by_name() {
        let (rule, _) = large(1);
        let parts = listed(rule.own().unwrap());
        for version in ["4.35.0", "4.36.1", "4.37.0-rc1", "5"] {
            let world = Fake::new();
            publish(&world, &rule);
            let other = large_index(version, &parts);
            let key = world.block(&root(&world.block(&other, Codec::Dag), &world.block(TERM, Codec::Raw)), Codec::Dag);
            world.called("get");
            let error = read(&get(&world), &key).unwrap_err();
            let text =
                format!("These Lean definitions need Lean {version}. This version of ethotype checks with Lean 4.36.0");
            assert_eq!((error.kind, error.text), (crate::error::Kind::Invalid, text));
            // Nothing of such a model is fetched.
            assert_eq!(world.called("get"), 3);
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
