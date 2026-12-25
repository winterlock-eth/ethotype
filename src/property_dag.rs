//! Transfer a property and its model as bounded, explicit IPFS links.
use crate::{
    content::{Codec, cid, text, valid},
    error::Result,
    identity::{index, large_index, library_cid, library_index, manifest, model_cid, predicate, root},
    invalid, ipfs,
    models::{self, Encoding, Library, MAX_EXPR, Model, Rule},
    need,
};
use std::{collections::BTreeSet, sync::Arc};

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

/// What the manifest of a library links: what it rests on, and its parts in order. None if the bytes are no
/// canonical manifest of that kind.
pub fn library(raw: &[u8]) -> Option<(String, Vec<String>)> {
    let base = raw.get(11..47).map(text)?;
    let count = usize::from(raw.get(53)?.wrapping_sub(0x80));
    if !(1..=models::MAX_PARTS).contains(&count) {
        return None;
    }
    let links = raw.get(54..).unwrap_or_default().chunks(41).take(count);
    let parts: Vec<_> = links.map(|link| link.get(5..).map(text).unwrap_or_default()).collect();
    let listed: Vec<_> = parts.iter().map(String::as_str).collect();
    let canonical = valid(&base, Codec::Dag)
        && parts.iter().all(|key| valid(key, Codec::Raw))
        && library_index(&base, &listed) == raw;
    canonical.then_some((base, parts))
}

/// The blocks that the manifest of a model of the first encoding links, in decompression order. None if the bytes
/// are no canonical manifest of that kind.
fn small(raw: &[u8]) -> Option<Vec<String>> {
    for names in models::NAMES {
        let mut start = 1;
        let mut parts = vec![];
        for name in names.iter().rev() {
            start += 1 + name.len() + 5;
            parts.insert(0, (*name, raw.get(start..start + 36).map(text).unwrap_or_default()));
            start += 36;
        }
        let listed: Vec<_> = parts.iter().map(|(name, key)| (*name, key.as_str())).collect();
        if listed.iter().all(|(_, key)| valid(key, Codec::Raw)) && index(&listed) == raw {
            return Some(parts.into_iter().map(|(_, key)| key).collect());
        }
    }
    None
}

/// Fetch the libraries that a proof names, from the model of its rule upwards. Each list of links must be the
/// canonical one and each part the block that it links, within the limits of a model in several parts. The
/// lowest library must rest on the model of this rule. `identity::chain` checks all of that again for the checker.
pub fn libraries(get: Get, named: &str, rule: &Rule) -> Result<Vec<Arc<Library>>> {
    let model = models::select(rule)?;
    need!(
        model.encoding == Encoding::V1,
        "This proof names a library. Only a rule on a model in several parts can have such a proof"
    );
    let model = model_cid(model);
    need!(named != model, "This proof names the model of its rule where it should name a library");
    let (mut key, mut found) = (named.to_string(), vec![]);
    while key != model {
        let most = models::MAX_LIBRARIES;
        need!(found.len() < most, "This proof needs more than {most} libraries, one on the other");
        let raw = get(&key, MAX_MANIFEST)?;
        let Some((base, parts)) = library(&raw) else {
            let subject = if found.is_empty() { "This proof names" } else { "A library of this proof rests on" };
            // A model for another Lean is not the model of this rule either.
            let reason = if !matches!(large(&raw), Ok(None)) {
                "a model that is not the model of this rule"
            } else if small(&raw).is_some() {
                "a model in one or two blocks. A library needs a model in several parts"
            } else {
                "which is neither a library nor a model in several parts"
            };
            return Err(invalid!("{subject} {key}, {reason}"));
        };
        let blocks = parts.iter().map(|key| get(key, ipfs::MAX_BLOCK)).collect::<Result<Vec<_>>>()?;
        let library = Library::new(&base, blocks)?;
        // Whoever brought the blocks: they are the ones that the list links, and the list is the one that was named.
        need!(library_cid(&library) == key, "The blocks of the library {key} are not the ones that it lists");
        found.insert(0, Arc::new(library));
        key = base;
    }
    Ok(found)
}

/// Bind the table to the model behind this link. Accept only the canonical list of links.
fn bind(get: Get, key: &str, data: Vec<u8>) -> Result<Rule> {
    let get = |key: &str, limit: usize| seed(key, limit).map_or_else(|| get(key, limit), Ok);
    let raw = get(key, MAX_MANIFEST)?;
    if let Some(parts) = large(&raw)? {
        let blocks = parts.iter().map(|key| get(key, ipfs::MAX_BLOCK)).collect::<Result<Vec<_>>>()?;
        return models::pin_large(data, blocks);
    }
    let parts = small(&raw).ok_or_else(|| invalid!("Unknown kind of Lean definitions"))?;
    let blocks = parts.iter().map(|key| get(key, ipfs::MAX_BLOCK)).collect::<Result<Vec<_>>>()?;
    models::pin(data, blocks)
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

    /// A published library with this text, on the model or library with this CID. Returns it with its own CID.
    fn shelve(world: &Fake, base: &str, text: &[u8]) -> (Arc<Library>, String) {
        let library = Library::new(base, models::cut(text).unwrap()).unwrap();
        for block in library.blocks() {
            world.block(block, Codec::Raw);
        }
        let key = world.block(&crate::identity::library_manifest(&library), Codec::Dag);
        (Arc::new(library), key)
    }

    fn lines(count: usize, word: &str) -> Vec<u8> {
        (0..count).flat_map(|i| format!("{word}{i:010}\n").into_bytes()).collect()
    }

    #[test]
    fn a_library_and_its_list() {
        let (rule, _) = large(1);
        let model = model_cid(rule.own().unwrap());
        for (count, parts) in [(1, 1), (200_000, 3), (16 * 87381, 16)] {
            let world = Fake::new();
            let (library, key) = shelve(&world, &model, &lines(count, "t"));
            // One list of links: what the library rests on, its parts in order, the encoding.
            let raw = crate::identity::library_manifest(&library);
            let links: Vec<u8> = library.parts().iter().flat_map(|part| crate::identity::link(&part.cid)).collect();
            let head =
                [&b"\xa3\x64base"[..], &crate::identity::link(&model), b"\x65parts", &[0x80 + parts as u8]].concat();
            assert_eq!(raw, [&head[..], &links, b"\x68encoding\x72pcc-ndjson-zlib-v1"].concat());
            assert_eq!((library.parts().len(), raw.len()), (parts, 82 + 41 * parts));
            assert!(raw.len() <= MAX_MANIFEST && super::large(&raw).unwrap().is_none());
            let listed: Vec<_> = library.parts().iter().map(|part| part.cid.clone()).collect();
            assert_eq!(super::library(&raw), Some((model.clone(), listed)));
            assert_eq!(library.text().unwrap(), lines(count, "t"));
            // A proof names the list. The list and the parts are fetched, and nothing of the model.
            world.called("get");
            assert_eq!(libraries(&get(&world), &key, &rule).unwrap(), std::slice::from_ref(&library));
            assert_eq!(world.called("get"), 1 + parts);
            let layers = crate::identity::chain(&rule, std::slice::from_ref(&library), &key).unwrap();
            assert_eq!((layers.len(), &layers[0].cid, &layers[0].library), (1, &key, &library));
            // A part that is cut off or changed is another block than the one that the list links.
            let part = &library.parts()[parts - 1].cid;
            let good = world.blocks.borrow()[part].clone();
            let flipped = [&good[..good.len() - 1], &[good[good.len() - 1] ^ 1]].concat();
            for bad in [&good[..good.len() - 1], &flipped, &models::deflate(b"other\n", 9)] {
                world.blocks.borrow_mut().insert(part.clone(), bad.to_vec());
                assert!(libraries(&get(&world), &key, &rule).is_err());
            }
            world.blocks.borrow_mut().remove(part);
            assert_eq!(libraries(&get(&world), &key, &rule).unwrap_err().kind, crate::error::Kind::Ipfs);
        }
    }

    #[test]
    fn only_the_canonical_list_of_a_library() {
        let (rule, _) = large(1);
        let model = model_cid(rule.own().unwrap());
        let world = Fake::new();
        let (library, _) = shelve(&world, &model, &lines(200_000, "t"));
        let parts: Vec<_> = library.parts().iter().map(|part| part.cid.as_str()).collect();
        let good = library_index(&model, &parts);
        assert!(super::library(&good).is_some());
        let links = &good[54..good.len() - 28];
        let (base, list, encoding) = (&good[1..47], &good[47..good.len() - 28], &good[good.len() - 28..]);
        let cases: Vec<Vec<u8>> = vec![
            // The keys in another order.
            [b"\xa3", encoding, base, list].concat(),
            [b"\xa3", list, base, encoding].concat(),
            // The length of the list in two bytes, and a list without an end.
            [b"\xa3", base, &b"\x65parts\x98\x03"[..], links, encoding].concat(),
            [b"\xa3", base, &b"\x65parts\x9f"[..], links, b"\xff", encoding].concat(),
            // More or less than it says.
            [&good[..], b"\0"].concat(),
            good[..good.len() - 1].to_vec(),
            [b"\xa4", base, list, encoding, &b"\x61x\x61y"[..]].concat(),
            [b"\xa4", base, &b"\x64lean\x664.36.0"[..], list, encoding].concat(),
            [b"\xa3", base, &b"\x65parts\x83"[..], &links[..82], encoding].concat(),
            [b"\xa2", base, list].concat(),
            // No parts, too many parts, and a part that is no raw block.
            [b"\xa3", base, &b"\x65parts\x80"[..], encoding].concat(),
            library_index(&model, &[parts[0]; 17]),
            library_index(&model, &[&model]),
            // It rests on something that no DAG-CBOR CID names.
            library_index(parts[0], &parts),
            // Another encoding than the one of a model in several parts.
            [&good[..good.len() - 1], b"0"].concat(),
            [&good[..good.len() - 1], b"2"].concat(),
            // The list of a model.
            manifest(rule.own().unwrap()),
            vec![],
        ];
        for bad in cases {
            assert_eq!(super::library(&bad), None, "{}", hex(&bad));
            let key = world.block(&bad, Codec::Dag);
            let error = libraries(&get(&world), &key, &rule).unwrap_err().text;
            let model = bad == manifest(rule.own().unwrap());
            assert_eq!(error.contains("which is neither a library nor a model in several parts"), !model, "{error}");
        }
    }

    #[test]
    fn libraries_lead_to_the_model_of_the_rule() {
        let (world, (rule, _), (other, _)) = (Fake::new(), large(1), large(2));
        let (model, foreign) = (model_cid(rule.own().unwrap()), model_cid(other.own().unwrap()));
        publish(&world, &rule);
        publish(&world, &other);
        // Four libraries, one on the other, are the most.
        let (mut below, mut all, mut keys) = (model.clone(), vec![], vec![]);
        for i in 0..=models::MAX_LIBRARIES {
            let (library, key) = shelve(&world, &below, &lines(1, &format!("layer{i}")));
            (below, _) = (key.clone(), all.push(library));
            keys.push(key);
        }
        for count in 1..=models::MAX_LIBRARIES {
            let found = libraries(&get(&world), &keys[count - 1], &rule).unwrap();
            assert_eq!(found, all[..count]);
            let layers = crate::identity::chain(&rule, &found, &keys[count - 1]).unwrap();
            assert_eq!(
                layers.iter().map(|layer| &layer.cid).collect::<Vec<_>>(),
                keys[..count].iter().collect::<Vec<_>>()
            );
        }
        let error = libraries(&get(&world), &keys[4], &rule).unwrap_err().text;
        assert_eq!(error, "This proof needs more than 4 libraries, one on the other");
        // The checker takes only the libraries that the proof names, in their order, on the model of its rule.
        let chain = |rule: &Rule, libraries: &[Arc<Library>], named: &str| {
            crate::identity::chain(rule, libraries, named).map(|layers| layers.len()).map_err(|err| err.text)
        };
        assert_eq!(chain(&rule, &all[..2], &keys[1]), Ok(2));
        assert_eq!(chain(&rule, &all, &keys[4]).unwrap_err(), "This proof needs 5 libraries. 4 is the most");
        assert!(chain(&rule, &[], &keys[0]).unwrap_err().ends_with("which is missing"));
        assert!(chain(&rule, &all[..2], &keys[0]).unwrap_err().contains("came with it"));
        assert!(chain(&rule, &all[..1], &keys[1]).unwrap_err().contains("came with it"));
        assert!(chain(&rule, &all[1..2], &keys[1]).unwrap_err().contains("The model of this rule is"));
        let swapped = [all[1].clone(), all[0].clone()];
        assert!(chain(&rule, &swapped, &keys[1]).unwrap_err().contains("The model of this rule is"));
        let twice = [all[0].clone(), all[0].clone()];
        assert!(chain(&rule, &twice, &keys[0]).unwrap_err().contains("The library below it is"));
        // Other parts under the same name are another library.
        let changed = Arc::new(Library::new(&model, models::cut(b"other\n").unwrap()).unwrap());
        assert!(chain(&rule, &[changed], &keys[0]).unwrap_err().contains("came with it"));
        // A library of another model, and one that rests on such a library.
        let (low, first) = shelve(&world, &foreign, &lines(1, "low"));
        let (high, second) = shelve(&world, &first, &lines(1, "high"));
        for key in [&first, &second] {
            let error = libraries(&get(&world), key, &rule).unwrap_err().text;
            let expected =
                format!("A library of this proof rests on {foreign}, a model that is not the model of this rule");
            assert_eq!(error, expected);
            assert_eq!(libraries(&get(&world), key, &other).unwrap().len(), if key == &first { 1 } else { 2 });
        }
        assert!(chain(&rule, &[low.clone(), high.clone()], &second).unwrap_err().contains("The model of this rule is"));
        assert_eq!(chain(&other, &[low, high], &second), Ok(2));
        // A proof that names a model.
        let error = libraries(&get(&world), &model, &rule).unwrap_err().text;
        assert_eq!(error, "This proof names the model of its rule where it should name a library");
        let error = libraries(&get(&world), &foreign, &rule).unwrap_err().text;
        assert_eq!(error, format!("This proof names {foreign}, a model that is not the model of this rule"));
        // A model for another Lean is not the model of this rule either.
        let parts = listed(rule.own().unwrap());
        let older = world.block(&large_index("4.35.0", &parts), Codec::Dag);
        let (_, key) = shelve(&world, &older, &lines(1, "old"));
        assert!(
            libraries(&get(&world), &key, &rule)
                .unwrap_err()
                .text
                .ends_with("a model that is not the model of this rule")
        );
    }

    #[test]
    fn a_library_needs_a_model_in_several_parts() {
        let (world, (rule, _)) = (Fake::new(), large(1));
        // The rule itself, a model in one or two blocks and anything else are nothing to rest on.
        let property = publish(&world, &rule);
        let small = world.block(&manifest(own().own().unwrap()), Codec::Dag);
        let installed = world.block(&manifest(models::bytecode()), Codec::Dag);
        let nothing = world.block(b"other", Codec::Dag);
        for (base, reason) in [
            (&property, "which is neither a library nor a model in several parts"),
            (&nothing, "which is neither a library nor a model in several parts"),
            (&small, "a model in one or two blocks. A library needs a model in several parts"),
            (&installed, "a model in one or two blocks. A library needs a model in several parts"),
        ] {
            let (_, key) = shelve(&world, base, &lines(1, "t"));
            let error = libraries(&get(&world), &key, &rule).unwrap_err().text;
            assert_eq!(error, format!("A library of this proof rests on {base}, {reason}"));
        }
        // A rule on such a model has no proof with a library, whatever the library rests on.
        for rule in [Rule::plain(TERM), Rule::plain(EXIT), own()] {
            let base = model_cid(models::select(&rule).unwrap());
            let (library, key) = shelve(&world, &base, &lines(1, "t"));
            world.called("get");
            let reason = "This proof names a library. Only a rule on a model in several parts can have such a proof";
            assert_eq!(libraries(&get(&world), &key, &rule).unwrap_err().text, reason);
            assert_eq!(world.called("get"), 0);
            assert_eq!(crate::identity::chain(&rule, &[library], &key).unwrap_err().text, reason);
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
