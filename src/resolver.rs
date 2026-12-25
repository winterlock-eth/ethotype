//! Collect snapshot inputs and discover candidate proof sets. Only the offline verifier decides.
use crate::{
    composition,
    content::{hex, sha256},
    error::{Error, Kind, Result},
    ethereum::Snapshot,
    inputs::{self, Wallet},
    invalid, ipfs,
    models::{Library, Rule},
    need, property_dag,
    uint::U256,
    verifier::{Claim, MAX_BATCH},
    world::World,
};
use std::{
    collections::{BTreeMap, HashMap},
    rc::Rc,
    sync::Arc,
};

const MAX_OFFERS: usize = 4;
const MAX_STEPS: usize = 256;
pub const MAX_REPLAYS: usize = 4;

/// A proof that the user has chosen.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proof {
    Cid(String),
    /// The bytes of a local file.
    Block(Vec<u8>),
}

/// Receives one item after the other and returns false to stop. Nothing is fetched ahead.
type Visit<'a, T> = &'a mut dyn FnMut(T) -> Result<bool>;

/// Published proof blocks for one property and runtime, or only the chosen one.
fn offers(world: &dyn World, prop: &str, code: &[u8], chosen: Option<&str>, visit: Visit<Vec<u8>>) -> Result {
    if let Some(key) = chosen {
        let block = world.get(key, ipfs::MAX_BLOCK);
        visit(block.map_err(|err| Error::new(err.kind, format!("Fetching proof {key} failed. {err}")))?)?;
        return Ok(());
    }
    world.discover(prop, &hex(&sha256(code)), &mut |key| match world.get(&key, ipfs::MAX_BLOCK) {
        Ok(block) => visit(block),
        Err(_) => Ok(true),
    })
}

/// The libraries that the proof in this block names, from the model of the rule upwards. Their blocks are fetched
/// like those of a model. A proof-v2 names none. Only the proof that answers the question can name one: a premise
/// cannot, and a rule with code:SLOT inputs has a linked proof.
fn libraries(world: &dyn World, rule: &Rule, block: &[u8], premise: bool) -> Result<Vec<Arc<Library>>> {
    // The verifier refuses a block that is no proof.
    let Ok(raw) = composition::unpack(block) else { return Ok(vec![]) };
    let Some(named) = composition::library(&raw)? else { return Ok(vec![]) };
    let (paths, _) = inputs::split(&inputs::names(rule)?);
    need!(
        !premise && paths.is_empty(),
        "A proof that names a library cannot be a premise or answer a rule with code:SLOT inputs yet"
    );
    property_dag::libraries(&|key, limit| world.get(key, limit), &named, rule)
}

/// The claim that this block proves the rule for one contract, with the libraries that the proof names.
pub fn claim(world: &dyn World, rule: &Rule, block: Vec<u8>) -> Result<Claim> {
    let libraries = libraries(world, rule, &block, false)?;
    Ok(Claim { positions: vec![0], rule: rule.clone(), proof: block, libraries })
}

/// Compressed proofs that many facts can share.
type Blocks = Rc<Vec<Vec<u8>>>;
/// A fact is identified by its property and ordered positions in the wallet's observations.
type Fact = (String, Vec<usize>);
/// Claims with their facts, children before parents.
type Plan = Vec<(Fact, Claim)>;
type Extend<'a> = &'a mut dyn FnMut(&mut Search, Plan) -> Result<bool>;

struct Search<'a> {
    world: &'a dyn World,
    target: Fact,
    codes: &'a [Vec<u8>],
    rules: BTreeMap<String, Rule>,
    /// Published proofs by property and code.
    cache: HashMap<(String, Vec<u8>), Blocks>,
    steps: usize,
    /// Whether the user has chosen the proof that answers the question. Then they learn why its library fails.
    chosen: bool,
}

impl Search<'_> {
    fn dependencies(&mut self, fact: &Fact, block: &[u8]) -> Result<Vec<Fact>> {
        let (prop, positions) = fact;
        let code = &self.codes[positions[0]];
        let raw = composition::unpack(block)?;
        let (paths, _) = inputs::split(&inputs::names(&self.rules[prop])?);
        let alone = if *fact == self.target {
            !raw.starts_with(b"proof-v2 LINK ")
        } else {
            raw.starts_with(format!("{}\n", composition::header(code, "PASS")).as_bytes())
        };
        if paths.is_empty() && alone {
            return Ok(vec![]);
        }
        let mut found = vec![];
        for (local, child) in composition::premises(&raw, code)? {
            if !self.rules.contains_key(&child) {
                self.rules.insert(child.clone(), self.world.rule(&child)?);
            }
            let selected = composition::subjects(&paths, positions, &local, &self.rules[&child])?;
            found.push((child, selected));
        }
        Ok(found)
    }

    /// Up to four published blocks for a premise. Many facts can share them.
    fn published(&mut self, prop: &str, code: &[u8]) -> Result<Blocks> {
        let key = (prop.to_string(), code.to_vec());
        if let Some(blocks) = self.cache.get(&key) {
            return Ok(blocks.clone());
        }
        let mut blocks = vec![];
        offers(self.world, prop, code, None, &mut |block| {
            blocks.push(block);
            Ok(blocks.len() < MAX_OFFERS)
        })?;
        Ok(self.cache.entry(key).or_insert(Rc::new(blocks)).clone())
    }

    /// Visit plans with children before parents. Backtrack on bad providers within a work budget.
    fn plans(&mut self, fact: &Fact, active: &[Fact], plan: Plan, visit: Extend) -> Result<bool> {
        if plan.iter().any(|(known, _)| known == fact) {
            return visit(self, plan);
        }
        if active.contains(fact) || active.len() + plan.len() >= composition::MAX_NODES || self.steps >= MAX_STEPS {
            return Ok(true);
        }
        let code = &self.codes[fact.1[0]];
        for block in self.published(&fact.0, code)?.iter() {
            if !self.offer(fact, active, &plan, block, visit)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// All plans that end with this block.
    fn offer(&mut self, fact: &Fact, active: &[Fact], plan: &Plan, block: &[u8], visit: Extend) -> Result<bool> {
        if self.steps >= MAX_STEPS {
            return Ok(true);
        }
        self.steps += 1;
        let top = *fact == self.target;
        let libraries = match libraries(self.world, &self.rules[&fact.0], block, !top) {
            Ok(libraries) => libraries,
            Err(err) if self.chosen && top => return Err(err),
            Err(_) => return Ok(true),
        };
        let Ok(needed) = self.dependencies(fact, block) else { return Ok(true) };
        let active = [active, std::slice::from_ref(fact)].concat();
        self.extend(&needed, &active, plan.clone(), &mut |search, mut extended| {
            let (positions, rule) = (fact.1.clone(), search.rules[&fact.0].clone());
            let claim = Claim { positions, rule, proof: block.to_vec(), libraries: libraries.clone() };
            extended.push((fact.clone(), claim));
            visit(search, extended)
        })
    }

    fn extend(&mut self, needed: &[Fact], active: &[Fact], plan: Plan, visit: Extend) -> Result<bool> {
        match needed {
            [] => visit(self, plan),
            [first, rest @ ..] => self
                .plans(first, active, plan, &mut |search, extended| search.extend(rest, active, extended, &mut *visit)),
        }
    }
}

/// Visit complete, untrusted candidates. The wallet can replay these after disconnecting.
pub fn resolve(
    world: &dyn World,
    prop: &str,
    rule: &Rule,
    codes: &[Vec<u8>],
    proof: Option<&Proof>,
    visit: Visit<Vec<Claim>>,
) -> Result {
    let chosen = match proof {
        // A local proof has no premises, so none is looked up. A library that it names is fetched like a model.
        Some(Proof::Block(block)) => return visit(vec![claim(world, rule, block.clone())?]).map(|_| ()),
        Some(Proof::Cid(key)) => Some(key.as_str()),
        None => None,
    };
    let (paths, _) = inputs::split(&inputs::names(rule)?);
    let target = (prop.to_string(), (0..codes.len()).collect());
    let mut search = Search {
        world,
        target: target.clone(),
        codes,
        rules: BTreeMap::from([(prop.to_string(), rule.clone())]),
        cache: HashMap::new(),
        steps: 0,
        chosen: chosen.is_some(),
    };
    let (mut tried, mut replays, mut stopped) = (0, 0, None);
    let result = offers(world, prop, &codes[0], chosen, &mut |block| {
        tried += 1;
        let more = search.offer(&target, &[], &vec![], &block, &mut |_, plan| {
            if plan.len() > 1 {
                if replays == MAX_REPLAYS {
                    return Ok(true);
                }
                replays += 1;
            }
            // An error of the receiver is no failed search. Keep it apart.
            let more = visit(plan.into_iter().map(|(_, claim)| claim).collect()).unwrap_or_else(|err| {
                stopped = Some(err);
                false
            });
            Ok(more && (paths.is_empty() || replays < MAX_REPLAYS))
        })?;
        Ok(more && search.steps < MAX_STEPS && (paths.is_empty() || tried < MAX_OFFERS))
    });
    match (stopped, result) {
        (Some(err), _) => Err(err),
        (None, Err(err)) if err.kind == Kind::Ipfs && proof.is_none() => {
            Err(Error::new(Kind::Ipfs, format!("IPFS proof discovery failed. Retry or use --proof CID_OR_FILE. {err}")))
        }
        (None, result) => result,
    }
}

/// What a check knows about its targets. One entry per target, except for the shared codes.
#[derive(Debug, PartialEq, Eq)]
pub struct Observed {
    pub codes: Vec<Vec<u8>>,
    pub addresses: Vec<Vec<String>>,
    pub rows: Vec<Vec<U256>>,
}

/// Resolve only declared paths, at one block, before processing any provider hints.
pub fn observe(world: &dyn World, snapshots: &[Snapshot], names: &[String], wallet: &Wallet) -> Result<Observed> {
    need!((1..=MAX_BATCH).contains(&snapshots.len()), "Expected 1–100 targets");
    let (paths, scalars) = inputs::split(names);
    let mut result = Observed { codes: vec![], addresses: vec![], rows: vec![] };
    let mut seen: BTreeMap<String, Rc<Snapshot>> = BTreeMap::new();
    for (index, snapshot) in snapshots.iter().enumerate() {
        let pinned = snapshot.block_hash.is_some() || paths.is_empty() && snapshots.len() == 1;
        need!(snapshot.block_hash == snapshots[0].block_hash && pinned, "Batch and code inputs require one block hash");
        result.rows.push(inputs::collect(&scalars, wallet, |source| world.observe(snapshot, source))?);
        let mut subjects: Vec<(&str, Rc<Snapshot>)> = vec![];
        let mut row = vec![];
        for path in &paths {
            let (parent, slot) = path.rsplit_once('/').unwrap_or(("", path));
            let parent = match subjects.iter().find(|(known, _)| *known == parent) {
                Some((_, parent)) => parent,
                None if parent.is_empty() => snapshot,
                None => return Err(invalid!("Declare the parent code path first")),
            };
            let address = world.dependency(parent, &format!("code:{slot}"))?;
            if !seen.contains_key(&address) {
                seen.insert(address.clone(), Rc::new(world.at(snapshot, &address)?));
            }
            subjects.push((path, seen[&address].clone()));
            row.push(address);
        }
        let codes = [snapshot].into_iter().chain(subjects.iter().map(|(_, related)| &**related));
        let codes: Vec<_> = codes.map(|subject| subject.code.clone()).collect();
        need!(index == 0 || codes == result.codes, "Batch requires the same ordered runtimes");
        result.codes = codes;
        result.addresses.push(row);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        models::deflate,
        world::fake::Fake,
    };

    const PROXY: &[u8] = b"\0\x01";
    const IMPL: &[u8] = b"\0\x02";

    fn key(name: &str) -> String {
        cid(name.as_bytes(), Codec::Dag)
    }

    fn evidence(code: &[u8], refs: &[String]) -> Vec<u8> {
        let text = match refs {
            [] => composition::header(code, "PASS") + "\n",
            refs => format!("{} - {}\n", composition::header(code, "LINK"), refs.join(" ")),
        };
        text.into_bytes()
    }

    /// Rules without inputs, called target, root and leaf.
    fn world() -> Fake {
        let mut world = Fake::new();
        for name in ["target", "root", "leaf", "right"] {
            world.rules.insert(key(name), Rule::plain("predicate-v1\n"));
        }
        world
    }

    /// Publish a proof with these premises, like ["0:root"]. Returns its CID.
    fn offer(world: &mut Fake, name: &str, code: &[u8], refs: &[&str], extra: &str) -> String {
        let link = |text: &&str| text.split_once(':').map(|(at, name)| format!("{at}:{}", key(name))).unwrap();
        let raw = [&evidence(code, &refs.iter().map(link).collect::<Vec<_>>())[..], extra.as_bytes()].concat();
        world.offer(&key(name), code, &deflate(&raw, 9))
    }

    /// The proofs and positions of the candidates, at most limit.
    fn candidates(world: &Fake, codes: &[&[u8]], limit: usize) -> Vec<Vec<(String, Vec<usize>)>> {
        let codes: Vec<_> = codes.iter().map(|code| code.to_vec()).collect();
        let mut found = vec![];
        let target = key("target");
        resolve(world, &target, &world.rules[&target], &codes, None, &mut |claims| {
            found.push(claims.into_iter().map(|claim| (cid(&claim.proof, Codec::Raw), claim.positions)).collect());
            Ok(found.len() < limit)
        })
        .unwrap();
        found
    }

    #[test]
    fn shared_premises_appear_once() {
        let mut world = world();
        let top = offer(&mut world, "target", PROXY, &["0:root", "0:right"], "");
        let left = offer(&mut world, "root", PROXY, &["0:leaf"], "");
        let right = offer(&mut world, "right", PROXY, &["0:leaf"], "alternative");
        let leaf = offer(&mut world, "leaf", PROXY, &[], "");
        let expected = [leaf, left, right, top].map(|proof| (proof, vec![0]));
        assert_eq!(candidates(&world, &[PROXY], 1), [expected]);
        assert_eq!(world.called("discover"), 4);
    }

    #[test]
    fn a_second_proof_is_only_fetched_after_the_first_failed() {
        let mut world = world();
        let first = offer(&mut world, "target", PROXY, &[], "one");
        let second = offer(&mut world, "target", PROXY, &[], "two");
        assert_eq!(candidates(&world, &[PROXY], 1), [[(first.clone(), vec![0])]]);
        assert_eq!(world.calls.take(), [format!("discover {}", key("target")), format!("get {first}")]);
        assert_eq!(candidates(&world, &[PROXY], 9), [first, second].map(|proof| [(proof, vec![0])]));
    }

    #[test]
    fn positions_survive_equal_bytes_and_reuse_search() {
        let mut world = world();
        world.rules.insert(key("target"), Rule::plain("predicate-v1 code:1 code:2\n"));
        let top = offer(&mut world, "target", PROXY, &["1:leaf", "2:leaf"], "");
        let leaf = offer(&mut world, "leaf", IMPL, &[], "");
        let expected = [(leaf.clone(), vec![1]), (leaf, vec![2]), (top, vec![0, 1, 2])];
        assert_eq!(candidates(&world, &[PROXY, IMPL, IMPL], 1), [expected]);
        assert_eq!(world.called("discover"), 2);
    }

    #[test]
    fn a_relative_path_cannot_be_rewired() {
        let mut world = world();
        world.rules.insert(key("target"), Rule::plain("predicate-v1 code:1 code:2 code:1/2\n"));
        world.rules.insert(key("root"), Rule::plain("predicate-v1 code:2\n"));
        offer(&mut world, "target", PROXY, &["1,2:root"], "");
        offer(&mut world, "root", PROXY, &["1:leaf"], "");
        offer(&mut world, "leaf", PROXY, &[], "");
        assert!(candidates(&world, &[PROXY; 4], 1).is_empty());
        offer(&mut world, "target", PROXY, &["1,3:root"], "");
        let positions: Vec<_> = candidates(&world, &[PROXY; 4], 1).remove(0).into_iter().map(|(_, at)| at).collect();
        assert_eq!(positions, [vec![3], vec![1, 3], vec![0, 1, 2, 3]]);
    }

    #[test]
    fn a_provider_cannot_request_more_storage() {
        let mut world = world();
        world.rules.insert(key("target"), Rule::plain("predicate-v1 code:1\n"));
        world.rules.insert(key("root"), Rule::plain("predicate-v1 code:7\n"));
        offer(&mut world, "target", PROXY, &["1,0:root"], "");
        assert!(candidates(&world, &[PROXY, IMPL], 1).is_empty());
        let calls = world.calls.take();
        assert!(!calls.iter().any(|call| call.starts_with("observe") || call.starts_with("dependency")), "{calls:?}");
    }

    #[test]
    fn recover_from_a_cycle_and_wrong_bytes() {
        let mut world = world();
        let top = offer(&mut world, "target", PROXY, &["0:root"], "");
        offer(&mut world, "root", PROXY, &["0:target"], "");
        let wrong = deflate(&evidence(IMPL, &[]), 9);
        world.offer(&key("root"), PROXY, &wrong);
        let bad = offer(&mut world, "root", PROXY, &[], "invalid");
        let good = offer(&mut world, "root", PROXY, &[], "");
        let plan = |root: String| vec![(root, vec![0]), (top.clone(), vec![0])];
        assert_eq!(candidates(&world, &[PROXY], 9), [plan(bad), plan(good)]);
    }

    #[test]
    fn corrupt_candidates_are_skipped() {
        let mut world = world();
        world.offer(&key("target"), PROXY, b"x");
        let gone = offer(&mut world, "target", PROXY, &[], "gone");
        world.blocks.borrow_mut().remove(&gone);
        let good = offer(&mut world, "target", PROXY, &[], "");
        assert_eq!(candidates(&world, &[PROXY], 9), [[(good, vec![0])]]);
    }

    #[test]
    fn too_deep() {
        let mut world = world();
        let mut parent = "target".to_string();
        for index in 0..composition::MAX_NODES {
            let child = index.to_string();
            world.rules.insert(key(&child), Rule::plain("predicate-v1\n"));
            offer(&mut world, &parent, PROXY, &[&format!("0:{child}")], "");
            parent = child;
        }
        offer(&mut world, &parent, PROXY, &[], "");
        assert!(candidates(&world, &[PROXY], 1).is_empty());
        assert_eq!(world.called("discover"), composition::MAX_NODES);
    }

    #[test]
    fn bad_candidates_have_a_work_budget() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &["0:root"], "");
        for index in 0..10 {
            offer(&mut world, "root", PROXY, &[], &index.to_string());
        }
        assert_eq!(candidates(&world, &[PROXY], 99).len(), MAX_REPLAYS);
        assert_eq!(world.called("get"), 1 + MAX_OFFERS);
        // A provider of many proofs without an end.
        for index in 0..MAX_STEPS + 50 {
            offer(&mut world, "leaf", IMPL, &[], &index.to_string());
        }
        let proofs = world.proofs[&(key("leaf"), hex(&sha256(IMPL)))].clone();
        world.proofs.insert((key("target"), hex(&sha256(IMPL))), proofs);
        assert_eq!(candidates(&world, &[IMPL], usize::MAX).len(), MAX_STEPS);
    }

    #[test]
    fn a_chosen_proof_is_the_only_one() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &[], "");
        let rule = Rule::plain("predicate-v1\n");
        let codes = [PROXY.to_vec()];
        let ask = |proof: &Proof| {
            let mut found = vec![];
            let result = resolve(&world, &key("target"), &rule, &codes, Some(proof), &mut |claims| {
                found.extend(claims);
                Ok(true)
            });
            result.map(|()| found)
        };
        let claims = ask(&Proof::Block(b"any".to_vec())).unwrap();
        assert_eq!(claims, [Claim::new(vec![0], rule.clone(), b"any".to_vec())]);
        assert!(world.calls.take().is_empty());
        let absent = cid(b"absent", Codec::Raw);
        let err = ask(&Proof::Cid(absent.clone())).unwrap_err();
        assert_eq!(err.text, format!("Fetching proof {absent} failed. No block {absent}"));
        assert_eq!(world.calls.take(), [format!("get {absent}")]);
    }

    /// A rule on a model in several parts with these inputs, a library on the model, and a proof that names it.
    fn shelved(world: &mut Fake, table: &str) -> (String, Rule, Arc<Library>, Vec<u8>) {
        let rule = crate::models::pin_large(table, crate::models::cut(b"model\n").unwrap()).unwrap();
        let model = crate::identity::model_cid(rule.own().unwrap());
        let library = Arc::new(Library::new(&model, crate::models::cut(b"library\n").unwrap()).unwrap());
        world.block(&library.blocks()[0], Codec::Raw);
        let named = world.block(&crate::identity::library_manifest(&library), Codec::Dag);
        let first = composition::header(PROXY, "PASS").replace("proof-v2", "proof-v3");
        let proof = deflate(format!("{first} {named}\n").as_bytes(), 9);
        (world.publish(&rule), rule, library, proof)
    }

    #[test]
    fn the_libraries_of_a_proof_are_fetched_with_it() {
        let mut world = Fake::new();
        let (prop, rule, library, proof) = shelved(&mut world, "predicate-v2\n");
        let codes = [PROXY.to_vec()];
        let ask = |world: &Fake, proof: Option<&Proof>| {
            let mut found = vec![];
            resolve(world, &prop, &rule, &codes, proof, &mut |claims| {
                found.push(claims);
                Ok(true)
            })
            .map(|()| found)
        };
        // A proof in a file, a proof that the user names, and one that an index lists.
        let expected =
            Claim { positions: vec![0], rule: rule.clone(), proof: proof.clone(), libraries: vec![library.clone()] };
        assert_eq!(ask(&world, Some(&Proof::Block(proof.clone()))).unwrap(), [[expected.clone()]]);
        let key = world.offer(&prop, PROXY, &proof);
        world.calls.take();
        assert_eq!(ask(&world, Some(&Proof::Cid(key.clone()))).unwrap(), [[expected.clone()]]);
        let named = crate::identity::library_cid(&library);
        let fetched = [format!("get {key}"), format!("get {named}"), format!("get {}", library.parts()[0].cid)];
        assert_eq!(world.calls.take(), fetched);
        assert_eq!(ask(&world, None).unwrap(), [[expected.clone()]]);
        assert_eq!(claim(&world, &rule, proof.clone()).unwrap(), expected);
        // A proof-v2 names no library, and nothing is fetched for it.
        let plain = deflate(format!("{}\n", composition::header(PROXY, "PASS")).as_bytes(), 9);
        world.calls.take();
        assert_eq!(claim(&world, &rule, plain.clone()).unwrap(), Claim::new(vec![0], rule.clone(), plain));
        assert!(world.calls.take().is_empty());
        // Without a block of the library there is no claim. The user learns why if the proof is theirs, and a proof
        // of an index is left out like any other bad one.
        world.blocks.borrow_mut().remove(&library.parts()[0].cid);
        let missing = format!("No block {}", library.parts()[0].cid);
        assert_eq!(ask(&world, Some(&Proof::Block(proof.clone()))).unwrap_err().text, missing);
        assert_eq!(ask(&world, Some(&Proof::Cid(key))).unwrap_err().text, missing);
        assert_eq!(claim(&world, &rule, proof.clone()).unwrap_err().text, missing);
        assert!(ask(&world, None).unwrap().is_empty());
        // The same proof for a rule on the definitions of the program.
        let old = Rule::plain("predicate-v1\n");
        let error = claim(&world, &old, proof).unwrap_err().text;
        assert_eq!(error, "This proof names a library. Only a rule on a model in several parts can have such a proof");
    }

    #[test]
    fn a_proof_with_a_library_is_no_part_of_a_linked_proof() {
        let refused = "A proof that names a library cannot be a premise or answer a rule with code:SLOT inputs yet";
        // A rule with another contract among its inputs has a linked proof, and that names no library.
        let mut other = Fake::new();
        let (prop, rule, _, proof) = shelved(&mut other, "predicate-v1 code:1\n");
        assert_eq!(claim(&other, &rule, proof.clone()).unwrap_err().text, refused);
        let codes = [PROXY.to_vec(), IMPL.to_vec()];
        let chosen = Proof::Cid(other.offer(&prop, PROXY, &proof));
        let mut never = |claims: Vec<Claim>| panic!("{claims:?}");
        assert_eq!(resolve(&other, &prop, &rule, &codes, Some(&chosen), &mut never).unwrap_err().text, refused);
        other.calls.take();
        assert!(resolve(&other, &prop, &rule, &codes, None, &mut never).is_ok());
        assert!(!other.calls.take().iter().any(|call| call.starts_with("rule ")));
        // Nor is such a proof a premise of one.
        let mut world = world();
        let (leaf, _, _, proof) = shelved(&mut world, "predicate-v2\n");
        let first = format!("{} - 0:{leaf}\n", composition::header(PROXY, "LINK"));
        let top = world.offer(&key("target"), PROXY, &deflate(first.as_bytes(), 9));
        world.offer(&leaf, PROXY, &proof);
        let target = key("target");
        for chosen in [None, Some(Proof::Cid(top))] {
            let found = resolve(&world, &target, &world.rules[&target], &[PROXY.to_vec()], chosen.as_ref(), &mut never);
            assert!(found.is_ok(), "{found:?}");
        }
    }

    #[test]
    fn an_error_of_the_receiver_is_no_failed_search() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &[], "");
        let (target, codes) = (key("target"), [PROXY.to_vec()]);
        let err =
            resolve(&world, &target, &world.rules[&target], &codes, None, &mut |_| Err(Error::new(Kind::Ipfs, "mine")));
        assert_eq!(err.unwrap_err().text, "mine");
    }

    fn at(address: &str, code: &[u8]) -> Snapshot {
        let mut snapshot = Snapshot::local(code.to_vec());
        (snapshot.address, snapshot.block_hash) = (Some(address.into()), Some("0xef".into()));
        snapshot
    }

    fn names(table: &str) -> Vec<String> {
        inputs::names(format!("{table}\n").as_bytes()).unwrap()
    }

    #[test]
    fn one_block_separate_owners_and_shared_code() {
        let mut world = Fake::new();
        world.contracts.insert("child".into(), Snapshot::local(IMPL.into()));
        for (address, owner) in [("first", 42), ("second", 77)] {
            world.values.insert((address.into(), "storage:0".into()), owner.into());
            world.links.insert((address.into(), "code:1".into()), "child".into());
        }
        let wallet = Wallet::from([("owner".into(), 42.into())]);
        let targets = [at("first", PROXY), at("second", PROXY)];
        let rule = names("predicate-v1 code:1 storage:0 wallet:owner");
        let found = observe(&world, &targets, &rule, &wallet).unwrap();
        assert_eq!(found.codes, [PROXY, IMPL]);
        assert_eq!(found.addresses, [["child"], ["child"]]);
        assert_eq!(found.rows, [[U256::from(42), 42.into()], [77.into(), 42.into()]]);
        let expected = [
            "observe first storage:0",
            "dependency first code:1",
            "at child",
            "observe second storage:0",
            "dependency second code:1",
        ];
        assert_eq!(world.calls.take(), expected);
        assert!(observe(&world, &targets, &rule, &Wallet::new()).is_err());
    }

    #[test]
    fn nested_paths_use_the_storage_of_the_parent() {
        let mut world = Fake::new();
        world.contracts.insert("second".into(), at("second", IMPL));
        world.contracts.insert("child".into(), at("child", b"\x01"));
        for (parent, source, child) in
            [("first", "code:1", "second"), ("second", "code:2", "child"), ("first", "code:2", "child")]
        {
            world.links.insert((parent.into(), source.into()), child.into());
        }
        let rule = names("predicate-v1 code:1 code:1/2 code:2");
        let found = observe(&world, &[at("first", PROXY)], &rule, &Wallet::new()).unwrap();
        assert_eq!(found.codes, [PROXY, IMPL, b"\x01", b"\x01"]);
        assert_eq!(
            (found.addresses, found.rows),
            (vec![["second", "child", "child"].map(String::from).to_vec()], vec![vec![]])
        );
        assert_eq!(world.called("at"), 2);
    }

    #[test]
    fn observations_need_one_block() {
        let world = Fake::new();
        let (file, first, rule) = (Snapshot::local(PROXY.into()), at("first", PROXY), names("predicate-v1"));
        let mut later = at("second", PROXY);
        later.block_hash = Some("0xee".into());
        let ask = |targets: &[Snapshot], rule: &[String]| observe(&world, targets, rule, &Wallet::new());
        assert!(ask(std::slice::from_ref(&file), &rule).is_ok());
        assert!(ask(std::slice::from_ref(&file), &names("predicate-v1 code:1")).is_err());
        assert!(ask(&[file.clone(), file], &rule).is_err());
        assert!(ask(&[first.clone(), later], &rule).is_err());
        assert_eq!(
            ask(&[first.clone(), at("second", IMPL)], &rule).unwrap_err().text,
            "Batch requires the same ordered runtimes"
        );
        assert!(ask(&[], &rule).is_err());
        assert!(ask(&vec![first; MAX_BATCH + 1], &rule).is_err());
        assert!(world.calls.take().is_empty());
    }
}
