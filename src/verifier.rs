//! Offline Lean replay. The caller chooses the property and supplies trusted observations.
use crate::{
    composition,
    content::{hex, sha256},
    error::Result,
    identity, inputs, invalid,
    lean::{
        Limit, Log,
        check::{self, Question},
        modules,
        runtime::MAX_RUNTIME,
    },
    models::{self, Layer, Library, Rule},
    need, predicate,
    sys::{self, TempDir},
    uint::U256,
};
use std::{collections::BTreeMap, fmt::Write, sync::Arc};

pub const MAX_BATCH: usize = 100;
const SECONDS: u64 = 240;

/// One predicate table and compressed proof block, applied to ordered code positions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    pub positions: Vec<usize>,
    pub rule: Rule,
    pub proof: Vec<u8>,
    /// The libraries that a proof-v3 names, from the model of the rule upwards. No other proof has any.
    pub libraries: Vec<Arc<Library>>,
}

impl Claim {
    /// A claim whose proof names no library.
    pub fn new(positions: Vec<usize>, rule: Rule, proof: Vec<u8>) -> Self {
        Self { positions, rule, proof, libraries: vec![] }
    }
}

/// The libraries that the checker loads for a claim, with their CIDs. Only a proof-v3 has any. It names the
/// uppermost one, and they must lead from there to the model of the rule.
fn layers(claim: &Claim, proof: &[u8]) -> Result<Vec<Layer>> {
    match composition::library(proof)? {
        Some(named) => identity::chain(&claim.rule, &claim.libraries, &named),
        None => {
            need!(claim.libraries.is_empty(), "Only a proof-v3 names a library");
            Ok(vec![])
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Pass,
    Fail,
    Unknown,
}

/// Only an exact answer is a verdict.
fn verdict(line: &str) -> Verdict {
    match line {
        "PASS" => Verdict::Pass,
        "FAIL" => Verdict::Fail,
        _ => Verdict::Unknown,
    }
}

/// The unmodified checker. Tests use another one.
type Ask<'a> = &'a mut dyn FnMut(Question) -> Result<String>;

fn lean(question: Question) -> Result<String> {
    // Loading the libraries of a proof takes longer than everything else.
    let seconds = match question {
        Question::Proof { libraries: [_, ..], .. } => models::LIBRARY_SECONDS,
        _ => SECONDS,
    };
    check::ask(question, None, &mut Log::quiet(), Limit::seconds(seconds))
}

/// One verdict per observation row. The expected property CID is independent of the untrusted claims,
/// in dependency order with the root last. Codes and rows follow the property's input order.
pub fn verify(prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], claims: &[Claim]) -> Result<Vec<Verdict>> {
    need!((1..=MAX_BATCH).contains(&rows.len()), "Expected 1–100 observation rows");
    let verdicts = replay(prop, codes, rows, claims, &mut |question| {
        modules::private_cache(); // Tells the user if it is refused. The output of the checker stays hidden.
        lean(question)
    });
    Ok(verdicts.unwrap_or_else(|_| vec![Verdict::Unknown; rows.len()]))
}

/// An error means UNKNOWN for all rows.
fn replay(prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], claims: &[Claim], ask: Ask) -> Result<Vec<Verdict>> {
    let wrong = || invalid!("The claims do not fit the question");
    let root = claims.last().filter(|_| claims.len() <= composition::MAX_NODES).ok_or_else(wrong)?;
    let (paths, scalars) = inputs::split(&inputs::names(&root.rule)?);
    if claims.iter().any(|claim| claim.proof.len() > composition::MAX_PROOF)
        || identity::property_id(&root.rule)? != prop
        || codes.len() != paths.len() + 1
        || !root.positions.iter().copied().eq(0..codes.len())
        || codes.iter().any(|code| !(1..=MAX_RUNTIME).contains(&code.len()))
        || rows.iter().any(|row| row.len() != scalars.len())
    {
        return Err(wrong());
    }
    if let ([claim], [code], [row]) = (claims, codes, rows) {
        let proof = composition::unpack(&claim.proof)?;
        let libraries = layers(claim, &proof)?;
        let values: Vec<String> = row.iter().map(U256::to_string).collect();
        let (rule, libraries) = (&claim.rule, &libraries[..]);
        let question = Question::Proof { action: "verify", rule, code, proof: &proof, values: &values, libraries };
        return Ok(vec![verdict(&ask(question)?)]);
    }
    need!(claims.len() > 1, "A single claim answers one question");
    graph(codes, rows, claims, ask)
}

/// Reconstruct edges from the supplied blocks. Never trust a resolver's graph manifest.
fn graph(codes: &[Vec<u8>], rows: &[Vec<U256>], claims: &[Claim], ask: Ask) -> Result<Vec<Verdict>> {
    let wrong = || invalid!("Invalid graph subject or predicate");
    let work = TempDir::new()?;
    let write = |name: String, data: &[u8]| sys::create_new(&work.path().join(name), data);
    for (i, code) in codes.iter().enumerate() {
        write(format!("c{i}.hex"), hex(code).as_bytes())?;
        write(format!("c{i}.digest"), hex(&sha256(code)).as_bytes())?;
    }
    let lines = rows.iter().map(|row| row.iter().map(U256::to_string).collect::<Vec<_>>().join(" ") + "\n");
    write("values".into(), lines.collect::<String>().as_bytes())?;
    let (mut rules, mut known, mut graph) = (BTreeMap::new(), BTreeMap::new(), String::new());
    for (i, Claim { positions, rule, proof, libraries }) in claims.iter().enumerate() {
        let (paths, scalars) = inputs::split(&inputs::names(rule)?);
        // A linked proof hands contracts on as Demo.Code, so no rule about plain bytes is part of one. Nor is a
        // proof that names a library, which exists only on a model in several parts.
        if models::select(rule)? != models::bytecode()
            || !libraries.is_empty()
            || inputs::plain_bytes(rule)
            || positions.len() != 1 + paths.len()
            || positions.iter().enumerate().any(|(at, j)| *j >= codes.len() || positions[..at].contains(j))
            || !scalars.is_empty() && i + 1 != claims.len()
        {
            return Err(wrong());
        }
        let prop = identity::property_id(rule)?;
        need!(!known.contains_key(&(prop.clone(), positions.clone())), "Duplicate claim");
        let raw = composition::unpack(proof)?;
        need!(
            composition::library(&raw)?.is_none(),
            "A proof that names a library cannot be part of a linked proof yet"
        );
        let mut children: Vec<usize> = vec![];
        if raw.starts_with(b"proof-v2 LINK ") {
            for (local, child) in composition::premises(&raw, &codes[positions[0]])? {
                let term: &Rule = rules.get(&child).copied().ok_or_else(wrong)?;
                let selected = composition::subjects(&paths, positions, &local, term)?;
                children.push(*known.get(&(child, selected)).ok_or_else(wrong)?);
            }
        }
        rules.insert(prop.clone(), rule);
        known.insert((prop, positions.clone()), i);
        write(format!("n{i}.expr"), rule)?;
        write(format!("n{i}.pcc"), &raw)?;
        let children = if children.is_empty() { "-".into() } else { composition::csv(&children) };
        let _ = writeln!(graph, "{} {children}", composition::csv(positions));
    }
    write("graph".into(), graph.as_bytes())?;
    let answer = ask(Question::Link { action: "link-check", folder: work.path() })?;
    let verdicts: Vec<Verdict> = answer.split('\n').map(verdict).collect();
    // No partial results.
    need!(verdicts.len() == rows.len() && !verdicts.contains(&Verdict::Unknown), "Lean gave an unexpected answer");
    Ok(verdicts)
}

/// Check a standalone scalar theorem and its extracted program once. Returns the packet for ethotype evaluate.
pub fn prepare(prop: &str, code: &[u8], claim: &Claim) -> Result<Vec<u8>> {
    let (names, program) = extract(prop, code, claim, &mut lean)?;
    predicate::package(prop, code, &names, &claim.proof, &program)
}

fn extract(prop: &str, code: &[u8], claim: &Claim, ask: Ask) -> Result<(Vec<String>, String)> {
    need!(
        (1..=MAX_RUNTIME).contains(&code.len())
            && claim.positions == [0]
            && claim.proof.len() <= composition::MAX_PROOF
            && identity::property_id(&claim.rule)? == prop,
        "Expected a standalone claim for the selected property and runtime"
    );
    let (paths, names) = inputs::split(&inputs::names(&claim.rule)?);
    need!(paths.is_empty() && !names.is_empty(), "Preparation requires a single runtime and scalar inputs");
    let proof = composition::unpack(&claim.proof)?;
    need!(
        claim.libraries.is_empty() && composition::library(&proof)?.is_none(),
        "A proof that names a library cannot be prepared yet. Use ethotype check instead"
    );
    let (rule, libraries) = (&claim.rule, &[][..]);
    let question = Question::Proof { action: "prepare", rule, code, proof: &proof, values: &[], libraries };
    let answer = ask(question).or_else(|err| match err.kind {
        crate::error::Kind::Invalid => Ok(String::new()),
        _ => Err(err),
    })?;
    let program = answer
        .strip_prefix("PROGRAM ")
        .ok_or_else(|| invalid!("Lean could not prepare this proof. Check the runtime and supported comparisons"))?;
    Ok((names, program.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        composition::header,
        error::{Error, Kind},
        models::deflate,
    };
    use std::fs;

    const CODE: &[u8] = &[0, 1];
    const CHILD: &[u8] = &[0, 2];
    const RULE: &str = "predicate-v1 code:1 storage:0 wallet:owner\n";
    const LEAF: &str = "predicate-v1\n";

    fn id(rule: &str) -> String {
        identity::property_id(&Rule::plain(rule)).unwrap()
    }

    fn claim(positions: &[usize], rule: &str, proof: &str) -> Claim {
        Claim::new(positions.into(), Rule::plain(rule), deflate(proof.as_bytes(), 6))
    }

    fn fact() -> Claim {
        claim(&[1], LEAF, &format!("{}\n", header(CHILD, "PASS")))
    }

    fn link() -> Claim {
        claim(&[0, 1], RULE, &format!("{} 0 1:{}\n", header(CODE, "LINK"), id(LEAF)))
    }

    fn codes() -> Vec<Vec<u8>> {
        vec![CODE.into(), CHILD.into()]
    }

    fn row(values: &[u64]) -> Vec<U256> {
        values.iter().map(|&value| U256::from(value)).collect()
    }

    fn never(question: Question) -> Result<String> {
        panic!("Lean ran for {question:?}")
    }

    #[test]
    fn reconstruct_graph_and_preserve_rows() {
        let mut ask = |question: Question| {
            let Question::Link { action: "link-check", folder } = question else { panic!("{question:?}") };
            let read = |name: &str| fs::read_to_string(folder.join(name)).unwrap();
            assert_eq!(read("graph"), "1 -\n0,1 0\n");
            assert_eq!(read("values"), "42 42\n77 42\n");
            assert_eq!(read("c1.hex"), "0002");
            assert_eq!(read("c1.digest"), hex(&sha256(CHILD)));
            assert_eq!(read("n1.expr"), RULE);
            Ok("PASS\nFAIL".into())
        };
        let rows = [row(&[42, 42]), row(&[77, 42])];
        let found = replay(&id(RULE), &codes(), &rows, &[fact(), link()], &mut ask).unwrap();
        assert_eq!(found, [Verdict::Pass, Verdict::Fail]);
    }

    #[test]
    fn reject_substitution_before_lean() {
        let with = |base: Claim, edit: fn(&mut Claim)| {
            let mut claim = base;
            edit(&mut claim);
            claim
        };
        let mut many = vec![fact(); composition::MAX_NODES];
        many.push(link());
        for claims in [
            vec![],
            vec![link()],
            vec![fact(), fact(), link()],
            vec![link(), fact()],
            vec![with(fact(), |c| c.rule = Rule::plain("predicate-v1\nc False\n")), link()],
            vec![with(fact(), |c| c.positions = vec![0]), link()],
            vec![with(fact(), |c| c.positions = vec![2]), link()],
            vec![with(fact(), |c| c.proof = b"bad".into()), link()],
            vec![fact(), with(link(), |c| c.rule = Rule::plain(RULE.replace("storage:0", "storage:3")))],
            vec![fact(), with(link(), |c| c.positions = vec![1, 0])],
            many,
        ] {
            assert!(replay(&id(RULE), &codes(), &[row(&[42, 42])], &claims, &mut never).is_err(), "{claims:?}");
        }
    }

    #[test]
    fn reject_undeclared_relative_paths_even_for_identical_code() {
        let parent = "predicate-v1 code:1 code:2 code:1/2\n";
        let child = "predicate-v1 code:2\n";
        let linked = |positions: &[usize], rule, refs: String| {
            claim(positions, rule, &format!("{} - {refs}\n", header(CODE, "LINK")))
        };
        // The intermediate subject's slot 2 must map to position 3. Position 2
        // refers to the original target's slot 2 and is not interchangeable.
        let root = linked(&[0, 1, 2, 3], parent, format!("1,2:{}", id(child)));
        let mid = linked(&[1, 2], child, format!("1:{}", id(LEAF)));
        let leaf = claim(&[2], LEAF, &format!("{}\n", header(CODE, "PASS")));
        let codes = vec![CODE.to_vec(); 4];
        assert!(replay(&id(parent), &codes, &[vec![]], &[leaf.clone(), mid, root], &mut never).is_err());
        // The same graph with the right positions reaches Lean.
        let root = linked(&[0, 1, 2, 3], parent, format!("1,3:{}", id(child)));
        let mid = linked(&[1, 3], child, format!("1:{}", id(LEAF)));
        let leaf = Claim { positions: vec![3], ..leaf };
        assert!(replay(&id(parent), &codes, &[vec![]], &[leaf, mid, root], &mut |_| Ok("PASS".into())).is_ok());
    }

    #[test]
    fn reject_bad_observations_and_unexpected_property() {
        let claims = [fact(), link()];
        let good = [row(&[1, 2])];
        for codes in [
            vec![],
            vec![CODE.to_vec()],
            vec![CODE.to_vec(), vec![]],
            vec![CHILD.to_vec(), CODE.to_vec()],
            vec![CODE.to_vec(), CHILD.to_vec(), CODE.to_vec()],
            vec![CODE.to_vec(), vec![0; MAX_RUNTIME + 1]],
        ] {
            assert!(replay(&id(RULE), &codes, &good, &claims, &mut never).is_err());
        }
        for bad in [row(&[]), row(&[0]), row(&[1, 2, 3])] {
            assert!(replay(&id(RULE), &codes(), &[good[0].clone(), bad], &claims, &mut never).is_err());
        }
        assert!(replay(&id(LEAF), &codes(), &good, &claims, &mut never).is_err());
        assert!(verify(&id(RULE), &codes(), &[], &claims).is_err());
        assert!(verify(&id(RULE), &codes(), &vec![good[0].clone(); 101], &claims).is_err());
        assert_eq!(verify(&id(LEAF), &codes(), &good, &claims), Ok(vec![Verdict::Unknown]));
    }

    #[test]
    fn no_partial_or_unexpected_results() {
        let rows = [row(&[1, 2]), row(&[3, 4])];
        for bad in ["PASS", "", "PASS\nUNKNOWN", "PASS\nFAIL\nPASS", "CHECKED\nPASS"] {
            let mut ask = |_: Question| Ok(bad.into());
            assert!(replay(&id(RULE), &codes(), &rows, &[fact(), link()], &mut ask).is_err(), "{bad:?}");
        }
        let mut ask = |_: Question| Err(Error::new(Kind::Timeout, ""));
        assert!(replay(&id(RULE), &codes(), &rows, &[fact(), link()], &mut ask).is_err());
    }

    #[test]
    fn plain_bytes_are_no_part_of_a_linked_proof() {
        let leaf = "predicate-v2\n";
        let fact = claim(&[1], leaf, &format!("{}\n", header(CHILD, "PASS")));
        let link = claim(&[0, 1], RULE, &format!("{} 0 1:{}\n", header(CODE, "LINK"), id(leaf)));
        assert!(replay(&id(RULE), &codes(), &[row(&[42, 42])], &[fact, link], &mut never).is_err());
        // On its own, such a rule is asked like any other.
        let rule = "predicate-v2 storage:0\n";
        let single = claim(&[0], rule, "proof");
        let mut ask = |question: Question| {
            assert!(matches!(question, Question::Proof { action: "verify", code: CODE, .. }), "{question:?}");
            Ok("FAIL".into())
        };
        let found = replay(&id(rule), &[CODE.to_vec()], &[row(&[7])], std::slice::from_ref(&single), &mut ask);
        assert_eq!(found, Ok(vec![Verdict::Fail]));
    }

    #[test]
    fn one_claim() {
        let rule = "predicate-v1 storage:0\n";
        let single = claim(&[0], rule, "proof");
        let codes = [CODE.to_vec()];
        for (text, want) in [("PASS", Verdict::Pass), ("FAIL", Verdict::Fail), ("CHECKED", Verdict::Unknown)] {
            let mut ask = |question: Question| {
                let Question::Proof {
                    action: "verify",
                    rule: given,
                    code: CODE,
                    proof: b"proof",
                    values,
                    libraries: [],
                } = question
                else {
                    panic!("{question:?}")
                };
                assert_eq!((&given[..], values), (rule.as_bytes(), &["7".to_string()][..]));
                Ok(text.into())
            };
            assert_eq!(
                replay(&id(rule), &codes, &[row(&[7])], std::slice::from_ref(&single), &mut ask),
                Ok(vec![want])
            );
        }
        assert!(replay(&id(rule), &codes, &[row(&[7]), row(&[8])], std::slice::from_ref(&single), &mut never).is_err());
        // A rule with its own model is another rule than its table alone.
        let own = models::pin(rule, vec![deflate(b"{}\n", 9)]).unwrap();
        let key = identity::property_id(&own).unwrap();
        assert!(replay(&key, &codes, &[row(&[7])], std::slice::from_ref(&single), &mut never).is_err());
        let own = Claim { rule: own, ..single.clone() };
        assert!(replay(&key, &codes, &[row(&[7])], &[own], &mut |_| Ok("PASS".into())).is_ok());

        let mut ask = |question: Question| {
            assert!(matches!(question, Question::Proof { action: "prepare", values: [], .. }));
            Ok("PROGRAM 0z=".into())
        };
        let found = extract(&id(rule), CODE, &single, &mut ask).unwrap();
        assert_eq!(found, (vec!["storage:0".to_string()], "0z=".to_string()));
        for bad in [claim(&[1], rule, "proof"), claim(&[0], LEAF, "proof"), claim(&[0], RULE, "proof")] {
            assert!(extract(&identity::property_id(&bad.rule).unwrap(), CODE, &bad, &mut never).is_err());
        }
        let err = extract(&id(rule), CODE, &single, &mut |_| Err(invalid!("x"))).unwrap_err();
        assert!(err.text.starts_with("Lean could not prepare this proof."));
    }

    #[test]
    fn a_proof_with_libraries() {
        // A rule on a model in several parts, and two libraries on it.
        let table = "predicate-v2 wallet:owner\n";
        let rule = models::pin_large(table, models::cut(b"model\n").unwrap()).unwrap();
        let (prop, base) = (identity::property_id(&rule).unwrap(), identity::model_cid(rule.own().unwrap()));
        let shelve = |base: &str, text: &[u8]| {
            let library = Arc::new(Library::new(base, models::cut(text).unwrap()).unwrap());
            (identity::library_cid(&library), library)
        };
        let (low, lower) = shelve(&base, b"lower\n");
        let (high, upper) = shelve(&low, b"upper\n");
        let named =
            |version: &str, sign: &str, key: &str| format!("{version} {sign} 2 {} {key} 0\n", hex(&sha256(CODE)));
        let with = |proof: &str, libraries: &[&Arc<Library>]| Claim {
            positions: vec![0],
            rule: rule.clone(),
            proof: deflate(proof.as_bytes(), 6),
            libraries: libraries.iter().map(|&library| library.clone()).collect(),
        };
        let (codes, rows) = ([CODE.to_vec()], [row(&[7])]);
        // The checker gets the libraries that the proof names, with their CIDs, from the model upwards.
        let good = with(&named("proof-v3", "EVAL", &high), &[&lower, &upper]);
        let mut ask = |question: Question| {
            let Question::Proof { action: "verify", libraries: [first, second], values: [_], .. } = question else {
                panic!("{question:?}")
            };
            assert_eq!((&first.cid, &first.library, &second.cid, &second.library), (&low, &lower, &high, &upper));
            Ok("PASS".into())
        };
        assert_eq!(replay(&prop, &codes, &rows, std::slice::from_ref(&good), &mut ask), Ok(vec![Verdict::Pass]));
        assert_eq!(composition::library(named("proof-v3", "EVAL", &high).as_bytes()).unwrap(), Some(high.clone()));
        // Lean is not asked about a proof that names something else than it comes with.
        let dag = identity::property_id(&Rule::plain(LEAF)).unwrap();
        for (proof, libraries) in [
            (named("proof-v3", "EVAL", &high), &[&lower][..]),
            (named("proof-v3", "EVAL", &high), &[&upper]),
            (named("proof-v3", "EVAL", &high), &[&upper, &lower]),
            (named("proof-v3", "EVAL", &high), &[]),
            (named("proof-v3", "EVAL", &low), &[&lower, &upper]),
            (named("proof-v3", "EVAL", &base), &[&lower]),
            (named("proof-v3", "EVAL", &dag), &[&lower, &upper]),
            // A proof-v2 has no library, and a proof-v3 has the CID of one where it belongs.
            (named("proof-v2", "EVAL", &high), &[&lower, &upper]),
            (format!("{}\n", header(CODE, "PASS")), &[&lower]),
            (named("proof-v3", "EVAL", "none"), &[&lower, &upper]),
            (named("proof-v3", "EVAL", &high[..58]), &[&lower, &upper]),
            (format!("proof-v3 EVAL 2 {}\n", hex(&sha256(CODE))), &[&lower, &upper]),
            (format!("proof-v3  EVAL 2 {} {high} 0\n", hex(&sha256(CODE))), &[&lower, &upper]),
        ] {
            let claim = with(&proof, libraries);
            assert!(replay(&prop, &codes, &rows, &[claim], &mut never).is_err(), "{proof}");
        }
        // More than four libraries, or a rule on the definitions that come with the program.
        let mut many = vec![lower.clone()];
        for _ in 0..models::MAX_LIBRARIES {
            many.push(shelve(&identity::library_cid(many.last().unwrap()), b"more\n").1);
        }
        let all: Vec<_> = many.iter().collect();
        let top = identity::library_cid(many.last().unwrap());
        assert!(replay(&prop, &codes, &rows, &[with(&named("proof-v3", "EVAL", &top), &all)], &mut never).is_err());
        let old = "predicate-v1 wallet:owner\n";
        let (_, on_old) = shelve(&identity::model_cid(models::bytecode()), b"lower\n");
        let mut claim = with(&named("proof-v3", "EVAL", &identity::library_cid(&on_old)), &[&on_old]);
        claim.rule = Rule::plain(old);
        assert!(replay(&id(old), &codes, &rows, &[claim], &mut never).is_err());
        // Such a proof is neither prepared nor a part of a linked proof.
        let error = extract(&prop, CODE, &good, &mut never).unwrap_err().text;
        assert_eq!(error, "A proof that names a library cannot be prepared yet. Use ethotype check instead");
        assert!(extract(&prop, CODE, &with(&named("proof-v3", "EVAL", &high), &[]), &mut never).is_err());
        let mut leaf = fact();
        leaf.proof = deflate(format!("proof-v3 PASS 2 {} {high}\n", hex(&sha256(CHILD))).as_bytes(), 6);
        assert!(replay(&id(RULE), &self::codes(), &[row(&[42, 42])], &[leaf, link()], &mut never).is_err());
        let mut leaf = fact();
        leaf.libraries = vec![lower.clone()];
        assert!(replay(&id(RULE), &self::codes(), &[row(&[42, 42])], &[leaf, link()], &mut never).is_err());
    }
}
