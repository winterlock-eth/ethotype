//! Publish and adopt Lean predicates, then verify deployed code via IPFS.
use crate::{
    bundle,
    catalog::{self, Catalog},
    commands::{self, Args},
    content::{self, Codec, cid, hex, sha256, suggestion, valid, validate_name},
    display::{self, Record, harmless, quoted},
    domains,
    error::{Error, Kind, Result},
    ethereum::{Snapshot, Target},
    identity,
    inputs::{self, Wallet},
    invalid, ipfs, json, lean,
    lean::runtime::read_runtime,
    library,
    models::{self, Rule},
    need, predicate, project,
    project::Terms,
    property_dag, proving,
    resolver::{self, Observed, Proof},
    sys, toolchain,
    verifier::{Claim, MAX_BATCH, Verdict},
    world::{Real, World},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

/// A verdict and its line for scripts.
type Outcome = (Verdict, String);

fn word(verdict: Verdict) -> &'static str {
    match verdict {
        Verdict::Pass => "PASS",
        Verdict::Fail => "FAIL",
        Verdict::Unknown => "UNKNOWN",
    }
}

/// FAIL takes precedence over UNKNOWN, then PASS.
fn status(verdicts: impl IntoIterator<Item = Verdict>) -> i32 {
    let found: BTreeSet<_> = verdicts.into_iter().collect();
    if found.contains(&Verdict::Fail) {
        1
    } else if found.contains(&Verdict::Unknown) || found.is_empty() {
        2
    } else {
        0
    }
}

/// Show ./a//b as a/b, like all paths in messages.
fn path(text: &str) -> PathBuf {
    let short: PathBuf = Path::new(text).components().filter(|part| *part != Component::CurDir).collect();
    if short.as_os_str().is_empty() { ".".into() } else { short }
}

fn cid_of_any_kind(text: &str) -> bool {
    valid(text, Codec::Raw) || valid(text, Codec::Dag)
}

/// Whether this names a whole catalog by its domain.
fn is_domain(reference: &str) -> bool {
    reference.contains('.') && !reference.contains('/')
}

fn publish(world: &dyn World, label: &str, data: &[u8]) -> Result<String> {
    let key = world.put(data, Codec::Raw)?;
    world.progress(&format!("{label} {key} ({} bytes)", data.len()));
    Ok(key)
}

fn publish_proof(world: &dyn World, prop: &str, args: &Args, using: &[(usize, String)]) -> Result<String> {
    let (runtime, source) = (path(args.need("RUNTIME")?), path(args.need("--lean")?));
    let (code, block) = proving::compile_proof(&world.rule(prop)?, &runtime, &source, using)?;
    let proof = publish(world, "proof", &block)?;
    let index = ipfs::announce(prop, &hex(&sha256(&code)), &proof)?;
    world.progress(&format!(
        "Proof index snapshot · export ETHOTYPE_INDEXES={index}\n\
         To give it to every reader of your catalog, set indexes = [\"{index}\"] above [properties]."
    ));
    Ok(proof)
}

/// The value of --proof, a CID or a file. The file is read before anything else happens.
/// For a check, a file that does not exist is a wrong command line: nothing was checked, so UNKNOWN would mislead.
fn proof_source(args: &Args, check: bool) -> Result<Option<Proof>> {
    let Some(text) = args.get("--proof") else { return Ok(None) };
    if text.is_empty() {
        return Err(args.command.error("Empty --proof argument. Supply a local .pcc file or raw proof CID"));
    }
    if valid(text, Codec::Raw) {
        return Ok(Some(Proof::Cid(text.into())));
    }
    if valid(text, Codec::Dag) {
        return Err(args.command.error("Expected a raw proof CID or a local .pcc file"));
    }
    let source = path(text);
    if !source.is_file() {
        let text = format!("No proof file at {}. Supply a local .pcc file or raw proof CID", source.display());
        return Err(if check { args.command.error(&text) } else { invalid!("{text}") });
    }
    let block = sys::read_limited(&source, ipfs::MAX_BLOCK)?.filter(|block| !block.is_empty());
    Ok(Some(Proof::Block(block.ok_or_else(|| invalid!("Empty proof file or block exceeds 1 MiB"))?)))
}

fn prepare(world: &dyn World, args: &Args) -> Result {
    let out = path(args.need("--out")?);
    need!(!sys::present(&out), "Refusing to overwrite {}", out.display());
    let proof = proof_source(args, false)?;
    let code = read_runtime(&path(args.need("RUNTIME")?))?;
    let (prop, local) = resolve(world, args.need("PROPERTY")?, false)?;
    let rule = read_rule(world, &prop, local)?;
    let (paths, names) = inputs::split(&inputs::names(&rule)?);
    need!(
        paths.is_empty() && !names.is_empty(),
        "Preparation requires a single runtime and scalar inputs. Use ethotype check instead"
    );
    world.require()?;
    world.progress("Checking the proof and extracted predicate with Lean…");
    let mut packet = None;
    resolver::resolve(world, &prop, &rule, std::slice::from_ref(&code), proof.as_ref(), &mut |claims| {
        let [claim] = &claims[..] else { return Ok(true) };
        match world.prepare(&prop, &code, claim) {
            Ok(data) => packet = Some(data),
            Err(err) if proof.is_some() || matches!(err.kind, Kind::Os | Kind::Timeout) => return Err(err),
            Err(_) => {}
        }
        Ok(packet.is_none())
    })?;
    let packet = packet
        .ok_or_else(|| invalid!("No supported proof verified. Try ethotype check or supply --proof CID_OR_FILE"))?;
    sys::create_new(&out, &packet)?;
    world
        .progress(&format!("Saved {} for {prop}. Keep the printed CID for ethotype evaluate --expect.", out.display()));
    world.print(&cid(&packet, Codec::Raw))
}

fn evaluate(world: &dyn World, args: &Args) -> Result<i32> {
    let mut observed = BTreeMap::new();
    for pair in args.all("--input") {
        let (name, value) = pair.split_once('=').unwrap_or_default();
        if name.is_empty() || observed.contains_key(name) {
            return Err(args.command.error("Supply each --input SOURCE=VALUE exactly once"));
        }
        let value = inputs::uint256(value).map_err(|err| args.command.error(&err.text))?;
        observed.insert(name.to_string(), value);
    }
    // As for a check: a file that does not exist is a wrong command line, and no answer about a contract.
    for name in ["FILE", "RUNTIME"] {
        let text = args.need(name)?;
        if !path(text).is_file() {
            return Err(args.command.error(&format!("{text} is not a file")));
        }
    }
    let packet = sys::read_limited(&path(args.need("FILE")?), predicate::MAX_BYTES)?.unwrap_or_default();
    let code = read_runtime(&path(args.need("RUNTIME")?))?;
    let (holds, prop) = predicate::evaluate(&packet, args.need("--expect")?, &code, &observed)?;
    let verdict = if holds { Verdict::Pass } else { Verdict::Fail };
    world.print(&format!("{} {prop}", word(verdict)))?;
    Ok(status([verdict]))
}

fn is_address(text: &str) -> bool {
    text.strip_prefix("0x").is_some_and(|hex| hex.len() == 40 && hex.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// An address on the chain, or a file with runtime bytecode.
fn target_of(text: &str) -> Result<Target> {
    if is_address(text) {
        return Ok(Target::Address(text.into()));
    }
    need!(Path::new(text).is_file(), "{text} is neither a contract address nor a file with runtime bytecode as hex");
    Ok(Target::File(path(text)))
}

fn shown(target: &Target) -> String {
    match target {
        Target::Address(address) => address.clone(),
        Target::File(path) => path.display().to_string(),
    }
}

/// What the user supplied for a check.
#[derive(Clone, Copy)]
struct Given<'a> {
    /// The name of the rule.
    reference: Option<&'a str>,
    /// The domain that a saved choice came from.
    source: Option<&'a str>,
    wallet: &'a Wallet,
    proof: Option<&'a Proof>,
}

/// One rule to check.
struct Question<'a> {
    world: &'a dyn World,
    prop: &'a str,
    rule: Rule,
    given: Given<'a>,
}

impl<'a> Question<'a> {
    fn new(world: &'a dyn World, prop: &'a str, local: Option<Rule>, given: Given<'a>) -> Result<Self> {
        Ok(Self { world, prop, rule: local.map_or_else(|| world.rule(prop), Ok)?, given })
    }

    /// The labels of the wallet inputs that this rule needs.
    fn labels(&self) -> Result<Vec<String>> {
        let names = inputs::names(&self.rule)?;
        Ok(names.iter().filter_map(|name| name.strip_prefix("wallet:")).map(String::from).collect())
    }

    /// Refuse inputs that the rule does not read.
    fn exact(&self) -> Result {
        let labels = self.labels()?;
        need!(
            self.given.wallet.keys().all(|name| labels.contains(name)),
            "Unexpected wallet input. Check ethotype show for the required names"
        );
        Ok(())
    }

    /// Unverified evidence. Proofs in this directory come first, then published ones. Returns the domain of a
    /// saved choice if its catalog was needed to find proofs and could not be read.
    fn candidates(
        &self,
        codes: &[Vec<u8>],
        visit: &mut dyn FnMut(Vec<Claim>) -> Result<bool>,
    ) -> Result<Option<&'a str>> {
        if let ([code], None) = (codes, self.given.proof) {
            for (path, proof) in self.world.saved(self.given.reference.unwrap_or(self.prop), code) {
                let name = display::filename(&path);
                // A proof here can name a library, which is fetched like the blocks of a model.
                let claim = match resolver::claim(self.world, &self.rule, proof) {
                    Ok(claim) => claim,
                    Err(err) => {
                        self.world.progress(&format!("Leaving out {name}. {err}"));
                        continue;
                    }
                };
                self.world.progress(&format!("Checking {name} with Lean…"));
                if !visit(vec![claim])? {
                    return Ok(None);
                }
            }
        }
        match self.given.proof {
            Some(Proof::Block(_)) => {}
            Some(Proof::Cid(_)) => self.world.progress("Fetching this proof from IPFS…"),
            None => self.world.progress("Looking for a published proof…"),
        }
        // Whether one of the published proofs gave an answer.
        let mut published = || {
            let mut done = false;
            resolver::resolve(self.world, self.prop, &self.rule, codes, self.given.proof, &mut |claims| {
                self.world.progress("Checking the proof with Lean…");
                done = !visit(claims)?;
                Ok(!done)
            })?;
            Ok::<_, Error>(done)
        };
        // What this search asks. With the user's own indexes or many catalogs, that is not every remembered index.
        let asked = self.world.sources();
        let first = published();
        let (Some(domain), None) = (self.given.source, self.given.proof) else { return first.map(|_| None) };
        // An index that cannot be read is no answer yet, if the catalog of this choice names another one.
        let failed = match (first, &asked) {
            (Ok(true), _) => return Ok(None),
            (Ok(false), _) => None,
            (Err(err), Ok(_)) if err.kind == Kind::Ipfs => Some(err),
            (Err(err), _) => return Err(err),
        };
        let asked = asked.unwrap_or_default();
        // The catalog that the choice was saved from says where its proofs are. This machine may never have read
        // it, or it names another index by now. Only its indexes count. The rule stays the saved one.
        self.world.progress(&format!("Reading the catalog of {domain}…"));
        let read = catalog::indexes(self.world, domain);
        let news = read.as_ref().is_ok_and(|named| named.iter().any(|index| !asked.contains(index)));
        match (failed, read) {
            (_, Ok(_)) if news => published().map(|_| None),
            (Some(err), _) => Err(err),
            (None, Ok(_)) => Ok(None),
            (None, Err(_)) => Ok(Some(domain)),
        }
    }

    /// One outcome per snapshot. record receives what is known about the first one.
    fn verdicts(&self, snapshots: &[Snapshot], record: &mut Record) -> Result<Vec<Outcome>> {
        let (world, first) = (self.world, &snapshots[0]);
        let names = inputs::names(&self.rule)?;
        let Observed { codes, addresses, rows } = resolver::observe(world, snapshots, &names, self.given.wallet)?;
        record.observed = Some(display::observations(world, first, &rows[0], &names));
        need!(
            codes.len() == 1 || !matches!(self.given.proof, Some(Proof::Block(_))),
            "Local proof files support one runtime. Linked proofs need IPFS discovery"
        );
        let provenance = world.provenance(first);
        let (mut attempted, mut results) = (false, vec![]);
        let unread = self.candidates(&codes, &mut |claims| {
            attempted = true;
            world.require()?;
            let verdicts = world.verify(self.prop, &codes, &rows, &claims)?;
            need!(verdicts.len() == rows.len(), "Expected one verdict per target");
            if verdicts.contains(&Verdict::Unknown) {
                return Ok(true);
            }
            let mut cids: Vec<_> = claims.iter().map(|claim| cid(&claim.proof, Codec::Raw)).collect();
            let proof = cids.pop().unwrap_or_default();
            let mut details = format!("{provenance} proof={proof} runtime_sha256={}", hex(&sha256(&codes[0])));
            if let Some(hash) = &first.block_hash {
                details += &format!(" block_hash={hash}");
            }
            for (verdict, row) in verdicts.iter().zip(&addresses) {
                let mut line = format!("{} {details}", word(*verdict));
                if !cids.is_empty() {
                    line += &format!(" codes={} components={}", row.join(","), cids.join(","));
                }
                results.push((*verdict, line));
            }
            record.verdict = word(verdicts[0]).into();
            record.proof = Some(proof);
            if !cids.is_empty() {
                (record.components, record.codes) = (cids, addresses[0].clone());
            }
            Ok(false)
        })?;
        if !results.is_empty() {
            return Ok(results);
        }
        let unread = unread.map(|domain| format!(" The catalog of {domain} could not be read."));
        let reason = if self.given.proof.is_some() {
            "The supplied proof is not valid for this contract and rule.".into()
        } else if attempted {
            let refused = "No valid proof found for this contract and rule. Lean refused the ones that exist.";
            format!("{refused}{}", unread.unwrap_or_default())
        } else {
            // Without an index nothing was looked up. That is not the same as nothing found, and the user can change it.
            let mut reason = match (world.indexed()?, unread) {
                (true, unread) => {
                    format!("No published proof found for this contract and rule.{}", unread.unwrap_or_default())
                }
                (false, unread) => {
                    let advice = " Name the rule as DOMAIN/NAME, or use --proof CID_OR_FILE.".to_string();
                    format!(
                        "No proof can be found without a catalog that says where proofs are, or a proof file.{}",
                        unread.unwrap_or(advice)
                    )
                }
            };
            if let Some(name) = self.given.reference.filter(|name| content::slug(name)) {
                let chain = record.target.is_empty() || record.target.starts_with("0x");
                let file = if chain { "FILE".into() } else { display::shell(&record.target) };
                reason += &format!(" To prove it yourself, run ethotype prove {name} {file}");
            }
            reason
        };
        let line = harmless(&format!("UNKNOWN {provenance} {reason}"));
        record.verdict = "UNKNOWN".into();
        record.reason = Some(reason);
        Ok(vec![(Verdict::Unknown, line); rows.len()])
    }

    /// quiet leaves the words of the catalog to the caller.
    fn verdict(&self, snapshot: &Snapshot, record: &mut Record, quiet: bool) -> Result<Outcome> {
        let about = library::about(self.prop).filter(|_| !quiet);
        if let Some((source, note)) = &about
            && let Some(summary) = note.get("summary")
        {
            self.world.progress(&format!("{}  ({source})", quoted(summary)));
        }
        let outcome = self.verdicts(std::slice::from_ref(snapshot), record)?.swap_remove(0);
        let fail = about.as_ref().and_then(|(_, note)| note.get("fail"));
        if let Some(text) = fail.filter(|_| outcome.0 == Verdict::Fail) {
            self.world.progress(&quoted(text));
        }
        Ok(outcome)
    }
}

/// Check one rule for one target.
fn check(
    world: &dyn World,
    prop: &str,
    local: Option<Rule>,
    target: &Target,
    given: Given,
    machine: bool,
) -> Result<i32> {
    let people = world.terminal() && !machine;
    let mut record = Record { property: prop.into(), target: shown(target), ..Record::default() };
    if matches!(target, Target::Address(_)) {
        world.progress("Reading the contract from Ethereum…");
    }
    let outcome = world.subject(target).and_then(|snapshot| {
        let question = Question::new(world, prop, local, given)?;
        question.exact()?;
        question.verdict(&snapshot, &mut record, people)
    });
    let (verdict, line) = match outcome {
        Err(err) if machine => {
            (record.verdict, record.reason) = ("UNKNOWN".into(), Some(err.text));
            (Verdict::Unknown, String::new())
        }
        other => other?,
    };
    world.print(&if machine {
        record.json()
    } else if people {
        record.answer(given.reference.unwrap_or(prop), library::about(prop).as_ref())
    } else {
        line
    })?;
    Ok(status([verdict]))
}

/// Check one rule for several deployments of the same code.
fn check_batch(world: &dyn World, prop: &str, local: Option<Rule>, targets: &[Target], given: Given) -> Result<i32> {
    need!(targets.len() <= MAX_BATCH, "A batch accepts at most 100 addresses");
    let question = Question::new(world, prop, local, Given { reference: None, ..given })?;
    question.exact()?;
    let mut snapshots = vec![world.subject(&targets[0])?];
    for target in &targets[1..] {
        snapshots.push(world.at(&snapshots[0], &shown(target))?);
    }
    let outcomes = question.verdicts(&snapshots, &mut Record::default())?;
    for (target, (_, line)) in targets.iter().zip(&outcomes) {
        world.print(&format!("{} {line}", shown(target)))?;
    }
    Ok(status(outcomes.into_iter().map(|(verdict, _)| verdict)))
}

/// Check every rule of a catalog, or of this directory without a source.
fn check_all(world: &dyn World, source: Option<&str>, target: &Target, wallet: &Wallet) -> Result<i32> {
    let mut terms = if source.is_none() { local_terms(world, true)? } else { None };
    let entries = match &terms {
        Some(terms) => world.described(terms)?.entries,
        None => catalog::load(world, source, false)?.entries,
    };
    let sources = if source.is_none() && terms.is_none() { saved_sources(world) } else { BTreeMap::new() };
    let snapshot = world.subject(target)?;
    let mut used = BTreeSet::new();
    let mut results: BTreeMap<&str, Outcome> = BTreeMap::new();
    for (label, prop) in &entries {
        if !results.contains_key(prop.as_str()) {
            let mut ask = || {
                let local = terms.as_mut().and_then(|terms| terms.remove(label));
                let source = sources.get(label).map(String::as_str);
                let given = Given { reference: Some(label), source, wallet, proof: None };
                let question = Question::new(world, prop, local, given)?;
                used.extend(question.labels()?);
                question.verdict(&snapshot, &mut Record::default(), false)
            };
            let outcome = ask().unwrap_or_else(|err| {
                (Verdict::Unknown, harmless(&format!("UNKNOWN {} {err}", world.provenance(&snapshot))))
            });
            results.insert(prop, outcome);
        }
        world.print(&format!("{label} {} property={prop}", results[prop.as_str()].1))?;
    }
    need!(wallet.keys().all(|name| used.contains(name)), "Unused wallet input in catalog check");
    Ok(status(results.into_values().map(|(verdict, _)| verdict)))
}

/// The rules of this directory, from a saved copy or an author project.
fn local_terms(world: &dyn World, build: bool) -> Result<Option<Terms>> {
    if let Some(saved) = bundle::read(world.folder())? {
        library::remember_copy(world.folder())?;
        return Ok(Some(saved));
    }
    if world.authored()? { world.terms(build).map(Some) } else { Ok(None) }
}

fn listing(world: &dyn World, source: Option<&str>) -> Result<Catalog> {
    if source.is_none()
        && let Some(terms) = local_terms(world, false)?
    {
        return world.described(&terms);
    }
    catalog::load(world, source, true)
}

/// A property CID, and the rule itself if this directory has it. Compiles the author's own rules if needed.
fn resolve(world: &dyn World, reference: &str, browse: bool) -> Result<(String, Option<Rule>)> {
    if content::slug(reference)
        && !cid_of_any_kind(reference)
        && let Some(mut terms) = local_terms(world, true)?
    {
        let Some(rule) = terms.remove(reference) else {
            let hint = suggestion(reference, terms.keys().map(String::as_str));
            return Err(invalid!("No property named {reference} in ethotype.toml.{hint} Try ethotype list"));
        };
        return Ok((identity::property_id(&rule)?, Some(rule)));
    }
    need!(!is_domain(reference), "Choose a property from ethotype list {reference}, then use {reference}/NAME");
    Ok((catalog::lookup(world, reference, browse)?, None))
}

/// The domains that the choices in ethotype.toml were saved from, by their names. ethotype add writes them.
fn saved_sources(world: &dyn World) -> BTreeMap<String, String> {
    let file = world.folder().join(catalog::FILE);
    if file.is_file() { catalog::local(&file).map(|(_, sources)| sources).unwrap_or_default() } else { BTreeMap::new() }
}

fn read_rule(world: &dyn World, key: &str, local: Option<Rule>) -> Result<Rule> {
    if let Some(rule) = local {
        return Ok(rule);
    }
    need!(valid(key, Codec::Dag), "Expected a property CID. Try ethotype list CATALOG_CID to select a property");
    world.rule(key)
}

fn publish_rules(world: &dyn World, rules: &BTreeMap<String, Rule>) -> Result {
    // Check every expression and its CID before pinning any block.
    let (mut blocks, mut required) = (vec![], vec![]);
    for (key, rule) in rules {
        let block = identity::predicate(rule)?;
        need!(cid(&block, Codec::Dag) == *key, "Rule differs from catalog");
        world.inspect(rule, None)?;
        blocks.push((rule, block));
        let model = models::select(rule)?;
        if !required.contains(&model) {
            required.push(model);
        }
    }
    property_dag::publish_definitions(&|data, codec| world.put(data, codec), &required)?;
    for (rule, block) in blocks {
        world.put(rule, Codec::Raw)?;
        world.put(&block, Codec::Dag)?;
    }
    Ok(())
}

fn publish_catalog(
    world: &dyn World,
    source: &Catalog,
    rules: &BTreeMap<String, Rule>,
    domain: Option<&str>,
    expected: Option<&str>,
) -> Result<String> {
    if let Some(domain) = domain {
        domains::name(domain)?;
    }
    let raw = source.raw();
    let keys: BTreeSet<_> = source.entries.values().collect();
    need!(keys.into_iter().eq(rules.keys()), "Missing or unexpected catalog entries");
    need!(expected.is_none_or(|expected| cid(&raw, Codec::Raw) == expected), "Catalog differs from the reviewed build");
    publish_rules(world, rules)?;
    let key = publish(world, "catalog", &raw)?;
    if let Some(domain) = domain {
        world.progress(&domains::record(domain, &key)?);
    }
    Ok(key)
}

/// The rule or one of its definitions as Lean prints it.
fn render(world: &dyn World, key: &str, rule: &Rule, definition: Option<&str>) -> Result<String> {
    world.require()?;
    world.progress("Checking the rule with Lean…");
    // The author chooses the names in a rule, even PASS.
    let text = quoted(&world.inspect(rule, definition)?);
    Ok(format!("{text}\n\nProperty     {key}\nDefinitions  {}", identity::model_cid(models::select(rule)?)))
}

fn show(world: &dyn World, reference: &str, definition: Option<&str>) -> Result {
    if definition.is_none() && (is_domain(reference) || valid(reference, Codec::Raw)) {
        world.print(&display::listing(&listing(world, Some(reference))?, Some(reference), world.terminal()))?;
        world.progress(&format!("Read one of these rules with ethotype show {reference}/NAME."));
        return Ok(());
    }
    let (key, local) = resolve(world, reference, true)?;
    let rule = read_rule(world, &key, local)?;
    world.print(&display::overview(&rule, reference, library::about(&key).as_ref())?)?;
    world.print(&format!("\n{}", render(world, &key, &rule, definition)?))
}

fn fetch(world: &dyn World, args: &Args) -> Result {
    let reference = args.need("PROPERTY")?;
    let export = ["--raw", "--predicate", "--definitions"].iter().any(|kind| args.has(kind));
    if !export && !valid(reference, Codec::Raw) {
        return fetch_copy(world, args, reference);
    }
    need!(!args.has("--out"), "--out names a property directory. Redirect block output with > FILE");
    let (key, local) = resolve(world, reference, true)?;
    let get = |key: &str, limit: usize| world.get(key, limit);
    let (data, file) = if args.has("--predicate") {
        (read_rule(world, &key, local)?.to_vec(), "predicate.expr")
    } else if args.has("--definitions") {
        (
            local.map_or_else(|| property_dag::definitions(&get, &key), |rule| bundle::definitions(&rule))?,
            "definitions.ndjson",
        )
    } else {
        let data = local.map_or_else(|| get(&key, ipfs::MAX_BLOCK), |rule| identity::predicate(&rule))?;
        (data, if valid(&key, Codec::Dag) { "property.cbor" } else { "block.bin" })
    };
    if !world.terminal() {
        return world.write(&data);
    }
    world.print(&format!(
        "Read {} bytes for {key}. No file saved.\nTo save the bytes, append > {file} to the command.",
        data.len()
    ))
}

/// Save a rule in a new directory.
fn fetch_copy(world: &dyn World, args: &Args, reference: &str) -> Result {
    let short = reference.rsplit('/').next().unwrap_or_default();
    let name = if cid_of_any_kind(reference) { "property" } else { short };
    let out = world.folder().join(path(args.get("--out").unwrap_or(short)));
    validate_name(name)?;
    need!(!sys::present(&out), "Refusing to overwrite {}. Choose a new directory with --out DIR", out.display());
    let (key, local) = resolve(world, reference, false)?;
    let known = local.is_some();
    let rule = read_rule(world, &key, local)?;
    let overview = display::overview(&rule, name, library::about(&key).as_ref())?;
    let text = format!("{overview}\n\n{}", render(world, &key, &rule, None)?);
    world.progress("Checking the linked model definitions…");
    let get = |key: &str, limit: usize| world.get(key, limit);
    let export = if known { None } else { Some(property_dag::definitions(&get, &key)?) };
    bundle::save(&out, name, &key, &rule, &text, export)?;
    library::remember_copy(&out)?;
    let absolute = fs::canonicalize(&out).map_err(|err| Error::file(&out, err))?;
    world.print(&format!(
        "Saved {key} in {}\nRead {} or run ethotype show {name} inside the directory.",
        absolute.display(),
        out.join("statement.txt").display()
    ))
}

/// Save a choice from a domain in ethotype.toml, or adopt its new version.
fn track(world: &dyn World, reference: &str, update: bool, expected: Option<&str>) -> Result {
    let (domain, label) = reference.split_once('/').ok_or_else(|| invalid!("Expected domain/name"))?;
    domains::name(domain)?;
    validate_name(label)?;
    let file = world.folder().join(catalog::FILE);
    need!(!bundle::saved(world.folder())? && !world.authored()?, "Use a separate directory for saved choices");
    let (existing, sources) = if file.exists() { catalog::local(&file)? } else { Default::default() };
    if update {
        need!(
            sources.get(label).is_some_and(|source| source == domain),
            "No tracked property {reference}. Run ethotype add {reference} first"
        );
    } else {
        need!(!existing.contains_key(label), "{label} already exists in ethotype.toml. Try ethotype outdated");
    }
    let key = catalog::lookup(world, reference, false)?;
    need!(expected.is_none_or(|expected| key == expected), "The published property differs from the reviewed CID");
    let rule = read_rule(world, &key, None)?;
    world.progress("Checking the property in Lean before saving…");
    world.inspect(&rule, None)?;
    catalog::edit(&file, domain, label, &key, update)?;
    let absolute = std::path::absolute(&file)?;
    world.progress(&format!("Saved {label} at this version in {}. Only the reference was saved.", absolute.display()));
    world.print(&format!("{label} {key}"))
}

fn outdated(world: &dyn World) -> Result {
    let (entries, sources) = catalog::local(&world.folder().join(catalog::FILE))?;
    let mut snapshots = BTreeMap::new();
    for (label, domain) in &sources {
        if !snapshots.contains_key(domain) {
            snapshots.insert(domain, catalog::load(world, Some(domain), false)?.entries);
        }
        let (old, new) = (&entries[label], snapshots[domain].get(label));
        if new != Some(old) {
            world.print(&format!("{domain}/{label} {old} -> {}", new.map_or("removed", String::as_str)))?;
        }
    }
    Ok(())
}

/// ethotype check
fn check_command(world: &dyn World, args: &Args) -> Result<i32> {
    let usage = |text: &str| args.command.error(text);
    let wallet = inputs::wallet_values(&args.all("--input")).map_err(|err| usage(&err.text))?;
    let (fixed, runtime) = (args.get("--catalog"), args.get("--runtime"));
    let whole = args.has("--local") || fixed.is_some();
    let mut words = args.all("inputs");
    if words.len() != usize::from(!whole) + usize::from(runtime.is_none()) {
        return Err(usage("Expected a rule and a target, which is an address or a file with runtime bytecode"));
    }
    let runtime = runtime.map(|file| path(file).display().to_string());
    let target = runtime.or_else(|| words.pop()).unwrap_or_default();
    let reference = words.pop();
    if fixed.is_some_and(|key| !valid(key, Codec::Raw)) {
        return Err(usage("Expected a catalog CID"));
    }
    let every = whole || reference.as_deref().is_some_and(is_domain);
    let also = args.all("--also");
    if !also.is_empty() && (every || !target.starts_with("0x") || !also.iter().all(|address| is_address(address))) {
        return Err(usage("--also requires one property and deployed addresses"));
    }
    if args.has("--json") && (every || !also.is_empty()) {
        return Err(usage("--json currently supports one property and one target"));
    }
    let reference = match reference {
        Some(reference) if !every => reference,
        domain => {
            if args.has("--proof") {
                return Err(usage("--proof requires a single property"));
            }
            let target = target_of(&target).map_err(|err| usage(&err.text))?;
            return check_all(world, fixed.or(domain.as_deref()), &target, &wallet);
        }
    };
    let proof = proof_source(args, true)?;
    // A name that is neither an address nor a file is a wrong command line. Nothing was checked.
    let target = target_of(&target).map_err(|err| usage(&err.text))?;
    let (prop, local) = resolve(world, &reference, false)?;
    need!(valid(&prop, Codec::Dag), "Expected a property CID. Use --catalog for a catalog CID");
    let sources = if local.is_none() { saved_sources(world) } else { BTreeMap::new() };
    let source = sources.get(&reference).map(String::as_str);
    let given = Given { reference: Some(&reference), source, wallet: &wallet, proof: proof.as_ref() };
    if also.is_empty() {
        return check(world, &prop, local, &target, given, args.has("--json"));
    }
    let targets: Vec<_> = [target].into_iter().chain(also.into_iter().map(Target::Address)).collect();
    check_batch(world, &prop, local, &targets, given)
}

/// ethotype publish and its nested commands
fn publish_command(world: &dyn World, args: &Args) -> Result {
    let kind = args.command.name.strip_prefix("publish ");
    if kind == Some("property") {
        validate_name(args.need("NAME")?)?;
    }
    if !args.outer.is_empty() {
        return Err(commands::find("publish")
            .error("Use project flags with bare publish, or put --domain after publish catalog."));
    }
    world.publisher()?;
    let key = match kind {
        None => {
            let mut terms = world.terms(false)?;
            let source = world.described(&terms)?;
            let rules = source.entries.iter().filter_map(|(name, key)| Some((key.clone(), terms.remove(name)?)));
            publish_catalog(world, &source, &rules.collect(), args.get("--domain"), args.get("--expect"))?
        }
        Some("property") => {
            let rule = world.terms(false)?.remove(args.need("NAME")?);
            let rule = rule.ok_or_else(|| invalid!("Expected a built property name from ethotype list"))?;
            let key = identity::property_id(&rule)?;
            publish_rules(world, &BTreeMap::from([(key.clone(), rule)]))?;
            key
        }
        Some("catalog") => {
            let file = path(args.get("FILE").unwrap_or(catalog::FILE));
            let source = catalog::described(&world.folder().join(file))?;
            let mut rules = BTreeMap::new();
            for key in source.entries.values().collect::<BTreeSet<_>>() {
                rules.insert(key.clone(), world.rule(key)?);
            }
            publish_catalog(world, &source, &rules, args.get("--domain"), None)?
        }
        Some(_) => {
            let (prop, _) = resolve(world, args.need("PROPERTY")?, false)?;
            let mut using = vec![];
            for spec in args.all("--using") {
                let wrong = || invalid!("Expected INDEX:PROPERTY, with index 0–8");
                let (index, reference) = spec.split_once(':').filter(|(_, name)| !name.is_empty()).ok_or_else(wrong)?;
                let index = (0..=8).find(|known: &usize| known.to_string() == index).ok_or_else(wrong)?;
                using.push((index, resolve(world, reference, false)?.0));
            }
            publish_proof(world, &prop, args, &using)?
        }
    };
    world.print(&key)
}

fn main(world: &dyn World, args: &Args) -> Result<i32> {
    let file = world.folder().join(catalog::FILE);
    match args.command.name {
        "setup" => toolchain::setup()?,
        "init" if args.has("--index") => world.print(&ipfs::init_index()?)?,
        "init" => project::init()?,
        "build" => {
            need!(file.is_file(), "No ethotype.toml here. Run ethotype init in a new directory or enter your project.");
            world.require()?;
            let key = project::build(false)?;
            world.print(&if world.terminal() { format!("Catalog {key}") } else { key })?;
        }
        "env" => {
            world.require()?;
            return lean::env(&path(args.need("FILE.lean")?));
        }
        "prepare" => prepare(world, args)?,
        "evaluate" => return evaluate(world, args),
        "prove" => {
            let reference = args.need("PROPERTY")?;
            let (key, local) = resolve(world, reference, false)?;
            let rule = read_rule(world, &key, local)?;
            let (source, out) = (args.get("--lean").map(path), args.get("--out").map(path));
            let runtime = path(args.need("RUNTIME")?);
            proving::prove(&key, &rule, &runtime, source.as_deref(), out.as_deref(), reference)?;
        }
        "id" => {
            let (key, _) = resolve(world, args.need("PROPERTY")?, false)?;
            need!(valid(&key, Codec::Dag), "Expected a property name or property CID");
            world.print(&key)?;
        }
        "list" => {
            let source = args.get("DOMAIN_OR_CID");
            let text = if args.has("--all") || source.is_none() && !file.exists() {
                let data = library::overview();
                if args.has("--json") { json::canonical(&data.json()) } else { display::library_overview(&data) }
            } else {
                let found = listing(world, source)?;
                if args.has("--json") {
                    json::canonical(&serde_json::json!(found.entries))
                } else {
                    display::listing(&found, source, world.terminal())
                }
            };
            world.print(&text)?;
        }
        "show" => show(world, args.need("PROPERTY")?, args.get("--print"))?,
        "fetch" => fetch(world, args)?,
        "add" | "update" => {
            let expected = args.get("--expect");
            if expected.is_some_and(|key| !valid(key, Codec::Dag)) {
                return Err(args
                    .command
                    .error("--expect requires a property CID. Review it with ethotype show DOMAIN/NAME."));
            }
            track(world, args.need("DOMAIN/NAME")?, args.command.name == "update", expected)?;
        }
        "outdated" => outdated(world)?,
        "check" => return check_command(world, args),
        _ => publish_command(world, args)?,
    }
    Ok(0)
}

/// Report every failure in one line, with the exit codes scripts rely on.
pub fn run(args: &[String]) -> i32 {
    lean::tool(args).unwrap_or_else(|| run_in(&Real, args))
}

fn run_in(world: &dyn World, args: &[String]) -> i32 {
    let result = commands::parse(args).and_then(|args| args.map_or(Ok(0), |args| main(world, &args)));
    let err = match result {
        Ok(status) => return status,
        Err(err) => err,
    };
    if err.kind == Kind::Usage {
        // It can repeat words of the command line, such as the name of a file.
        world.progress(&harmless(&err.text));
        return commands::USAGE_ERROR;
    }
    let (command, options) = args.split_first().map_or(("", args), |(command, options)| (command.as_str(), options));
    let printed = if !["check", "evaluate"].contains(&command) {
        world.progress(&format!("ERROR {err}"));
        return 2;
    } else if options.iter().any(|option| option == "--json") {
        world.print(&json::canonical(&serde_json::json!({"verdict": "UNKNOWN", "reason": err.text})))
    } else {
        world.print(&harmless(&format!("UNKNOWN {err}")))
    };
    if let Err(lost) = printed {
        world.progress(&format!("ERROR {lost}"));
    }
    2
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        catalog::Note,
        models::deflate,
        verifier::Verdict::{Fail, Pass, Unknown},
        world::fake::Fake,
    };
    use serde_json::{Value, json};

    const TERM: &str = "predicate-v1\nc Demo.Code\nc True\nl 0 1\n";
    const DOMAIN: &str = "example.org";
    /// What a check says if no proof index is known.
    const NOWHERE: &str = "No proof can be found without a catalog that says where proofs are, or a proof file. \
                           Name the rule as DOMAIN/NAME, or use --proof CID_OR_FILE.";
    const FIRST: &str = "0x0101010101010101010101010101010101010101";
    const SECOND: &str = "0x0202020202020202020202020202020202020202";

    fn term() -> Rule {
        Rule::plain(TERM)
    }

    fn other() -> Rule {
        Rule::plain(TERM.replace("True", "False"))
    }

    fn key(rule: &Rule) -> String {
        identity::property_id(rule).unwrap()
    }

    /// The exit status and what the command printed on stdout and stderr.
    fn run(world: &Fake, args: &[&str]) -> (i32, String, String) {
        let args: Vec<_> = args.iter().map(|arg| arg.to_string()).collect();
        let status = run_in(world, &args);
        (status, world.printed(), world.err.take())
    }

    /// A project with one rule, a runtime file and a proof file.
    fn project() -> (Fake, String, String) {
        let mut world = Fake::new();
        world.terms = Some(Terms::from([("rule".into(), term())]));
        let (code, proof) = (world.file("one.hex", "0x00"), world.file("proof.pcc", "example"));
        (world, code, proof)
    }

    fn contract(world: &mut Fake, address: &str, code: &[u8]) {
        let mut snapshot = Snapshot::local(code.into());
        snapshot.address = Some(address.into());
        snapshot.block = Some("0x7".into());
        snapshot.block_hash = Some("0xef".into());
        world.contracts.insert(address.into(), snapshot);
    }

    fn catalog(entries: &[(&str, &str)]) -> Catalog {
        let entries = entries.iter().map(|(name, key)| (name.to_string(), key.to_string())).collect();
        Catalog { entries, notes: BTreeMap::new(), indexes: vec![] }
    }

    fn describe(world: &mut Fake, note: &[(&str, &str)]) {
        let mut known = catalog(&[("rule", &key(&term()))]);
        let note: Note = note.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
        known.notes.insert("rule".into(), note);
        world.domains.insert(DOMAIN.into(), world.block(&known.raw(), Codec::Raw));
        library::saw(DOMAIN, &known);
    }

    #[test]
    fn overall_status() {
        for (verdicts, expected) in [
            (&[Pass, Unknown, Fail][..], 1),
            (&[Pass, Unknown], 2),
            (&[Pass, Pass], 0),
            // Nothing was checked, so nothing passed.
            (&[], 2),
        ] {
            assert_eq!(status(verdicts.iter().copied()), expected);
        }
    }

    #[test]
    fn a_local_proof_never_triggers_discovery() {
        let (world, code, proof) = project();
        assert_eq!(run(&world, &["check", "rule", "--runtime", &code, "--proof", ""]).0, 64);
        for (verdict, expected) in [(Pass, 0), (Fail, 1), (Unknown, 2)] {
            world.verdicts.borrow_mut().push_back(verdict);
            let args = ["check", "rule", "--runtime", &code, "--proof", &proof, "--json"];
            let (status, out, _) = run(&world, &args);
            assert_eq!((status, out.lines().count()), (expected, 1));
            let result: Value = serde_json::from_str(&out).unwrap();
            assert_eq!(result["verdict"], word(verdict));
            assert_eq!((&result["property"], &result["target"]), (&json!(key(&term())), &json!(code)));
            assert!(result["checker"].is_string());
            if verdict == Unknown {
                assert!(result["reason"].as_str().unwrap().contains("supplied") && result.get("proof").is_none());
            } else {
                assert_eq!(result["proof"], cid(b"example", Codec::Raw));
            }
            let claim = Claim::new(vec![0], term(), b"example".into());
            assert_eq!(world.verified.take(), [(key(&term()), vec![vec![0]], vec![vec![]], vec![claim])]);
        }
        assert!(world.calls.take().is_empty());
    }

    #[test]
    fn a_file_that_does_not_exist_is_no_verdict() {
        let (world, code, proof) = project();
        let missing = format!("{code}.missing");
        // Neither is a malformed address or a folder a target.
        for target in ["absent.hex", "0x1234", "."] {
            for more in [&[][..], &["--json"]] {
                let (status, out, err) = run(&world, &[&["check", "rule", target], more].concat());
                assert_eq!((status, &out[..]), (64, ""), "{target}");
                assert!(err.contains("is neither a contract address nor a file"), "{err}");
            }
        }
        for args in [
            &["check", "rule", &missing][..],
            &["check", "rule", &missing, "--json"],
            &["check", "rule", "--runtime", &missing],
            &["check", "rule", "--runtime", &missing, "--proof", &proof],
            &["check", "rule", &code, "--proof", &missing],
            &["check", "--local", &missing],
            &["evaluate", &missing, &code, "--expect", "x", "--input", "a=1"],
            &["evaluate", &code, &missing, "--expect", "x", "--input", "a=1"],
        ] {
            let (status, out, err) = run(&world, args);
            assert_eq!((status, &out[..]), (64, ""), "{args:?}");
            assert!(err.contains(&missing) && err.contains("--help"), "{err}");
        }
        assert!(world.calls.take().is_empty() && world.verified.take().is_empty());
    }

    #[test]
    fn an_incomplete_check_reports_what_it_knows() {
        let (mut world, code, _) = project();
        let rule = Rule::plain(TERM.replacen("v1", "v1 storage:0", 1));
        world.terms = Some(Terms::from([("rule".into(), rule.clone())]));
        let (status, out, _) = run(&world, &["check", "rule", &code, "--json"]);
        let expected = json!({"property": key(&rule), "target": code, "verdict": "UNKNOWN",
                              "reason": "Cannot observe storage:0"});
        assert_eq!((status, out), (2, json::canonical(&expected) + "\n"));
        assert_eq!(run(&world, &["check", "rule", &code]).1, "UNKNOWN Cannot observe storage:0\n");
    }

    #[test]
    fn people_read_an_answer_and_scripts_one_line() {
        let (mut world, code, proof) = project();
        describe(&mut world, &[("summary", "Is it short?"), ("fail", "It is too long.")]);
        for (verdict, text) in [
            (Pass, "PASS  Yes."),
            (Fail, "FAIL  It is too long."),
            (Unknown, "UNKNOWN  The supplied proof is not valid for this contract and rule."),
        ] {
            for people in [true, false] {
                world.people = people;
                world.verdicts.borrow_mut().push_back(verdict);
                let (code_of, out, err) = run(&world, &["check", "rule", &code, "--proof", &proof]);
                assert_eq!(code_of, status([verdict]));
                if people {
                    assert!(out.contains("Is it short?  (example.org)") && out.contains(&format!("\n{text}\n")));
                    assert!(out.contains(&code) && !err.contains("Is it short?"));
                } else {
                    assert_eq!(out.lines().count(), 1);
                    assert!(out.starts_with(&format!("{} source=runtime", word(verdict))), "{out}");
                    assert!(err.contains("Is it short?"));
                    assert_eq!(err.contains("It is too long."), verdict == Fail);
                }
            }
        }
    }

    #[test]
    fn a_proof_in_this_directory_comes_first() {
        let (mut world, code, _) = project();
        world.saved = vec![("a.rule.pcc".into(), b"saved".into())];
        let published = world.offer(&key(&term()), b"\0", &deflate(b"proof", 9));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 0);
        assert!(out.contains(&format!("proof={}", cid(b"saved", Codec::Raw))), "{out}");
        assert!(world.calls.take().is_empty());
        // An invalid one decides nothing. Published proofs are still tried, and a missing one is no FAIL.
        world.verdicts.borrow_mut().extend([Unknown, Fail]);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 1);
        assert!(out.contains(&format!("proof={published}")));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 2);
        assert!(out.contains("Lean refused"), "{out}");
        // A proof that names a library is left out if the library is nowhere, with the reason. The next one is tried.
        let first = b"proof-v3 PASS 1 - bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu\n";
        world.saved = vec![("a.rule.pcc".into(), deflate(first, 9)), ("b.rule.pcc".into(), b"saved".into())];
        world.verdicts.borrow_mut().push_back(Pass);
        world.verified.take();
        let (status, out, err) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 0);
        assert!(out.contains(&format!("proof={}", cid(b"saved", Codec::Raw))), "{out}");
        assert!(err.contains("Leaving out a.rule.pcc. This proof names a library. Only a rule on a model in"), "{err}");
        assert_eq!(world.verified.take().len(), 1);
        (world.saved, world.proofs) = (vec![], BTreeMap::new());
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        let hint = format!("To prove it yourself, run ethotype prove rule {}", display::shell(&code));
        assert_eq!(
            (status, out),
            (
                2,
                format!(
                    "UNKNOWN source=runtime No published proof found for this contract \
                                               and rule. {hint}\n"
                )
            )
        );
        // Without an index nothing was looked up. The way to prove it stays.
        world.indexed = false;
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.starts_with(&format!("UNKNOWN source=runtime {NOWHERE}")), "{out}");
        assert!(out.ends_with(&format!(" {hint}\n")), "{out}");
    }

    #[test]
    fn a_rule_alone_does_not_say_where_its_proofs_are() {
        let mut world = Fake::new();
        let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
        for people in [false, true] {
            world.people = people;
            let (status, out, _) = run(&world, &["check", &prop, &code]);
            assert_eq!(status, 2);
            assert!(
                out.contains(&format!("UNKNOWN{}{NOWHERE}", if people { "  " } else { " source=runtime " })),
                "{out}"
            );
        }
        let (status, out, _) = run(&world, &["check", &prop, &code, "--json"]);
        let result: Value = serde_json::from_str(&out).unwrap();
        assert_eq!((status, &result["verdict"]), (2, &json!("UNKNOWN")));
        assert!(result["reason"].as_str().unwrap().starts_with(NOWHERE), "{out}");
        assert!(world.verified.take().is_empty());
        // A catalog that was read, the project file or the user names an index. Then the same rule has an answer.
        world.offer(&prop, b"\0", &deflate(b"proof", 9));
        world.verdicts.borrow_mut().push_back(Fail);
        assert_eq!(run(&world, &["check", &prop, &code]).0, 1);
    }

    /// A folder with one choice, the way ethotype add saves it from DOMAIN. Returns its CID and a runtime file.
    fn choice(world: &Fake) -> (String, String) {
        let prop = world.publish(&term());
        world.file(catalog::FILE, format!("[properties]\nrule = {{ cid = \"{prop}\", source = \"{DOMAIN}\" }}\n"));
        (prop, world.file("one.hex", "0x00"))
    }

    /// Let the catalog at DOMAIN name this index. By now it lists another rule under the name of the choice.
    fn name_index(world: &mut Fake, index: Option<&str>) {
        let mut listed = catalog(&[("rule", &key(&other()))]);
        listed.indexes = index.into_iter().map(String::from).collect();
        world.domains.insert(DOMAIN.into(), world.block(&listed.raw(), Codec::Raw));
    }

    #[test]
    fn a_saved_choice_asks_its_source_where_the_proofs_are() {
        // This machine has never read the catalog. The library is in a folder, like for a real command.
        let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
        library::start(Some(cache.path().join("library")));
        let (prop, code) = choice(&world);
        let index = cid(b"index", Codec::Dag);
        name_index(&mut world, Some(&index));
        let proof = world.list(&index, &prop, b"\0", &deflate(b"proof", 9));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
        // Only the index came from the catalog. The rule is the saved one, not what the catalog lists today.
        let asked = world.verified.take();
        assert_eq!((asked.len(), &asked[0].0, &asked[0].3[0].rule), (1, &prop, &term()));
        let calls = world.calls.take();
        let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
        assert_eq!((count("discover"), count("domain")), (2, 1));
        // The next command knows the index and asks nobody.
        library::start(Some(cache.path().join("library")));
        world.verdicts.borrow_mut().push_back(Fail);
        assert_eq!(run(&world, &["check", "rule", &code]).0, 1);
        assert_eq!(world.called("domain"), 0);
        // So does a check of everything in the folder, on a machine that knows nothing.
        library::start(None);
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "--local", &code]);
        assert!(status == 0 && out.starts_with(&format!("rule PASS source=runtime proof={proof} ")), "{out}");
        // Lean still decides. A proof that it refuses is no answer.
        library::start(None);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.contains("Lean refused the ones that exist."), "{out}");
    }

    #[test]
    fn a_source_is_only_asked_if_it_can_help() {
        let (mut world, index) = (Fake::new(), cid(b"index", Codec::Dag));
        let (prop, code) = choice(&world);
        // The catalog names no index. Nothing new to look at, and the answer is the one without a catalog.
        name_index(&mut world, None);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.starts_with(&format!("UNKNOWN source=runtime {NOWHERE}")), "{out}");
        let calls = world.calls.take();
        let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
        assert_eq!((count("discover"), count("domain")), (1, 1));
        // A proof that the user supplies or that a known index lists needs no catalog.
        name_index(&mut world, Some(&index));
        world.list(&index, &prop, b"\0", &deflate(b"listed", 9));
        let supplied = world.file("proof.pcc", "example");
        world.verdicts.borrow_mut().extend([Unknown, Pass]);
        assert_eq!(run(&world, &["check", "rule", &code, "--proof", &supplied]).0, 2);
        let known = world.offer(&prop, b"\0", &deflate(b"known", 9));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.contains(&format!("proof={known}")), "{out}");
        assert_eq!(world.called("domain"), 0);
        // A rule that was not saved from a domain has nobody to ask.
        let alone = world.publish(&other());
        let (status, out, _) = run(&world, &["check", &alone, &code]);
        assert!(status == 2 && out.starts_with("UNKNOWN source=runtime No published proof found"), "{out}");
        assert_eq!(world.called("domain"), 0);
    }

    #[test]
    fn a_saved_choice_asks_its_source_for_what_the_search_left_out() {
        // The machine has read the catalog before, so it remembers the index. The user's own indexes come first,
        // and then a search asks no remembered one.
        let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
        library::start(Some(cache.path().join("library")));
        let (prop, code) = choice(&world);
        let [index, own] = [b"index" as &[u8], b"own"].map(|data| cid(data, Codec::Dag));
        name_index(&mut world, Some(&index));
        let proof = world.list(&index, &prop, b"\0", &deflate(b"proof", 9));
        assert_eq!(catalog::indexes(&world, DOMAIN).unwrap(), std::slice::from_ref(&index));
        library::start(Some(cache.path().join("library")));
        world.calls.take();
        world.chosen = Some(own.clone());
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
        let count = |word: &str| {
            let calls = world.calls.borrow();
            calls.iter().filter(|call| call.starts_with(word)).count()
        };
        assert_eq!((count("discover"), count("domain")), (2, 1));
        world.calls.take();
        // If the catalog names only what the search has asked, nothing is asked twice.
        library::start(Some(cache.path().join("library")));
        world.chosen = Some(format!("{own},{index}"));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.contains("Lean refused the ones that exist."), "{out}");
        let calls = world.calls.take();
        let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
        assert_eq!((count("discover"), count("domain")), (1, 1));
    }

    #[test]
    fn an_index_that_is_gone_does_not_hide_the_source_of_a_choice() {
        // Another catalog, read long ago, named an index that nobody has any more.
        let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
        library::start(Some(cache.path().join("library")));
        let (prop, code) = choice(&world);
        let [index, gone] = [b"index" as &[u8], b"gone"].map(|data| cid(data, Codec::Dag));
        let mut old = catalog(&[("old", &key(&other()))]);
        old.indexes = vec![gone.clone()];
        world.domains.insert("old.example".into(), world.block(&old.raw(), Codec::Raw));
        assert_eq!(catalog::indexes(&world, "old.example").unwrap(), std::slice::from_ref(&gone));
        world.broken = vec![gone];
        let lost = "IPFS proof discovery failed. Retry or use --proof CID_OR_FILE. Could not read proof index.";
        // The catalog of the choice cannot be read either, or names nothing new. Then the first error stands.
        for step in 0..2 {
            library::start(Some(cache.path().join("library")));
            let (status, out, _) = run(&world, &["check", "rule", &code]);
            assert!(status == 2 && out.starts_with(&format!("UNKNOWN {lost}")), "{step} {out}");
            name_index(&mut world, None);
        }
        // It names the index with the proof.
        name_index(&mut world, Some(&index));
        let proof = world.list(&index, &prop, b"\0", &deflate(b"proof", 9));
        library::start(Some(cache.path().join("library")));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
    }

    #[test]
    fn an_unreadable_source_leaves_the_answer_unknown() {
        let unread = format!("The catalog of {DOMAIN} could not be read.");
        let without = "No proof can be found without a catalog that says where proofs are, or a proof file.";
        let mut world = Fake::new();
        let (prop, code) = choice(&world);
        let hint = format!("To prove it yourself, run ethotype prove rule {}", display::shell(&code));
        // The domain does not answer, its catalog is gone, or what it points to is no catalog.
        for step in 0..3 {
            let (status, out, _) = run(&world, &["check", "rule", &code]);
            assert_eq!((status, out), (2, format!("UNKNOWN source=runtime {without} {unread} {hint}\n")), "{step}");
            let (status, out, _) = run(&world, &["check", "rule", &code, "--json"]);
            let result: Value = serde_json::from_str(&out).unwrap();
            assert_eq!((status, &result["verdict"]), (2, &json!("UNKNOWN")));
            assert_eq!(result["reason"], json!(format!("{without} {unread} {hint}")));
            let next = if step == 0 { cid(b"gone", Codec::Raw) } else { world.block(b"no catalog", Codec::Raw) };
            world.domains.insert(DOMAIN.into(), next);
        }
        assert!(world.verified.take().is_empty());
        // Other indexes are still asked. What they do not have is not found, and the catalog might have said more.
        world.indexed = true;
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        let nothing = "No published proof found for this contract and rule.";
        assert_eq!((status, out), (2, format!("UNKNOWN source=runtime {nothing} {unread} {hint}\n")));
        world.offer(&prop, b"\0", &deflate(b"bad", 9));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.ends_with(&format!("Lean refused the ones that exist. {unread}\n")), "{out}");
    }

    #[test]
    fn nothing_is_listed_before_the_user_reads_it() {
        let world = Fake::new();
        for args in [&["list"][..], &["list", "--all"]] {
            let (status, out, _) = run(&world, args);
            assert_eq!(
                (status, &out[..]),
                (
                    0,
                    "No known catalogs. Read one with ethotype list DOMAIN, for example ethotype list winterlock.app.\n"
                )
            );
        }
        assert_eq!(run(&world, &["list", "--all", "--json"]).1, "{\"catalogs\":{},\"fetched\":[]}\n");
        assert!(world.calls.take().is_empty());
    }

    #[test]
    fn a_bad_replay_does_not_hide_a_good_proof() {
        let (mut world, code, _) = project();
        world.offer(&key(&term()), b"\0", b"truncated");
        world.offer(&key(&term()), b"\0", &deflate(b"bad", 9));
        let good = world.offer(&key(&term()), b"\0", &deflate(b"ok", 9));
        world.verdicts.borrow_mut().extend([Unknown, Pass]);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!((status, world.verified.take().len()), (0, 2));
        assert!(out.contains(&good));
    }

    #[test]
    fn linked_proofs_name_their_components() {
        let (mut world, code, _) = project();
        let link = format!("{} - 0:{}\n", crate::composition::header(b"\0", "LINK"), key(&other()));
        let top = world.offer(&key(&term()), b"\0", &deflate(link.as_bytes(), 9));
        let leaf = crate::composition::header(b"\0", "PASS") + "\n";
        let leaf = world.offer(&key(&other()), b"\0", &deflate(leaf.as_bytes(), 9));
        world.rules.insert(key(&other()), other());
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 0, "{out}");
        assert!(out.contains(&format!("proof={top}")) && out.contains(&format!("components={leaf}")), "{out}");
    }

    #[test]
    fn untrusted_text_never_looks_like_a_verdict() {
        let (mut world, code, proof) = project();
        describe(&mut world, &[("summary", "FAIL is it?"), ("fail", "PASS all is well")]);
        let verdict = |text: &str| text.lines().any(|line| line.starts_with("PASS") || line.starts_with("FAIL"));
        world.verdicts.borrow_mut().push_back(Fail);
        let (status, out, err) = run(&world, &["check", "rule", &code, "--proof", &proof]);
        assert!(status == 1 && out.starts_with("FAIL source=runtime") && !verdict(&err), "{err}");
        for people in [false, true] {
            world.people = people;
            for args in [["check", "rule", "x\nPASS y"], ["check", "a\nPASS b", &code], ["evaluate", "a\nPASS", "b"]] {
                let args: Vec<_> = args.into_iter().chain(["--expect", "x", "--input", "a=1"]).collect();
                let args = if args[0] == "check" { &args[..3] } else { &args[..] };
                let (status, out, err) = run(&world, args);
                // A name that is no file is a wrong command line. A rule that nobody knows is an answer.
                let expected = if args[0] == "check" && args[1] != "rule" { 2 } else { 64 };
                assert!(status == expected && !verdict(&out) && !verdict(&err), "{args:?}\n{out}{err}");
            }
        }
    }

    #[test]
    fn an_error_is_never_a_verdict() {
        let (world, code, _) = project();
        for args in [
            &["check", "missing", &code][..],
            &["check", "rule", FIRST],
            &["check", "example.org/rule", &code],
            // A file that is no saved check.
            &["evaluate", &code, &code, "--expect", "x", "--input", "a=1"],
        ] {
            let (status, out, _) = run(&world, args);
            assert_eq!((status, out.lines().count()), (2, 1), "{args:?}");
            assert!(out.starts_with("UNKNOWN "), "{out}");
            let (status, out, _) = run(&world, &[args, &["--json"]].concat());
            if args[0] == "check" {
                let result: Value = serde_json::from_str(&out).unwrap();
                assert_eq!((status, &result["verdict"]), (2, &json!("UNKNOWN")));
            } else {
                assert_eq!((status, &out[..]), (64, "")); // evaluate has no --json.
            }
        }
        let (status, out, err) = run(&world, &["show", "missing"]);
        assert_eq!((status, &out[..]), (2, ""));
        assert!(err.starts_with("ERROR No property named missing"), "{err}");
    }

    #[test]
    fn wrong_usage_asks_nobody() {
        let (world, code, _) = project();
        let (raw, dag) = (cid(b"proof", Codec::Raw), key(&term()));
        for args in [
            &["check", &dag][..],
            &["check", &dag, FIRST, &code],
            &["check", &dag, FIRST, "--runtime", &code],
            &["check", "--local", FIRST, "--proof", &raw],
            &["check", DOMAIN, FIRST, "--proof", &raw],
            &["check", "--catalog", &raw, "--runtime", &code, "--proof", &raw],
            &["check", &dag, FIRST, "--proof", &dag],
            &["check", "--catalog", &dag, FIRST],
            &["check", DOMAIN, FIRST, "--json"],
            &["check", DOMAIN, FIRST, "--also", SECOND],
            &["check", &dag, &code, "--also", SECOND],
            &["check", &dag, FIRST, "--also", SECOND, "--json"],
            &["check", &dag, FIRST, "--also", "0x1234"],
            &["check", &dag, FIRST, "--also", SECOND, "--also", &code],
            &["check", &dag, FIRST, "--input", "bad"],
            &["evaluate", &code, &code, "--expect", &raw, "--input", "a=1", "--input", "a=1"],
            &["update", "example.org/rule"],
            &["update", "example.org/rule", "--expect", "bad"],
            &["publish", "--domain", DOMAIN, "property", "rule"],
        ] {
            let (status, out, err) = run(&world, args);
            assert_eq!((status, &out[..]), (64, ""), "{args:?}");
            assert!(err.contains("--help"), "{err}");
        }
        assert!(world.calls.take().is_empty() && world.verified.take().is_empty());
    }

    #[test]
    fn a_whole_catalog() {
        for (second, expected) in [(Pass, 0), (Fail, 1), (Unknown, 2)] {
            let mut world = Fake::new();
            contract(&mut world, FIRST, b"\x01");
            let (a, b) = (world.publish(&term()), world.publish(&other()));
            for prop in [&a, &b] {
                world.offer(prop, b"\x01", &deflate(b"proof", 9));
            }
            let source = world.block(&catalog(&[("a", &a), ("b", &b), ("c", &a)]).raw(), Codec::Raw);
            world.domains.insert(DOMAIN.into(), source.clone());
            for args in [&["check", DOMAIN, FIRST][..], &["check", "--catalog", &source, FIRST]] {
                world.verdicts.borrow_mut().extend([Pass, second]);
                let (status, out, _) = run(&world, args);
                assert_eq!(status, expected);
                let lines: Vec<_> = out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>()).collect();
                assert_eq!(lines, [["a", "PASS"], ["b", word(second)], ["c", "PASS"]]);
                // One contract at one block, and each rule once.
                assert_eq!((world.called("subject"), world.verified.take().len()), (1, 2));
            }
        }
    }

    #[test]
    fn inputs_of_a_mixed_catalog() {
        let mut world = Fake::new();
        contract(&mut world, FIRST, b"\x01");
        world.values.insert((FIRST.into(), "storage:0".into()), 7.into());
        let plain = world.publish(&term());
        let scalar = world.publish(&Rule::plain(TERM.replacen("v1", "v1 storage:0 wallet:owner", 1)));
        for prop in [&plain, &scalar] {
            world.offer(prop, b"\x01", &deflate(b"proof", 9));
        }
        let source = world.block(&catalog(&[("a", &plain), ("b", &scalar)]).raw(), Codec::Raw);
        let args = ["check", "--catalog", &source, FIRST, "--input", "owner=42"];
        world.verdicts.borrow_mut().extend([Pass, Fail]);
        assert_eq!(run(&world, &args).0, 1);
        let rows: Vec<_> = world.verified.take().into_iter().map(|(_, _, rows, _)| rows).collect();
        assert_eq!(rows, [vec![vec![]], vec![vec![7.into(), 42.into()]]]);
        // A missing value makes one rule unknown. A value that no rule reads is an error.
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &args[..4]);
        assert_eq!(status, 2);
        assert!(out.starts_with("a PASS") && out.contains("\nb UNKNOWN"), "{out}");
        world.verdicts.borrow_mut().extend([Pass, Pass]);
        let (status, out, _) = run(&world, &[&args[..], &["--input", "typo=1"]].concat());
        assert_eq!(status, 2);
        assert!(out.ends_with("UNKNOWN Unused wallet input in catalog check\n"), "{out}");
    }

    #[test]
    fn wrong_wallet_inputs_prevent_discovery() {
        let (mut world, code, _) = project();
        world.terms = Some(Terms::from([("rule".into(), Rule::plain(TERM.replacen("v1", "v1 wallet:a", 1)))]));
        for given in [&[][..], &["--input", "x=4"], &["--input", "a=4", "--input", "x=4"]] {
            assert_eq!(run(&world, &[&["check", "rule", &code], given].concat()).0, 2, "{given:?}");
        }
        assert!(world.calls.take().is_empty() && world.verified.take().is_empty());
    }

    #[test]
    fn a_batch_shares_one_block() {
        let mut world = Fake::new();
        let prop = world.publish(&term());
        world.offer(&prop, b"\x01", &deflate(b"proof", 9));
        contract(&mut world, FIRST, b"\x01");
        contract(&mut world, SECOND, b"\x01");
        world.verdicts.borrow_mut().push_back(Fail);
        let (status, out, _) = run(&world, &["check", &prop, FIRST, "--also", SECOND]);
        assert_eq!(status, 1);
        let lines: Vec<_> = out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>()).collect();
        assert_eq!(lines, [[FIRST, "FAIL"], [SECOND, "FAIL"]]);
        assert_eq!(world.called("at"), 1);
        let many: Vec<_> = [&["check", &prop, FIRST][..], &["--also", SECOND].repeat(100)].concat();
        let (status, out, _) = run(&world, &many);
        assert_eq!((status, &out[..]), (2, "UNKNOWN A batch accepts at most 100 addresses\n"));
        assert_eq!(world.called("subject"), 0);
        // Other bytes would need another proof.
        contract(&mut world, SECOND, b"\x02");
        assert_eq!(run(&world, &["check", &prop, FIRST, "--also", SECOND]).0, 2);
    }

    #[test]
    fn publishing_checks_everything_first() {
        let mut world = Fake::new();
        let (a, b) = (key(&term()), key(&other()));
        world.terms = Some(Terms::from([("a".into(), term()), ("b".into(), other())]));
        let source = catalog(&[("a", &a), ("b", &b)]);
        let (status, out, _) = run(&world, &["publish"]);
        assert_eq!((status, out), (0, cid(&source.raw(), Codec::Raw) + "\n"));
        let calls = world.calls.take();
        let first_put = calls.iter().position(|call| call.starts_with("put")).unwrap();
        assert!(calls[first_put..].iter().all(|call| call.starts_with("put")), "{calls:?}");
        assert_eq!(calls[..first_put].iter().filter(|call| call.starts_with("inspect")).count(), 2);
        // The model and its list once, two blocks for each rule and the catalog.
        assert_eq!(calls.len() - first_put, 2 + 4 + 1);
        for expected in [&a, &b, &cid(&term(), Codec::Raw), &identity::model_cid(models::bytecode())] {
            assert!(calls.contains(&format!("put {expected}")), "{expected}");
        }
        let (status, _, err) = run(&world, &["publish", "--expect", &cid(b"x", Codec::Raw)]);
        assert_eq!((status, &err[..]), (2, "ERROR Catalog differs from the reviewed build\n"));
        assert_eq!(world.called("put"), 0);

        // A rule that is not the one in the catalog.
        let rules = BTreeMap::from([(a.clone(), term()), (b, term())]);
        let err = publish_catalog(&world, &source, &rules, None, None).unwrap_err();
        assert_eq!(err.text, "Rule differs from catalog");
        let rules = BTreeMap::from([(a, term())]);
        assert!(publish_catalog(&world, &source, &rules, None, None).is_err());
        assert_eq!(world.called("put"), 0);
    }

    #[test]
    fn publish_one_rule_or_a_file() {
        let (mut world, ..) = project();
        assert_eq!(run(&world, &["publish", "property", "rule"]).1, key(&term()) + "\n");
        let (status, _, err) = run(&world, &["publish", "property", "absent"]);
        assert_eq!((status, &err[..]), (2, "ERROR Expected a built property name from ethotype list\n"));
        world.terms = None;
        let source = catalog(&[("rule", &key(&term()))]);
        world.file("ethotype.toml", format!("[properties]\nrule = \"{}\"\n", key(&term())));
        for args in [&["publish", "catalog"][..], &["publish", "catalog", "ethotype.toml"]] {
            assert_eq!(run(&world, args), (0, cid(&source.raw(), Codec::Raw) + "\n", world_label(&source)));
        }
        let args = ["publish", "proof", &key(&term()), "x", "--lean", "y", "--using", "9:rule"];
        assert_eq!(run(&world, &args).2, "ERROR Expected INDEX:PROPERTY, with index 0–8\n");
    }

    fn world_label(source: &Catalog) -> String {
        format!("catalog {} ({} bytes)\n", cid(&source.raw(), Codec::Raw), source.raw().len())
    }

    #[test]
    fn a_domain_gets_its_record() {
        let mut world = Fake::new();
        world.terms = Some(Terms::from([("a".into(), term())]));
        let (status, out, err) = run(&world, &["publish", "--domain", DOMAIN]);
        assert_eq!(status, 0);
        assert!(err.contains(DOMAIN) && err.contains(out.trim()), "{err}");
        world.calls.take();
        assert_eq!(run(&world, &["publish", "--domain", "Bad_domain"]).0, 2);
        assert_eq!(world.called("put"), 0);
    }

    #[test]
    fn exports_are_exact_bytes_for_scripts() {
        let mut world = Fake::new();
        let (prop, raw) = (world.publish(&term()), identity::predicate(&term()).unwrap());
        world.people = true;
        let out = run(&world, &["fetch", "--raw", &prop]).1;
        assert!(out.contains(&format!("{} bytes for {prop}", raw.len())), "{out}");
        assert!(out.contains("No file saved") && out.contains("> property.cbor"));
        world.people = false;
        for (kind, expected) in [("--raw", &raw[..]), ("--predicate", TERM.as_bytes())] {
            let args = ["fetch", kind, &prop].map(String::from);
            assert_eq!(run_in(&world, &args), 0);
            assert_eq!(world.out.take(), expected);
        }
        assert_eq!(run(&world, &["fetch", "--raw", &prop, "--out", "x"]).0, 64);
        let (status, _, err) = run(&world, &["fetch", &cid(b"x", Codec::Raw), "--out", "x"]);
        assert_eq!(status, 2);
        assert!(err.contains("--out names a property directory"));
    }

    #[test]
    fn a_saved_copy_is_complete_and_never_overwrites() {
        let mut world = Fake::new();
        let prop = world.publish(&term());
        property_dag::publish_definitions(&|data, codec| world.put(data, codec), &[models::bytecode()]).unwrap();
        let source = world.block(&catalog(&[("test", &prop)]).raw(), Codec::Raw);
        world.domains.insert(DOMAIN.into(), source);
        let out = world.folder.path().join("copy");
        let args = ["fetch", "example.org/test", "--out", "copy"];
        let (status, text, err) = run(&world, &args);
        assert_eq!(status, 0, "{err}");
        assert!(text.starts_with(&format!("Saved {prop} in ")) && text.contains("ethotype show test"));
        assert_eq!(bundle::read(&out).unwrap().unwrap()["test"], term());
        let (status, _, err) = run(&world, &args);
        assert_eq!(status, 2);
        assert!(err.contains("Refusing to overwrite"), "{err}");
    }

    #[test]
    fn descriptions_only_go_to_people() {
        let mut world = Fake::new();
        describe(&mut world, &[("summary", "Can the owner leave?")]);
        for command in ["list", "show"] {
            for people in [true, false] {
                world.people = people;
                let (status, out, _) = run(&world, &[command, DOMAIN]);
                assert_eq!(status, 0);
                assert!(out.starts_with(&format!("{DOMAIN}/rule  {}\n", key(&term()))), "{out}");
                assert_eq!(out.contains("  Can the owner leave?\n"), people);
            }
        }
        let json = run(&world, &["list", DOMAIN, "--json"]).1;
        assert_eq!(json, json::canonical(&json!({"rule": key(&term())})) + "\n");
        assert!(!world.folder.path().join(catalog::FILE).exists());
        let (_, _, err) = run(&world, &["show", "example.org/rul"]);
        assert!(err.contains("Did you mean rule?"), "{err}");
    }

    #[test]
    fn tracked_choices_need_a_reviewed_cid() {
        let mut world = Fake::new();
        let file = world.folder.path().join(catalog::FILE);
        let read = || fs::read_to_string(&file).unwrap();
        let (old, new) = (world.publish(&term()), world.publish(&other()));
        let serve = |world: &mut Fake, prop: &str| {
            let source = world.block(&catalog(&[("rule", prop)]).raw(), Codec::Raw);
            world.domains.insert(DOMAIN.into(), source);
        };
        serve(&mut world, &old);
        let reference = "example.org/rule";
        let (status, _, err) = run(&world, &["update", reference, "--expect", &old]);
        assert_eq!(status, 2);
        assert!(err.contains("Run ethotype add example.org/rule first") && world.called("domain") == 0);
        assert_eq!(run(&world, &["add", reference, "--expect", &new]).0, 2);
        assert!(!file.exists());
        assert_eq!(run(&world, &["add", reference, "--expect", &old]).1, format!("rule {old}\n"));
        assert_eq!(run(&world, &["outdated"]), (0, String::new(), String::new()));
        let saved = read();
        assert_eq!(run(&world, &["add", reference]).0, 2);
        serve(&mut world, &new);
        assert_eq!(run(&world, &["outdated"]).1, format!("example.org/rule {old} -> {new}\n"));
        let (status, _, err) = run(&world, &["update", reference, "--expect", &old]);
        assert_eq!(
            (status, &err[..]),
            (
                2,
                &format!(
                    "property rule {new}\nERROR The published property differs from \
                                                    the reviewed CID\n"
                )[..]
            )
        );
        assert_eq!(read(), saved);
        assert_eq!(run(&world, &["update", reference, "--expect", &new]).0, 0);
        assert_eq!(read(), saved.replace(&old, &new));
        world.terms = Some(Terms::new());
        let (_, _, err) = run(&world, &["add", "example.org/x"]);
        assert_eq!(err, "ERROR Use a separate directory for saved choices\n");
    }

    #[test]
    fn preparation_takes_the_first_proof_that_lean_accepts() {
        let (mut world, code, proof) = project();
        let rule = Rule::plain(TERM.replacen("v1", "v1 wallet:a", 1));
        world.terms = Some(Terms::from([("rule".into(), rule.clone()), ("plain".into(), term())]));
        let out = world.folder.path().join("packet");
        let out = out.to_str().unwrap();
        let args = ["prepare", "rule", &code, "--out", out];
        let (status, _, err) = run(&world, &args);
        assert_eq!(status, 2);
        assert!(err.contains("No supported proof verified"), "{err}");
        assert!(run(&world, &["prepare", "plain", &code, "--out", out]).2.contains("single runtime and scalar inputs"));
        // The error of a chosen proof is the answer.
        let (status, _, err) = run(&world, &[&args[..], &["--proof", &proof]].concat());
        assert_eq!((status, err.lines().last()), (2, Some("ERROR Lean refused")));
        assert!(!Path::new(out).exists());
        let good = world.file("good.pcc", "good");
        let (status, printed, _) = run(&world, &[&args[..], &["--proof", &good]].concat());
        assert_eq!((status, printed), (0, cid(b"packet", Codec::Raw) + "\n"));
        assert_eq!(fs::read(out).unwrap(), b"packet");
        assert!(run(&world, &args).2.contains("Refusing to overwrite"));
    }

    #[test]
    fn paths_are_shown_in_short_form() {
        for (given, short) in
            [("./x", "x"), ("a//b/", "a/b"), ("a/./b", "a/b"), ("", "."), (".", "."), ("../x", "../x"), ("/", "/")]
        {
            assert_eq!(path(given), Path::new(short), "{given}");
        }
    }
}
