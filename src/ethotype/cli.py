"""Publish and adopt Lean predicates, then verify deployed code via IPFS."""
from hashlib import sha256
from http.client import HTTPException
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import traceback
import zlib

from . import catalog, domains, inputs, ipfs, models, project, property_dag, resolver, verifier
from . import bundle, commands, display, lean_env, library, predicate, proving, toolchain
from .catalog import canonical
from .content import suggestion
from .display import progress
from .ethereum import rpc, subject
from .identity import ROOT
from .lean.runtime import read_runtime


def lean(mode, rule, code=b"", *, trusted_source=None, components=()):
    toolchain.require()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp).resolve()
        predicate = path / "predicate.expr"
        predicate.write_bytes(rule)
        if mode == "inspect":
            proc = subprocess.run([ROOT / "lean/check", *models.stage(rule, path), "inspect", predicate],
                                  capture_output=True, timeout=240)
            if proc.returncode or not proc.stdout.strip():
                raise ValueError("Lean rejected this predicate")
            return proc.stdout.decode().strip()
        source, evidence = path / "code.hex", path / "evidence.pcc"
        source.write_text(code.hex(), encoding="ascii")
        if mode == "prove":
            # Only an explicit developer request can compile a local Lean file.
            command = [sys.executable, "-IB", ROOT / "lean/export", predicate, source, trusted_source, evidence]
            if components:
                command.insert(3, "--link")
                for i, (index, data) in enumerate(components):
                    term = path / f"component{i}.expr"
                    term.write_bytes(data)
                    command.extend([str(index), term])
            if definitions := models.stage(rule, path):
                if not (own := project.model()):
                    raise ValueError("This rule brings its own Lean definitions. To write a proof, put their source file "
                                     'in this directory and add the line model = "NAME.lean" at the top of ethotype.toml')
                command[3:3] = ["--model", own.absolute(), definitions[1]]
            proc = subprocess.run(command, capture_output=True, timeout=360)
            if proc.returncode or proc.stdout not in (b"PASS\n", b"FAIL\n", b"CHECKED\n"):
                # Lean prints the whole contract as one number.
                detail = re.sub(r"\d{50,}", "…", proc.stderr.decode(errors="replace")).strip()[-1500:]
                raise ValueError(f"Lean did not accept this proof.\n{detail}".rstrip())
            return evidence.read_bytes()
        raise ValueError("Expected inspect or prove")


def publish(label, data, codec=ipfs.RAW):
    key = ipfs.put(data, codec)
    print(f"{label} {key} ({len(data)} bytes)", file=sys.stderr)
    return key


def publish_proof(prop, path, trusted_source, using=None):
    code, block = proving.compile_proof(property_dag.fetch(prop), path, trusted_source, lean, using)
    proof = publish("proof", block)
    index = ipfs.announce(prop, sha256(code).hexdigest(), proof)
    print(f"Proof index snapshot · export ETHOTYPE_INDEXES={index}\n"
          f'To give it to every reader of your catalog, set indexes = ["{index}"] above [properties].', file=sys.stderr)
    return proof


def proof_source(parser, proof):
    if proof == "":
        parser.error("Empty --proof argument. Supply a local .pcc file or raw proof CID")
    if proof is None or ipfs.valid(proof):
        return proof
    if ipfs.valid(proof, ipfs.DAG):
        parser.error("Expected a raw proof CID or a local .pcc file")
    source = Path(proof)
    if not source.is_file():
        raise ValueError(f"No proof file at {source}. Supply a local .pcc file or raw proof CID")
    with source.open("rb") as stream:
        block = stream.read(ipfs.MAX_BLOCK + 1)
    if not block or len(block) > ipfs.MAX_BLOCK:
        raise ValueError("Empty proof file or block exceeds 1 MiB")
    return block


def prepare(args, parser):
    if args.out.exists() or args.out.is_symlink():
        raise ValueError(f"Refusing to overwrite {args.out}")
    proof = proof_source(parser, args.proof)
    code = read_runtime(args.runtime)
    prop, local = resolve(args.property)
    rule = read_rule(prop, local)
    paths, names = inputs.split(inputs.names(rule))
    if paths or not names:
        raise ValueError("Preparation requires a single runtime and scalar inputs. Use ethotype check instead")
    toolchain.require()
    progress("Checking the proof and extracted predicate with Lean…")
    for claims in resolver.resolve(prop, rule, (code,), proof):
        if len(claims) != 1:
            continue
        try:
            packet = verifier.prepare(prop, code, claims[0])
        except (ValueError, zlib.error):
            if proof is not None:
                raise
            continue
        with args.out.open("xb") as target:
            target.write(packet)
        progress(f"Saved {args.out} for {prop}. Keep the printed CID for ethotype evaluate --expect.")
        print(ipfs.cid(packet))
        return
    raise ValueError("No supported proof verified. Try ethotype check or supply --proof CID_OR_FILE")


def evaluate(args, parser):
    observed = {}
    for pair in args.input:
        name, sep, value = pair.partition("=")
        if not sep or not name or name in observed:
            parser.error("Supply each --input SOURCE=VALUE exactly once")
        try:
            observed[name] = inputs.uint256(value)
        except ValueError as err:
            parser.error(str(err))
    with args.file.open("rb") as stream:
        packet = stream.read(predicate.MAX_BYTES + 1)
    result = predicate.evaluate(packet, args.expect, read_runtime(args.runtime), observed)
    print(result["verdict"], result.get("reason") or result.get("property"))
    return ("PASS", "FAIL", "UNKNOWN").index(result["verdict"])


def check_batch(prop, targets, proof_cid, wallet, local=None):
    if len(targets) > verifier.MAX_BATCH:
        raise ValueError("A batch accepts at most 100 addresses")
    rule = read_rule(prop, local)
    names = inputs.names(rule)
    validate_labels(names, wallet)
    first = subject(targets[0])
    snapshots = [first, *(first.at(target) for target in targets[1:])]
    results = verdicts(prop, rule, snapshots, wallet, proof_cid)
    for address, (_, detail) in zip(targets, results, strict=True):
        print(address, detail)
    statuses = {status for status, _ in results}
    return 1 if 1 in statuses else 2 if 2 in statuses else 0


def error_message(err):
    if isinstance(err, subprocess.TimeoutExpired):
        return f"Local processing timed out after {err.timeout}s. Retry with fewer simultaneous jobs."
    return str(err)


def target_of(text):
    """An address on the chain, or a file with runtime bytecode."""
    if re.fullmatch("0x[0-9a-fA-F]{40}", text):
        return text
    if not Path(text).is_file():
        raise ValueError(f"{text} is neither a contract address nor a file with runtime bytecode as hex")
    return Path(text)


def check(prop, target, proof_cid=None, wallet=None, *, local=None, json_output=False, ref=None):
    record = dict(property=prop, target=str(target))
    if not isinstance(target, Path):
        progress("Reading the contract from Ethereum…")
    people = sys.stdout.isatty() and not json_output
    try:
        snapshot = subject(target)
        status, detail = verdict(prop, snapshot, wallet, proof_cid=proof_cid, local=local, record=record,
                                 ref=ref, quiet=people)
    except ERRORS as err:
        if not json_output:
            raise
        record.update(verdict="UNKNOWN", reason=error_message(err))
        status = 2
    if json_output:
        print(canonical(record).decode())
    elif people:
        display.answer(record, ref or prop, *library.about(prop))
    else:
        print(detail)
    return status


def validate_labels(names, wallet, used=None):
    labels = {name.removeprefix("wallet:") for name in names if name.startswith("wallet:")}
    if used is not None:
        used.update(labels)
    elif wallet and wallet.keys() - labels:
        raise ValueError("Unexpected wallet input. Check ethotype show for the required names")


def verdict(prop, snapshot, wallet, *, proof_cid=None, used=None, local=None, record=None, ref=None, quiet=False):
    rule = local if local is not None else property_dag.fetch(prop)
    source, note = library.about(prop)
    names = inputs.names(rule)
    validate_labels(names, wallet, used)
    if "summary" in note and not quiet:
        progress(f"{note['summary']}  ({source})")
    result = verdicts(prop, rule, [snapshot], wallet, proof_cid, record, ref)[0]
    if result[0] == 1 and "fail" in note and not quiet:
        progress(note["fail"])
    return result


def candidates(prop, rule, codes, proof_cid, ref):
    """Unverified evidence. Proofs in this directory come first, then published ones."""
    if proof_cid is None and len(codes) == 1:
        for path, block in proving.saved(ref or prop, codes[0]):
            progress(f"Checking {path} with Lean…")
            yield from resolver.resolve(prop, rule, codes, block)
    if not isinstance(proof_cid, bytes):
        progress("Fetching this proof from IPFS…" if proof_cid else "Looking for a published proof…")
    for claims in resolver.resolve(prop, rule, codes, proof_cid):
        progress("Checking the proof with Lean…")
        yield claims


def verdicts(prop, rule, snapshots, wallet, proof_cid, record=None, ref=None):
    codes, addresses, rows = resolver.observe(snapshots, inputs.names(rule), wallet)
    first = snapshots[0]
    if record is not None:
        record.update(display.observations(prop, first, rows[0], inputs.names(rule)))
    if isinstance(proof_cid, bytes) and len(codes) != 1:
        raise ValueError("Local proof files support one runtime. Linked proofs need IPFS discovery")
    attempted = False
    for claims in candidates(prop, rule, codes, proof_cid, ref):
        attempted = True
        toolchain.require()
        statuses = verifier.verify(prop, codes, rows, claims)
        if 2 in statuses:
            continue
        cids = [ipfs.cid(claim.proof) for claim in claims]
        details = f"{first.provenance} proof={cids[-1]} runtime_sha256={sha256(codes[0]).hexdigest()}"
        if first.block_hash:
            details += f" block_hash={first.block_hash}"
        if record is not None:
            record.update(verdict=("PASS", "FAIL")[statuses[0]], proof=cids[-1])
            if len(cids) > 1:
                record.update(components=cids[:-1], codes=addresses[0])
        results = []
        for status, row in zip(statuses, addresses, strict=True):
            suffix = f" codes={','.join(row)} components={','.join(cids[:-1])}" if len(cids) > 1 else ""
            results.append((status, f"{('PASS', 'FAIL')[status]} {details}{suffix}"))
        return results
    if proof_cid:
        reason = "The supplied proof is not valid for this contract and rule."
    elif attempted:
        reason = "No valid proof found for this contract and rule. Lean refused the ones that exist."
    else:
        reason = "No published proof found for this contract and rule."
        if ref and "/" not in ref and catalog.SLUG.fullmatch(ref):
            target = (record or {}).get("target", "0x")
            file = "FILE" if target.startswith("0x") else shlex.quote(target)
            reason += f" To prove it yourself, run ethotype prove {ref} {file}"
    if record is not None:
        record.update(verdict="UNKNOWN", reason=reason)
    return [(2, f"UNKNOWN {first.provenance} {reason}")] * len(rows)


ERRORS = (OSError, HTTPException, zlib.error, ValueError, RuntimeError, subprocess.SubprocessError)


def local_terms(build=False):
    saved = bundle.read()
    if saved is not None:
        library.remember_copy(Path.cwd())
        return saved
    if not project.authored():
        return None
    return project.current(toolchain.require) if build else project.read()


def listing(source, browse=False):
    if source is None and (terms := local_terms()) is not None:
        return project.described(terms)
    return catalog.load(source, rpc, browse=browse)


def resolve(ref, browse=False):
    """A property CID, and the rule itself if this directory has it. Compiles the author's own rules if needed."""
    if catalog.SLUG.fullmatch(ref) and not ipfs.valid(ref) and not ipfs.valid(ref, ipfs.DAG):
        terms = local_terms(build=True)
        if terms is not None:
            if ref not in terms:
                raise ValueError(f"No property named {ref} in ethotype.toml.{suggestion(ref, terms)} Try ethotype list")
            return project.entries(terms)[ref], terms[ref]
    if "." in ref and "/" not in ref:
        raise ValueError(f"Choose a property from ethotype list {ref}, then use {ref}/NAME")
    return catalog.lookup(ref, rpc, browse=browse), None


def read_rule(key, local):
    if local is not None:
        return local
    if not ipfs.valid(key, ipfs.DAG):
        raise ValueError("Expected a property CID. Try ethotype list CATALOG_CID to select a property")
    return property_dag.fetch(key)


def check_all(source, target, wallet=None):
    terms = local_terms(build=True) if source is None else None
    entries = (project.described(terms) if terms is not None else listing(source)).entries
    snapshot = subject(target)
    used = set()
    results = {}
    for label, prop in entries.items():
        if prop not in results:
            try:
                options = {"local": terms[label]} if terms is not None else {}
                results[prop] = verdict(prop, snapshot, wallet, used=used, ref=label, **options)
            except ERRORS as err:
                results[prop] = 2, f"UNKNOWN {snapshot.provenance} {err}"
        _, detail = results[prop]
        print(f"{label} {detail} property={prop}", flush=True)
    if wallet and wallet.keys() - used:
        raise ValueError("Unused wallet input in catalog check")
    statuses = {result[0] for result in results.values()}
    return 1 if 1 in statuses else 2 if 2 in statuses else 0


def publish_rules(rules):
    # Check every expression and its CID before pinning any block.
    blocks = {}
    for key, rule in rules.items():
        block = property_dag.predicate(rule)
        if ipfs.cid(block, ipfs.DAG) != key:
            raise ValueError("Rule differs from catalog")
        lean("inspect", rule)
        blocks[key] = block
    property_dag.publish_definitions({models.select(rule) for rule in rules.values()})
    for key, block in blocks.items():
        ipfs.put(rules[key])
        ipfs.put(block, ipfs.DAG)


def publish_catalog(source, rules, domain, expected=None):
    if domain:
        domains.name(domain)
    raw = source.raw()
    if set(source.entries.values()) != rules.keys():
        raise ValueError("Missing or unexpected catalog entries")
    if expected is not None and ipfs.cid(raw) != expected:
        raise ValueError("Catalog differs from the reviewed build")
    publish_rules(rules)
    key = publish("catalog", raw)
    if domain:
        print(domains.record(domain, key), file=sys.stderr)
    return key


def render(key, rule, definition=None):
    toolchain.require()
    progress("Checking the rule with Lean…")
    expr = lean_env.inspect_definition(rule, definition) if definition is not None else lean("inspect", rule)
    model = property_dag.model_cid(models.select(rule))
    return f"{expr}\n\nProperty     {key}\nDefinitions  {model}"


def show(ref, definition=None):
    if definition is None and ("." in ref and "/" not in ref or ipfs.valid(ref)):
        display.listing(listing(ref, browse=True), ref)
        progress(f"Read one of these rules with ethotype show {ref}/NAME.")
        return
    key, local = resolve(ref, browse=True)
    rule = read_rule(key, local)
    print(display.overview(rule, ref, *library.about(key)), flush=True)
    print("\n" + render(key, rule, definition))


def fetch(args):
    ref = args.property
    name = ref.rsplit("/", 1)[-1]
    direct = ipfs.valid(ref) or ipfs.valid(ref, ipfs.DAG)
    if direct:
        name = "property"
    export = args.raw or args.predicate or args.definitions or ipfs.valid(ref)
    if export and args.out:
        raise ValueError("--out names a property directory. Redirect block output with > FILE")
    path = args.out or Path(ref if direct else name)
    if not export:
        catalog.validate_name(name)
        if path.exists() or path.is_symlink():
            raise ValueError(f"Refusing to overwrite {path}. Choose a new directory with --out DIR")
    key, local = resolve(ref, browse=export)
    if not export:
        rule = read_rule(key, local)
        overview = display.overview(rule, name, *library.about(key))
        text = overview + "\n\n" + render(key, rule)
        progress("Checking the linked model definitions…")
        data = property_dag.definitions(key) if local is None else None
        bundle.save(path, name, key, rule, text, definitions_data=data)
        library.remember_copy(path)
        print(f"Saved {key} in {path.resolve()}\nRead {path / 'statement.txt'} or run ethotype show {name} inside the directory.")
        return
    if args.predicate:
        data, filename = read_rule(key, local), "predicate.expr"
    elif args.definitions:
        data = bundle.definitions(local) if local is not None else property_dag.definitions(key)
        filename = "definitions.ndjson"
    else:
        data = property_dag.predicate(local) if local is not None else ipfs.get(key)
        filename = "property.cbor" if ipfs.valid(key, ipfs.DAG) else "block.bin"
    if sys.stdout.isatty():
        print(f"Read {len(data)} bytes for {key}. No file saved.")
        print(f"To save the bytes, append > {filename} to the command.")
    else:
        sys.stdout.buffer.write(data)


def track(ref, update, expected):
    domain, sep, label = ref.partition("/")
    if not sep:
        raise ValueError("Expected domain/name")
    domains.name(domain)
    catalog.validate_name(label)
    if bundle.saved() or project.authored():
        raise ValueError("Use a separate directory for saved choices")
    existing, sources = catalog.local() if catalog.FILE.exists() else ({}, {})
    if update and sources.get(label) != domain:
        raise ValueError(f"No tracked property {ref}. Run ethotype add {ref} first")
    if not update and label in existing:
        raise ValueError(f"{label} already exists in ethotype.toml. Try ethotype outdated")
    key = catalog.lookup(ref, rpc)
    if expected is not None and key != expected:
        raise ValueError("The published property differs from the reviewed CID")
    rule = read_rule(key, None)
    progress("Checking the property in Lean before saving…")
    lean("inspect", rule)
    catalog.edit(domain, label, key, update=update)
    progress(f"Saved {label} at this version in {catalog.FILE.absolute()}. Only the reference was saved.")
    print(f"{label} {key}")


def outdated():
    entries, sources = catalog.local()
    snapshots = {}
    for label, domain in sources.items():
        if domain not in snapshots:
            snapshots[domain] = catalog.load(domain, rpc).entries
        new = snapshots[domain].get(label)
        if new != entries[label]:
            print(f"{domain}/{label} {entries[label]} -> {new or 'removed'}")


def main():
    args, parser = commands.parse(sys.argv[1:], display.version)
    if args is None:
        return 0
    if args.cmd == "setup":
        toolchain.setup()
    elif args.cmd == "init":
        if args.index:
            print(ipfs.init_index())
        else:
            project.init()
    elif args.cmd == "build":
        if not catalog.FILE.is_file():
            raise ValueError("No ethotype.toml here. Run ethotype init in a new directory or enter your project.")
        toolchain.require()
        key = project.build()
        print(f"Catalog {key}" if sys.stdout.isatty() else key)
    elif args.cmd == "env":
        toolchain.require()
        return lean_env.run([args.tool, args.source])
    elif args.cmd == "prepare":
        prepare(args, parser)
    elif args.cmd == "evaluate":
        return evaluate(args, parser)
    elif args.cmd == "prove":
        key, local = resolve(args.property)
        proving.prove(key, read_rule(key, local), args.runtime, lean, source=args.lean, out=args.out, ref=args.property)
    elif args.cmd == "id":
        key, _ = resolve(args.name)
        if not ipfs.valid(key, ipfs.DAG):
            raise ValueError("Expected a property name or property CID")
        print(key)
    elif args.cmd == "list":
        if args.all or (args.catalog is None and not catalog.FILE.exists()):
            data = library.overview()
            if args.json:
                print(canonical(data).decode())
            else:
                display.library_overview(data)
            return 0
        found = listing(args.catalog, browse=True)
        if args.json:
            print(canonical(found.entries).decode())
        else:
            display.listing(found, args.catalog)
    elif args.cmd == "show":
        show(args.property, args.definition)
    elif args.cmd == "fetch":
        fetch(args)
    elif args.cmd in ("add", "update"):
        if args.expect is not None and not ipfs.valid(args.expect, ipfs.DAG):
            parser.error("--expect requires a property CID. Review it with ethotype show DOMAIN/NAME.")
        track(args.property, args.cmd == "update", args.expect)
    elif args.cmd == "outdated":
        outdated()
    elif args.cmd == "publish":
        if args.kind == "property":
            catalog.validate_name(args.name)
        if args.kind is not None and (args.expect is not None or args.domain is not None):
            parser.error("Use project flags with bare publish, or put --domain after publish catalog.")
        ipfs.require_publisher()
        if args.kind is None:
            terms = project.read()
            source = project.described(terms)
            rules = {key: terms[name] for name, key in source.entries.items()}
            print(publish_catalog(source, rules, args.domain, args.expect))
        elif args.kind == "property":
            terms = project.read()
            if args.name not in terms:
                raise ValueError("Expected a built property name from ethotype list")
            key = project.entries(terms)[args.name]
            publish_rules({key: terms[args.name]})
            print(key)
        elif args.kind == "catalog":
            source = catalog.described(args.file)
            rules = {key: property_dag.fetch(key) for key in sorted(set(source.entries.values()))}
            print(publish_catalog(source, rules, args.catalog_domain))
        else:
            prop, _ = resolve(args.property)
            using = []
            for spec in args.using or ():
                index, sep, ref = spec.partition(":")
                if not sep or index not in tuple("012345678") or not ref:
                    raise ValueError("Expected INDEX:PROPERTY, with index 0–8")
                using.append((int(index), resolve(ref)[0]))
            print(publish_proof(prop, args.runtime, args.lean, using))
    else:
        try:
            wallet = inputs.wallet_values(args.input)
        except ValueError as err:
            parser.error(str(err))
        whole = args.local or args.catalog is not None
        if len(args.inputs) != int(not whole) + int(args.runtime is None):
            parser.error("Expected a rule and a target, which is an address or a file with runtime bytecode")
        ref = None if whole else args.inputs[0]
        if args.catalog is not None and not ipfs.valid(args.catalog):
            parser.error("Expected a catalog CID")
        catalog_check = whole or ("." in ref and "/" not in ref)
        target = str(args.runtime or args.inputs[-1])
        if args.also and (catalog_check or not target.startswith("0x")):
            parser.error("--also requires one property and deployed addresses")
        if args.json and (catalog_check or args.also):
            parser.error("--json currently supports one property and one target")
        if catalog_check:
            if args.proof is not None:
                parser.error("--proof requires a single property")
            return check_all(args.catalog if whole else ref, target_of(target), wallet)
        proof = proof_source(parser, args.proof)
        target = target_of(target)
        prop, local = resolve(ref)
        if not ipfs.valid(prop, ipfs.DAG):
            raise ValueError("Expected a property CID. Use --catalog for a catalog CID")
        if args.also:
            return check_batch(prop, [target, *args.also], proof, wallet, local)
        return check(prop, target, proof, wallet, local=local, json_output=args.json, ref=ref)
    return 0


def run():
    """Report every failure in one line, with the exit codes scripts rely on."""
    try:
        toolchain.environment()
        return main()
    except KeyboardInterrupt:
        progress("Cancelled.")
        return 130
    except ERRORS as err:
        checking = sys.argv[1:2] in (["check"], ["evaluate"])
        err = error_message(err)
        if checking and "--json" in sys.argv[2:]:
            print(canonical(dict(verdict="UNKNOWN", reason=str(err))).decode())
        else:
            print("UNKNOWN" if checking else "ERROR", err, file=sys.stdout if checking else sys.stderr)
        return 2
    except Exception:
        # Python would exit with 1, which means FAIL. A bug is never a verdict.
        traceback.print_exc()
        print("ERROR This is a bug in Ethotype. Please report it.", file=sys.stderr)
        return 2
