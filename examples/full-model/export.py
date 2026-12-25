#!/usr/bin/env python3
"""Turn the compiled examples into the blocks that `ethotype check` reads over IPFS.

Provisional. The formats are those of the branch `full-model` of Ethotype, which no release
has yet: a model in several parts, rules about plain bytes, libraries of theorems and proofs
that name a library. No command of the program writes them from a Lean project yet, so this
script calls the Lean programs of the branch one by one. Run `python3 build.py` first.

  python3 export.py            write everything and compare with published.json
  python3 export.py --record   write everything and replace published.json
  python3 export.py --roots    also choose the start of the general library again

What is written:

  model     what `Jaune.ExecChronology` defines and everything that needs, without Lean's
            own Init and Std. No rule and no file of this folder is in it.
  rules     one table for each rule: the rule as one term over the model.
  general   a library on the model: what the names in general.roots need from Mathlib,
            Jaune, Blanc and `lib/`, with the proofs of the theorems. The names are what the
            first three proofs used from outside the folders of their contracts.
  weth9, wethhook   one library for each contract on the general one: its certificate, its
            theorems and whatever else they need that the general library lacks.

The general library stays as it is when a contract is added: general.roots is a file, and a
new contract gets a library of its own on top. `--roots` writes that file again from the proofs
of all contracts. That changes the general library, and with it every library and proof on it.
  proofs    one table for each rule and contract. It names the library of the contract.
  blocks    all of that as IPFS blocks, an index of the proofs and manifest.json.

Environment, besides that of build.py:
  ETHOTYPE_SOURCE             a checkout of Ethotype's branch `full-model` with
                              target/release/ethotype built
  ETHOTYPE_FULL_MODEL_EXPORT  where everything goes (default
                              ~/.cache/ethotype-full-model/export)
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import sys
import zlib

import build

HERE = Path(__file__).resolve().parent
SOURCE = Path(os.environ.get("ETHOTYPE_SOURCE", Path.home() / "ethotype"))
OUT = Path(os.environ.get("ETHOTYPE_FULL_MODEL_EXPORT", build.CACHE / "export"))
PROGRAM = SOURCE / "target/release/ethotype"
RECORD = HERE / "published.json"
ROOTS = HERE / "general.roots"

MODEL = "Jaune.ExecChronology"
# The limits that the program gives Lean for a model in several parts and for a library:
# bytes of text, and steps of the kernel.
MODEL_LIMITS = ["100663296", "20000000"]
LIBRARY_LIMITS = ["100663296", "120000000"]
# name in a catalog -> (module, the definition that is the rule, where the checker takes each
# Nat input of the rule from, Lean options that the proof of such a rule needs)
RULES = {
    "quiet-transfer": ("rules.QuietTransfer", "QuietTransfer", [], []),
    "manager-only-entry": ("rules.ManagerOnlyEntry", "ManagerOnlyEntryMainnet", [], []),
    "exact-transfer": ("rules.ExactTransferTerm", "ExactTransferTerm", [], []),
    # The term of this rule has a `match`. The elaborator unfolds it only without smart unfolding.
    "signer-only-payment": ("rules.SignerOnlyPayment", "SignerOnlyPayment", ["storage:0", "wallet:signer"],
                            ["smartUnfolding false"]),
}
# folder of a contract -> (rule, module, theorem) for each proof. A rule with inputs holds for some
# inputs and not for others, and its theorem says for which: `theorem x1 … xn : Rule code x1 … xn ↔
# evaluate x1 … xn = true`. Such a proof has three things more: the evaluator, written with the
# inputs as x1 … xn, some inputs that it accepts and some that it refuses.
CONTRACTS = {
    "weth9": [("quiet-transfer", "weth9.QuietTransfer", "Weth9.quiet_transfer"),
              ("exact-transfer", "weth9.ExactTransferTerm", "Weth9.exact_transfer_term")],
    "wethhook": [("manager-only-entry", "wethhook.ManagerOnlyEntry", "Wethhook.manager_only_entry")],
    "dai": [("quiet-transfer", "dai.QuietTransfer", "Dai.quiet_transfer"),
            ("exact-transfer", "dai.ExactTransferTerm", "Dai.exact_transfer_term")],
    "account": [("signer-only-payment", "account.SignerOnlyPayment", "Account.signer_only_payment",
                 "decide (x2 ≠ 0 ∧ x1 = x2)", ["7", "7"], ["7", "8"])],
}
CHECKER = ["Bytecode", "ExitModel", "PccCodec", "PccModel", "PccPack", "Predicate"]

# What the theorems about the contracts use from elsewhere, for `--roots`. These names are the
# start of the general library. A name that a command line cannot spell is left to the library
# of the contract, which then holds it itself.
FRONTIER = """import Lean
open Lean

def origin (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)).getD .anonymous

partial def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let module :: rest := args | throw <| IO.userError "usage"
  let prefixes := (rest.takeWhile (· != "--")).map (·.toName)
  let roots := ((rest.dropWhile (· != "--")).drop 1).map (·.toName)
  let env ← importModules #[{module := module.toName}] {}
  let base ← importModules #[{module := `Init}, {module := `Std}] {}
  let own := fun (n : Name) => prefixes.any (·.isPrefixOf (origin env n))
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw <| IO.userError s!"missing {n}"
    unless own n do
      if !base.contains n && (n.toString false).toName == n then found := found.insert n
      continue
    let used := info.type.getUsedConstants ++ (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    todo := used.toList ++ todo
  for n in found do IO.println (n.toString false)
"""



def target(inputs):
    """The bytes and the rule of one proof, as the checker has them."""
    return f"""import Predicate
import Bytecode
import {MODEL}
namespace Target
set_option maxRecDepth 8192 in
noncomputable def runtime : ByteArray := runtimeBytes%
def property : ByteArray → {"Nat → " * inputs}Prop := predicate% {MODEL}
end Target
"""


def proof(module, theorem, inputs, options, evaluator):
    """The theorem in the form that the checker takes. The elaborator compares the bytes of the
    theorem with those of the target one by one, which takes a deep recursion."""
    options = "".join(f"set_option {option} in\n" for option in ["maxRecDepth 100000", *options])
    if not inputs:
        return (f"import Target\nimport {module}\n\n{options}"
                f"theorem certificate : Target.property Target.runtime := {theorem}\n")
    names = " ".join(f"x{at + 1}" for at in range(inputs))
    return (f"import Target\nimport {module}\n\ndef evaluate ({names} : Nat) : Bool := {evaluator}\n\n{options}"
            f"theorem certificate ({names} : Nat) :\n    Target.property Target.runtime {names} ↔ "
            f"evaluate {names} = true :=\n  {theorem} {names}\n")


def formats():
    """The formats as Ethotype's tests write them a second time, without the program."""
    sys.path.insert(0, str(SOURCE / "tests/integration"))
    import formats as found
    return found


def run(command, cwd, environment, capture=False, statuses=(0,)):
    print("$ " + " ".join(str(part) if len(str(part)) < 60 else str(part)[:57] + "…" for part in command), flush=True)
    done = subprocess.run(list(map(str, command)), cwd=cwd, env=environment, text=True,
                          stdout=subprocess.PIPE if capture else None)
    if done.returncode not in statuses:
        raise SystemExit(f"failed with status {done.returncode}")
    return done.stdout


def lean(environment, *arguments, cwd, capture=False):
    return run(["lean", "-j1", "-s", "262144", *arguments], cwd, environment, capture)


def compile_into(folder, name, text, environment):
    """Compile a small module of this export."""
    source = folder / f"{name}.lean"
    source.write_text(text)
    lean(environment, "-o", folder / f"{name}.olean", source.name, cwd=folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true", help="replace published.json")
    parser.add_argument("--roots", action="store_true", help="replace general.roots, which changes every library")
    arguments = parser.parse_args()
    if not PROGRAM.exists():
        raise SystemExit(f"{PROGRAM} is missing. Build Ethotype's branch full-model and name it in ETHOTYPE_SOURCE")
    shutil.rmtree(OUT, ignore_errors=True)
    mods, own, work = OUT / "checker", OUT / "own", OUT / "work"
    for folder in (mods, own, work / "rules", work / "proofs", OUT / "blocks", OUT / "home"):
        folder.mkdir(parents=True)
    (OUT / "home").chmod(0o700)
    environment = build.lean_environment()
    environment["LEAN_PATH"] = os.pathsep.join([str(own), str(mods), environment["LEAN_PATH"]])
    # The program keeps its files in a home of its own. Lean stays the installed one: without this,
    # elan would look for its toolchains in the new home and download Lean again.
    environment.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    environment["HOME"] = str(OUT / "home")

    # The checker's own modules, compiled alone as the program compiles them.
    alone = dict(environment, LEAN_PATH=str(mods))
    for name in CHECKER:
        run(["lean", "-j1", "-s", "65536", "-o", mods / f"{name}.olean", f"{name}.lean"], SOURCE / "lean", alone)
    for name in ("PccExport", "Prove"):
        shutil.copy(SOURCE / "lean" / f"{name}.lean", work)
    (work / "Frontier.lean").write_text(FRONTIER)

    # The model.
    model = work / "model.ndjson"
    lean(environment, "--run", "PccExport.lean", MODEL, model, cwd=work)
    below = ["--large", model, *MODEL_LIMITS]

    # The rules, each as a table over the model.
    compile_into(own, "Question", "".join(f"import {module}\n" for module, *_ in RULES.values()), environment)
    for label, (_, name, inputs, _) in RULES.items():
        lean(environment, "--run", "Prove.lean", *below, "author", name, " ".join(["predicate-v1", *inputs]),
             work / "rules" / f"{label}.expr", cwd=work)

    # The libraries.
    theorems = [theorem for proofs in CONTRACTS.values() for _, _, theorem, *_ in proofs]
    compile_into(own, "Shelf", "".join(f"import {module}\n" for proofs in CONTRACTS.values()
                                       for _, module, *_ in proofs), environment)
    if arguments.roots:
        ROOTS.write_text(lean(environment, "--run", "Frontier.lean", "Shelf", *CONTRACTS, "--", *theorems,
                              cwd=work, capture=True))
        print(f"wrote {ROOTS.name}")
    # The order of the names decides the order of the text, and so the CID.
    roots = ROOTS.read_text().split()
    print(f"the general library starts from {len(roots)} names")
    lean(environment, "--run", "PccExport.lean", *below, "library", "Shelf", work / "general.ndjson", *roots, cwd=work)
    f = formats()
    model_parts = f.large_blocks(model.read_bytes())
    model_block = f.large_model_block(model_parts)
    blocks = {}

    def keep(data, codec=None):
        key = f.cid(data, f.DAG) if codec else f.cid(data)
        blocks[key] = (data, "dag-cbor" if codec else "raw")
        return key

    for part in model_parts:
        keep(part)
    model_cid = keep(model_block, f.DAG)

    def library(name, base):
        parts = f.large_blocks((work / f"{name}.ndjson").read_bytes())
        for part in parts:
            keep(part)
        return keep(f.library_block(base, parts), f.DAG)

    general = library("general", model_cid)
    libraries = {"general": general}
    on_general = [*below, "--library", general, work / "general.ndjson", *LIBRARY_LIMITS]
    for contract, proofs in CONTRACTS.items():
        lean(environment, "--run", "PccExport.lean", *on_general, "library", "Shelf", work / f"{contract}.ndjson",
             *[theorem for _, _, theorem, *_ in proofs], cwd=work)
        libraries[contract] = library(contract, general)

    # The rules as blocks.
    rules = {}
    for label in RULES:
        table = (work / "rules" / f"{label}.expr").read_bytes()
        keep(table)
        rules[label] = keep(f.property_block(table, model_block), f.DAG)

    # The proofs. The program's checker reads each one again from the files.
    proofs, index = {}, {"format": "pcc-index-v1"}
    for contract, listed in CONTRACTS.items():
        code = bytes.fromhex((HERE / contract / f"{contract}.hex").read_text().strip().removeprefix("0x"))
        digest = sha256(code).hexdigest()
        top = ["--library", libraries[contract], work / f"{contract}.ndjson", *LIBRARY_LIMITS]
        for label, module, theorem, *more in listed:
            inputs, options = RULES[label][2:]
            evaluator, accepted, refused = more if inputs else (None, [], None)
            folder = work / "proofs" / f"{label}-{contract}"
            folder.mkdir()
            shutil.copy(work / "rules" / f"{label}.expr", folder / "predicate.expr")
            (folder / "runtime.hex").write_text(code.hex())
            local = dict(environment, LEAN_PATH=os.pathsep.join([str(folder), environment["LEAN_PATH"]]))
            compile_into(folder, "Target", target(len(inputs)), local)
            compile_into(folder, "Proof", proof(module, theorem, len(inputs), options, evaluator), local)
            lean(local, "--run", work / "Prove.lean", *on_general, *top, "certificate", "runtime.hex", digest,
                 "proof.pcc", cwd=folder)

            def check(values):
                # The program ends with status 1 when it says FAIL.
                return run([PROGRAM, "lean-check", "--large", model, "--library", work / "general.ndjson",
                            "--library", work / f"{contract}.ndjson", "verify", "predicate.expr", "runtime.hex",
                            "proof.pcc", *values], folder, environment, capture=True, statuses=(0, 1)).strip()

            verdict = check(accepted)
            table = (folder / "proof.pcc").read_bytes()
            head = table.split(b"\n")[0].decode().split(" ")
            # The head of a proof with an evaluator ends with the row of the table where the theorem starts.
            sign, fields = ("EVAL", 6) if inputs else ("PASS", 5)
            named = ["proof-v3", sign, str(len(code)), digest, libraries[contract]]
            if verdict != "PASS" or head[:5] != named or len(head) != fields:
                raise SystemExit(f"{label} for {contract}: the checker says {verdict} for {head}")
            if inputs and check(refused) != "FAIL":
                raise SystemExit(f"{label} for {contract}: the checker does not say FAIL for {refused}")
            block = keep(zlib.compress(table, 9))
            index[f.lookup_key(rules[label], digest)] = f.Link(block)
            proofs[f"{label}/{contract}"] = {"property": rules[label], "runtime_sha256": digest,
                                             "runtime_bytes": len(code), "proof": block,
                                             "library": libraries[contract], "checker": verdict}
    index_cid = keep(f.dag_cbor(index), f.DAG)

    for key, (data, _) in blocks.items():
        (OUT / "blocks" / key).write_bytes(data)
    found = {"model": model_cid, "libraries": libraries, "rules": rules, "proofs": proofs, "index": index_cid}
    manifest = dict(found, blocks={key: codec for key, (_, codec) in blocks.items()},
                    bytes=sum(len(data) for data, _ in blocks.values()))
    (OUT / "blocks" / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    print(f"{len(blocks)} blocks, {manifest['bytes']} bytes, in {OUT / 'blocks'}")
    if arguments.record:
        RECORD.write_text(json.dumps(found, indent=1) + "\n")
        print(f"wrote {RECORD.name}")
    elif not RECORD.exists() or json.loads(RECORD.read_text()) != found:
        print(json.dumps(found, indent=1))
        raise SystemExit(f"DIFFERENT from {RECORD.name}")
    else:
        print(f"same as {RECORD.name}")


if __name__ == "__main__":
    main()
