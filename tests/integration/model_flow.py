"""One rule with its own Lean definitions, from its author to a wallet that has never seen them."""
import json
import os
from pathlib import Path
import shutil
import zlib

from chain import rpc
from flow import PUBLISHER, cli, expect_proof, fetch, received, runtime_digest, scenario
from formats import DAG, ROOT, cid, large_blocks, large_model_block, library_block, property_block, property_cid
from local import put

EXAMPLE = ROOT / "examples/own-model"
# What a proof about any contract can use: the rule follows from two things that Lean computes.
LEMMAS = """import Opcodes
namespace Lemmas

def clean (i : Opcodes.Instruction) : Bool := i.opcode != 0xf4 && i.opcode != 0xf2

theorem own (code : Demo.Code) (first : code.read 0 1 ≠ 0xef) (rest : (Opcodes.instructions code).all clean = true) :
    code.read 0 1 ≠ 0xef ∧ ∀ i ∈ Opcodes.instructions code, i.opcode ≠ 0xf4 ∧ i.opcode ≠ 0xf2 := by
  refine ⟨first, fun i found => ?_⟩
  have := List.all_eq_true.mp rest i found
  simpa [clean] using this

end Lemmas
"""
NAMED = """import Target
import Lemmas
theorem certificate : Target.property Target.runtime := Lemmas.own _ (by decide +kernel) (by decide +kernel)
"""


def runs_foreign_code(code):
    """An independent answer to the same question."""
    at = 0
    while at < len(code):
        if code[at] in (0xf2, 0xf4):
            return True
        at += code[at] - 0x5e if 0x60 <= code[at] <= 0x7f else 1
    return code[0] == 0xef


def run_flow():
    with scenario() as lab:
        author, developer = lab.work / "author", lab.work / "developer"
        for folder, files in ((author, ("Opcodes.lean", "OwnCodeOnly.lean", "ethotype.toml")),
                              (developer, ("Opcodes.lean", "ethotype.toml", "Proof.lean"))):
            folder.mkdir()
            for name in files:
                shutil.copy(EXAMPLE / name, folder)
        lab.community["HOME"], lab.developer["HOME"] = str(author), str(developer)

        cli(lab.community, PUBLISHER, "build", quiet=True)
        prop = cli(lab.community, PUBLISHER, "id", "own-code-only")
        catalog = cli(lab.community, PUBLISHER, "publish", quiet=True)
        ref = f"{catalog}/own-code-only"
        assert json.loads(lab.wallet("list", catalog, "--json")) == {"own-code-only": prop}
        shown = lab.wallet("show", ref, "--print", "Opcodes.length")
        print(shown)
        assert "def Opcodes.length" in shown and prop in shown

        # A minimal proxy (EIP-1167) hands every call to another contract.
        lab.addresses["Proxy"] = "0x" + "11" * 20
        target = lab.addresses["Simple"][2:]
        rpc(lab.url, "anvil_setCode", lab.addresses["Proxy"], f"0x363d3d373d3d3d363d73{target}5af43d82803e903d91602b57fd5bf3")
        rpc(lab.url, "evm_mine")
        block = rpc(lab.url, "eth_blockNumber")
        proof = (EXAMPLE / "Proof.lean").read_text()
        verdicts = set()
        for name in ("Simple", "Proxy"):
            addr = lab.addresses[name]
            code = rpc(lab.url, "eth_getCode", addr, block)
            runtime = developer / f"{name}.hex"
            runtime.write_text(code[2:])
            verdict = "FAIL" if runs_foreign_code(bytes.fromhex(code[2:])) else "PASS"
            verdicts.add(verdict)
            if verdict == "FAIL":
                (developer / "Proof.lean").write_text(proof.replace(": Target", ": ¬ Target"))
            else:
                (developer / "Proof.lean").write_text(proof)
            key = cli(lab.developer, PUBLISHER, "publish", "proof", ref, runtime, "--lean", developer / "Proof.lean", quiet=True)
            before = received(lab.client)
            result = lab.wallet("check", ref, addr, status=int(verdict == "FAIL"))
            expect_proof(result, verdict, block, key, runtime_digest(runtime), url=lab.url)
            assert received(lab.client) > before
            print(name, result)
        assert verdicts == {"PASS", "FAIL"}

        # A saved copy needs neither IPFS nor the author's source.
        saved = Path(lab.client["HOME"]) / "saved"
        lab.wallet("fetch", ref, "--out", saved)
        evidence = saved / "proof.pcc"
        evidence.write_bytes(fetch(lab.client, lab.reader, key))
        (saved / "code.hex").write_text(runtime.read_text())
        offline = dict(lab.client, HOME=str(saved), IPFS_PATH=str(saved / "none"), ETHOTYPE_INDEXES="disabled",
                       ELAN_HOME=lab.client.get("ELAN_HOME", os.path.expanduser("~/.elan")))
        del offline["ETH_RPC_URL"]
        result = cli(offline, lab.reader, "check", "own-code-only", "--runtime", "code.hex", "--proof", "proof.pcc",
                     status=int(verdict == "FAIL"))
        expect_proof(result, verdict, None, key, runtime_digest(runtime))
        print("Offline", result)
        in_parts(lab, developer / "Simple.hex")


def in_parts(lab, runtime):
    """The same definitions as a model in several parts, which leaves out Lean's own library.

    No command publishes such a model yet, so its blocks go to the author's node one by one. The wallet has
    only the CID of the rule and fetches everything else.
    """
    folder = lab.work / "parts"
    folder.mkdir()
    for name in ("Opcodes.lean", "OwnCodeOnly.lean", "Proof.lean"):
        shutil.copy(EXAMPLE / name, folder)
    author = dict(lab.community, HOME=str(folder))
    model = ("lean-export", "--large", "Opcodes.lean", "definitions.ndjson")
    cli(author, PUBLISHER, "lean-export", "--define-large", "Opcodes.lean", "definitions.ndjson", quiet=True)
    cli(author, PUBLISHER, *model, "--author", "OwnCodeOnly.lean", "rule.expr", quiet=True)
    cli(author, PUBLISHER, *model, "rule.expr", runtime, "Proof.lean", "proof.pcc", quiet=True)
    table, blocks = (folder / "rule.expr").read_bytes(), large_blocks((folder / "definitions.ndjson").read_bytes())
    listed = large_model_block(blocks)
    for block in (*blocks, table):
        put(lab.community, block)
    put(lab.community, listed, "dag-cbor")
    prop = put(lab.community, property_block(table, listed), "dag-cbor")
    assert prop == property_cid(table, listed), prop
    proof = Path(lab.client["HOME"]) / "parts.pcc"
    proof.write_bytes(zlib.compress((folder / "proof.pcc").read_bytes(), 9))
    before = received(lab.client)
    result = lab.wallet("check", prop, "--runtime", runtime, "--proof", proof)
    expect_proof(result, "PASS", None, cid(proof.read_bytes()), runtime_digest(runtime))
    assert received(lab.client) > before
    shown = lab.wallet("show", prop)
    assert "Opcodes." in shown and prop in shown, shown
    print(f"In {len(blocks)} part: {result}")

    # A proof can name a library of theorems. The developer pins its blocks beside the proof, and the wallet
    # fetches them because the proof names them.
    (folder / "Lemmas.lean").write_text(LEMMAS)
    (folder / "Named.lean").write_text(NAMED)
    cli(author, PUBLISHER, *model, "--define-library", "Lemmas.lean", "lemmas.ndjson", "Lemmas.own", quiet=True)
    cli(author, PUBLISHER, *model, "--library", "Lemmas.lean", "lemmas.ndjson", "rule.expr", runtime, "Named.lean",
        "named.pcc", quiet=True)
    parts = large_blocks((folder / "lemmas.ndjson").read_bytes())
    library = library_block(cid(listed, DAG), parts)
    named = (folder / "named.pcc").read_bytes()
    assert named.split(b"\n")[0].split(b" ")[4].decode() == cid(library, DAG) and b"\nc Lemmas.own\n" in named
    for block in parts:
        put(lab.developer, block)
    put(lab.developer, library, "dag-cbor")
    key = put(lab.developer, zlib.compress(named, 9))
    before = received(lab.client)
    result = lab.wallet("check", prop, "--runtime", runtime, "--proof", key)
    expect_proof(result, "PASS", None, key, runtime_digest(runtime))
    assert received(lab.client) >= before + len(library) + sum(map(len, parts))
    print(f"With a library in {len(parts)} part: {result}")


if __name__ == "__main__":
    run_flow()
