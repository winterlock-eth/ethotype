"""One rule with its own Lean definitions, from its author to a wallet that has never seen them."""
import json
import os
from pathlib import Path
import shutil

from chain import rpc
from flow import PUBLISHER, cli, expect_proof, fetch, received, runtime_digest, scenario
from install_wallet import REPO

EXAMPLE = REPO / "examples/own-model"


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


if __name__ == "__main__":
    run_flow()
