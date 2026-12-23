"""Publish a new Lean property, prove it and reject replay against another rule."""
import json
import os
from pathlib import Path
import sys
from unittest.mock import patch

from chain import rpc
from flow import PUBLISHER, expect_proof, cli, received, runtime_digest, scenario, size
from install_wallet import ROOT

sys.path.insert(0, str(ROOT))
from ethotype import ipfs, models, property_dag


def run_flow():
    with scenario() as lab:
        addr = lab.addresses["ImmediateExit"]
        block = rpc(lab.url, "eth_blockNumber")
        runtime = lab.build / "ImmediateExit.hex"
        digest = runtime_digest(runtime)

        # Keep the author's working tree independent of every IPFS repository.
        project = lab.work / "project"
        project.mkdir()
        lab.community["HOME"] = str(project)
        offline = dict(lab.community, PATH=str(lab.work) + os.pathsep + lab.community["PATH"])
        del offline["IPFS_PATH"]
        guard = lab.work / "ipfs"
        guard.write_text('#!/bin/sh\ntouch "$HOME/ipfs-called"\nexit 99\n')
        guard.chmod(0o700)
        cli(offline, PUBLISHER, "init")
        config = project / "ethotype.toml"
        assert config.is_file()
        config.write_text('[properties]\nsmall = "Small.lean"\n')

        def publish(bound):
            (project / "Small.lean").write_text(
                f"import Bytecode\ndef Small (code : Demo.Code) : Prop := code.size < {bound}\n")
            reviewed = cli(offline, PUBLISHER, "build")
            local = json.loads(cli(offline, PUBLISHER, "list", "--json"))
            assert not (project / "ipfs-called").exists()
            key = cli(lab.community, PUBLISHER, "publish", "--expect", reviewed, "--domain", "example.org")
            assert key == reviewed
            assert ipfs.valid(key)
            entries = json.loads(lab.wallet("list", key, "--json"))
            assert entries == local
            assert set(entries) == {"small"} and ipfs.valid(entries["small"], ipfs.DAG)
            ref = f"{key}/small"
            shown = lab.wallet("show", ref)
            print(ref, shown, sep="\n")
            assert entries["small"] in shown
            assert property_dag.model_cid(models.BYTECODE) in shown
            return ref, entries["small"]

        ref, prop = publish(512)
        missing = lab.wallet("check", ref, addr, status=2)
        assert missing.startswith(f"UNKNOWN block={block} no valid proof")
        print("Before publication:", missing)

        source = Path(lab.developer["HOME"]) / "Proof.lean"
        source.write_text("import Target\ntheorem certificate : Target.property Target.runtime := by\n  change Target.runtime.size < 512\n  decide\n")
        proof = cli(lab.developer, PUBLISHER, "publish", "proof", ref, runtime, "--lean", source)
        assert ipfs.valid(proof)
        before = received(lab.client)
        result = lab.wallet("check", ref, addr)
        expect_proof(result, "PASS", block, proof, digest, url=lab.url)
        assert received(lab.client) - before >= size(lab.developer, proof)
        print("Verified:", result)

        # Recheck independently acquired code without RPC or provider discovery.
        supplied = Path(lab.client["HOME"]) / "account.hex"
        supplied.write_text(rpc(lab.url, "eth_getCode", addr, block))
        direct = dict(lab.client, ETHOTYPE_INDEXES="disabled")
        del direct["ETH_RPC_URL"]
        explicit = ("check", prop, "--runtime", supplied, "--proof", proof)
        result = cli(direct, lab.reader, *explicit)
        expect_proof(result, "PASS", None, proof, digest)
        print("Supplied bytes:", result)
        supplied.write_text("0x00")
        assert cli(direct, lab.reader, *explicit, status=2).startswith("UNKNOWN source=runtime")

        # A provider advertises the same proof under a different property.
        # Check that it really was discoverable so UNKNOWN cannot be a lookup miss.
        other_ref, other = publish(1)
        assert other != prop and other_ref != ref
        with patch.dict(os.environ, lab.developer, clear=True):
            ipfs.announce(other, digest, proof)
        with patch.dict(os.environ, lab.client, clear=True):
            assert proof in ipfs.discover(other, digest)
        refused = lab.wallet("check", other_ref, addr, status=2)
        assert refused.startswith(f"UNKNOWN block={block} no valid proof")
        print("Replayed against code.size < 1:", refused)


if __name__ == "__main__":
    run_flow()
