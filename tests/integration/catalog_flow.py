"""Private catalog test. DNS responses are fixtures. IPFS, EVM and Lean are real."""
import os

from chain import rpc
from e2e import controller_proof, publish_rule
from flow import PUBLISHER, expect_proof, fetch, cli, runtime_digest, scenario


def run_flow():
    with scenario() as lab:
        addr = lab.addresses["DelayedExit"]
        dns = lab.work / "delv"
        dns.write_text("""#!/bin/sh
set -eu
test "$*" = '+nottl +noclass +nodnssec +trust -q _dnslink.pcc.example.org. -t TXT'
echo '; fully validated'
echo "_dnslink.pcc.example.org. TXT \\"dnslink=/ipfs/$TEST_RECORD\\""
""")
        dns.chmod(0o700)
        for env in (lab.developer, lab.client):
            env["PATH"] = str(lab.work) + os.pathsep + env["PATH"]

        def publish(hours):
            prop, key = publish_rule(lab.community, hours, domain="example.org")
            for env in (lab.developer, lab.client):
                env["TEST_RECORD"] = key
            return prop, key

        original, snapshot = publish("48")
        ref = "example.org/exit"
        assert lab.wallet("list", "example.org") == f"{ref}  {original}"
        assert lab.wallet("list", snapshot) == f"{snapshot}/exit  {original}"
        shown = lab.wallet("show", ref)
        assert original in shown and "Exit.Policy code 172800#256" in shown
        for clause in ("Exit.ExitWithin", "Exit.NoOutsiderWrites", "Exit.PreservesTime"):
            assert clause in shown
        assert fetch(lab.client, lab.reader, ref) == fetch(lab.client, lab.reader, original)
        assert len(fetch(lab.client, lab.reader, "--definitions", ref)) == 1298108
        assert original in lab.wallet("add", ref)
        assert fetch(lab.client, lab.reader, "exit") == fetch(lab.client, lab.reader, ref)
        assert not lab.wallet("outdated")
        assert original in lab.wallet("list")
        runtime = lab.build / "DelayedExit.hex"
        proof = cli(lab.developer, PUBLISHER, "publish", "proof", ref, runtime,
                    "--lean", controller_proof(lab.build, "DelayedExit"))
        block = rpc(lab.url, "eth_blockNumber")

        def check_catalog(*args):
            result = lab.wallet("check", *args, addr)
            label, details = result.split(" ", 1)
            verdict, prop = details.rsplit(" ", 1)
            assert label == "exit" and prop == f"property={original}"
            expect_proof(verdict, "PASS", block, proof, runtime_digest(runtime), url=lab.url)
            return result

        print("Whole-domain check:", check_catalog("example.org"))
        new, changed = publish("0")
        assert changed != snapshot
        assert lab.wallet("outdated") == f"{ref} {original} -> {new}"
        assert new in lab.wallet("show", ref)
        assert original in lab.wallet("show", snapshot + "/exit")
        assert original in lab.wallet("show", "exit")
        assert "UNKNOWN" in lab.wallet("check", ref, addr, status=2)
        check_catalog("--local")
        check_catalog("--catalog", snapshot)
        lab.wallet("update", ref, "--expect", original, status=2)
        assert original in lab.wallet("list")
        assert new in lab.wallet("update", ref, "--expect", new)
        assert new in lab.wallet("show", "exit")
        assert not lab.wallet("outdated")
        assert "UNKNOWN" in lab.wallet("check", "exit", addr, status=2)
        print("Pinned choice survived domain rotation until explicit update.")


if __name__ == "__main__":
    run_flow()
