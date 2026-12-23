"""One IPFS proof, two wallet expectations and a change to Anvil storage."""
import argparse

from chain import rpc
from flow import expect_proof, publish_example, received, runtime_digest, scenario, size


def run_flow():
    with scenario() as lab:
        addr = lab.addresses["ImmediateExit"]
        owner, other = rpc(lab.url, "eth_accounts")[:2]
        runtime = lab.build / "ImmediateExit.hex"
        digest = runtime_digest(runtime)

        prop, proof = publish_example("owner-check", runtime, lab.community, lab.developer, lab.client)
        print("The runtime must be shorter than 512 bytes and slot 0 must match the expected owner.")
        print("This assumes the storage layout. It cannot establish spending authority.")
        print("Alice", owner)
        print("Bob  ", other)
        print()
        print("Block   Slot 0    Expected    Result")

        def check(expected, block, verdict):
            args = ("--input", f"owner={expected}") if expected else ()
            status = {"PASS": 0, "FAIL": 1, "UNKNOWN": 2}[verdict]
            # The wallet receives no proof CID. Verify the discovered CID afterwards.
            result = lab.wallet("check", prop, addr, *args, status=status)
            label = {owner: "Alice", other: "Bob", None: "missing"}
            stored = owner if block == before else other
            print(f"{block:<8}{label[stored]:<10}{label[expected]:<12}{result.split()[0]}")
            fields = result.split()
            assert fields[0] == verdict
            if verdict != "UNKNOWN":
                expect_proof(result, verdict, block, proof, digest, url=lab.url)

        before = rpc(lab.url, "eth_blockNumber")
        assert int(rpc(lab.url, "eth_getStorageAt", addr, "0x0", before), 16) == int(owner, 16)
        check(owner, before, "PASS")
        assert received(lab.client) >= size(lab.developer, proof)
        check(other, before, "FAIL")
        check(None, before, "UNKNOWN")

        # A test-only Anvil mutation changes the stored word without redeploying
        # the contract or publishing a second proof.
        rpc(lab.url, "anvil_setStorageAt", addr, "0x0", "0x" + other[2:].zfill(64))
        rpc(lab.url, "evm_mine")
        after = rpc(lab.url, "eth_blockNumber")
        assert int(after, 16) > int(before, 16)
        assert int(rpc(lab.url, "eth_getStorageAt", addr, "0x0", after), 16) == int(other, 16)
        check(owner, after, "FAIL")
        check(other, after, "PASS")
        print("Both wallet expectations reversed after slot 0 changed. Same runtime, same proof.")


if __name__ == "__main__":
    argparse.ArgumentParser(prog="./tools/examples inputs", description=__doc__).parse_args()
    run_flow()
