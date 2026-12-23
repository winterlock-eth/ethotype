"""One proof graph checks two candidate runtimes and shares a premise across branches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import tempfile
from unittest.mock import patch
import zlib

from chain import anvil, rpc
from composition_flow import (
    A, B, EXAMPLE as COMPOSITION, OPEN, PROXY, deploy, digest, expect_graph,
    ipfs, proxy, publish_proof, publish_rules, set_implementation,
)
from flow import cli, received
from install_wallet import REPO, install, install_verifier, validate
from local import swarm
from offline import replay
from ethotype import ethereum, inputs, property_dag, resolver

GRAPH = REPO / "examples/graph"


def deploy_candidates(url):
    sender, owner, other = rpc(url, "eth_accounts")[:3]
    first, second, unrestricted = [deploy(url, sender, code) for code in (A, B, OPEN)]
    target = proxy(url, sender, owner, first, second)
    # This fixture routes calls to slot 1 only. The rule examines both candidates.
    for slot, expected in enumerate((owner, first, second)):
        observed = rpc(url, "eth_getStorageAt", target, hex(slot), "latest")
        if int(observed, 16) != int(expected, 16):
            raise RuntimeError(f"Unexpected word in slot {slot}")
    return target, owner, other, first, second, unrestricted


def corrupt_premise(developer, client, rule, original):
    """Keep A's header and replace its proof with a number. Confirm discovery separately."""
    with patch.dict(os.environ, developer, clear=True):
        header, _ = zlib.decompress(ipfs.get(original)).split(b"\n", 1)
        forged = ipfs.put(zlib.compress(header + b"\nn 1\n"))
        ipfs.announce(rule, digest(A), forged)
    with patch.dict(os.environ, client, clear=True):
        if list(ipfs.discover(rule, digest(A))) != [forged]:
            raise RuntimeError("The replacement proof did not supersede the original")


def run_flow():
    with tempfile.TemporaryDirectory(prefix="ethotype-graph-") as tmp, anvil(Path(tmp)) as url, \
            swarm(publishers=5) as nodes:
        community, developer, safety, payments, architect, client = nodes
        wallet = install(Path(tmp) / "wallet")
        client["ETH_RPC_URL"] = url
        target, owner, other, first, second, unrestricted = deploy_candidates(url)
        rules = publish_rules(community, {
            "guarded": COMPOSITION, "outsider-safe": GRAPH, "owner-paid": GRAPH, "candidates": GRAPH,
        })
        print("Candidates property", rules["candidates"])

        # A publisher can prove an implication before the premise proof is available.
        guard = (0, rules["guarded"])
        with ThreadPoolExecutor(max_workers=3) as pool:
            final = pool.submit(publish_proof, architect, rules["candidates"], GRAPH / "Link.lean", PROXY,
                                (1, rules["outsider-safe"]), (1, rules["owner-paid"]), (2, rules["outsider-safe"]))
            shared = pool.submit(publish_proof, developer, rules["guarded"], COMPOSITION / "A.lean", A)
            safe_a = pool.submit(publish_proof, safety, rules["outsider-safe"], GRAPH / "Safe.lean", A, guard)
            paid_a = pool.submit(publish_proof, payments, rules["owner-paid"], GRAPH / "Paid.lean", A, guard)
            guard_b = pool.submit(publish_proof, developer, rules["guarded"], COMPOSITION / "B.lean", B)
            safe_b = pool.submit(publish_proof, safety, rules["outsider-safe"], GRAPH / "Safe.lean", B, guard)
            link = final.result()
            # Postorder visits the Guarded(A) proof once, despite its two consumers.
            components = [job.result() for job in (shared, safe_a, paid_a, guard_b, safe_b)]
        if received(client) or not all(received(node) for node in (developer, safety, payments, architect)):
            raise RuntimeError("Expected independent publisher downloads and a cold wallet")

        def check(label, expected, verdict):
            block = rpc(url, "eth_blockNumber")
            result = cli(client, wallet / "ethotype/__main__.py", "check", rules["candidates"], target,
                         "--input", f"owner={expected}", status={"PASS": 0, "FAIL": 1, "UNKNOWN": 2}[verdict])
            if verdict != "UNKNOWN":
                expect_graph(result, verdict, block, link, url, (first, second), components)
            elif not result.startswith("UNKNOWN "):
                raise RuntimeError(f"Expected UNKNOWN, got {result}")
            print(f"{label:<44} {verdict}")

        check("A and B, five distinct component proofs", owner, "PASS")
        print(f"Fresh wallet received {received(client)} Bitswap bytes")
        with patch.dict(os.environ, client, clear=True):
            prop = rules["candidates"]
            rule = property_dag.fetch(prop)
            codes, _, rows = resolver.observe([ethereum.subject(target)], inputs.names(rule),
                                              {"owner": int(owner, 16)})
            claims = next(resolver.resolve(prop, rule, codes))
        if [ipfs.cid(c.proof) for c in claims] != [*components, link]:
            raise RuntimeError("Offline replay must use the same six proofs as the online check")
        replay(install_verifier(Path(tmp) / "offline"), client, prop, codes, rows, claims)
        print(f"{'Offline replay of the same six claims':<44} PASS")
        check("Wrong expected owner", other, "FAIL")
        set_implementation(url, target, unrestricted, slot=2)
        check("Unproven replacement in slot 2", owner, "UNKNOWN")
        set_implementation(url, target, second, slot=2)
        check("Original B restored", owner, "PASS")
        corrupt_premise(developer, client, rules["guarded"], components[0])
        check("Mutated shared proof for A", owner, "UNKNOWN")
        validate(wallet)


if __name__ == "__main__":
    argparse.ArgumentParser(prog="./tools/examples graph", description=__doc__).parse_args()
    run_flow()
