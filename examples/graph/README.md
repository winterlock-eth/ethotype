# Can two rules share a proof?

An account lists two candidate payment handlers. The wallet requires both to attempt zero payment to outsiders. It also requires the first to attempt the full balance for the owner.

Run from the [repository root](../../README.md) with the [local demo tools](../../docs/ipfs.md#run-the-whole-exchange-locally).

```sh
./tools/examples graph
```

```mermaid
flowchart BT
    GA["Guarded A"] --> SA["A pays no outsider"]
    GA --> PA["A attempts full payment to owner"]
    GB["Guarded B"] --> SB["B pays no outsider"]
    SA --> R["Candidates and owner match the wallet rule"]
    PA --> R
    SB --> R
```

The [wallet property](Candidates.lean) fixes the [observations](ethotype.toml). Slot 1 supplies handler A, slot 2 supplies handler B and slot 0 supplies the owner. The wallet compares that owner with its own local input. The [test](../../tests/integration/graph_flow.py) starts six private IPFS nodes and a fresh wallet. The wallet needs only the final property CID, account and expected owner.

```sh
ethotype check "$candidates" "$account" --input owner="$alice"
```

The demo checks the six proof CIDs against the online result, then passes the same claims and observations to a fresh [offline verifier](../../docs/ipfs.md#verify-offline). This second process has no access to the wallet’s resolver, CLI or RPC adapter.

## What the proof authors publish

The examples use the [Guarded](../composition/Guarded.lean) property and [A](../composition/A.lean) and [B](../composition/B.lean) proofs from the proxy example. Each publisher sets `ETHOTYPE_PUBLISH_INDEX` to their [index name](../../docs/ipfs.md#proof-indexes). The wallet includes all those names in `ETHOTYPE_INDEXES`. Each shell variable below stands for a published property CID. The hex files contain the deployed runtime bytes.

```sh
ethotype publish proof "$guarded" A.hex --lean ../composition/A.lean
ethotype publish proof "$guarded" B.hex --lean ../composition/B.lean

ethotype publish proof "$safe" A.hex --lean Safe.lean --using "0:$guarded"
ethotype publish proof "$paid" A.hex --lean Paid.lean --using "0:$guarded"
ethotype publish proof "$safe" B.hex --lean Safe.lean --using "0:$guarded"

ethotype publish proof "$candidates" Account.hex --lean Link.lean \
  --using "1:$safe" "1:$paid" "2:$safe"
```

Position 0 means the current proof's target. In the [final theorem](Link.lean), positions 1 and 2 mean the first and second code inputs. The wallet checks six proofs. [Safe](Safe.lean) and [Paid](Paid.lean) both use the same checked fact about A.

| Change | Wallet result |
| --- | --- |
| Both handlers proved and owner matches | PASS |
| Wallet supplies a different owner | FAIL |
| Slot 2 points to code with no proof | UNKNOWN |
| Restore the original code | PASS |
| Replace the shared proof with invalid evidence | UNKNOWN |

In one private run the six compressed proof blocks totaled 7,966 bytes. The fresh wallet received 16,188 bytes over Bitswap, including properties and discovery data. This excludes the installed checker and the RPC reads.

The fixture actually routes calls through slot 1. This rule vets the two listed handlers in a small model of attempted payments. The [proxy example](../composition/) includes a claim about routing.
