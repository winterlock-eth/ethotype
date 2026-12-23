# One proof across owner changes

This example checks two conditions. The deployed code must be shorter than 512 bytes and storage slot 0 must match the wallet's expected owner. It assumes the storage layout. A matching word alone cannot establish who can spend.

Run the [private demo](../../tests/integration/inputs_flow.py) from the repository root with [Lean, Foundry and Kubo](../../docs/ipfs.md#run-the-whole-exchange-locally).

```sh
./tools/examples inputs
```

The test publishes a single proof, asks about two different owners, then changes slot 0 on a temporary Anvil chain. The wallet starts with an empty IPFS store.

| Contract state | Wallet expects Alice | Wallet expects Bob | Expected owner missing |
| --- | --- | --- | --- |
| Slot 0 contains Alice | PASS | FAIL | UNKNOWN |
| Slot 0 contains Bob | FAIL | PASS | UNKNOWN |

## What changes at runtime?

```mermaid
flowchart TD
    A["Rule author declares slot 0 and expected owner"] --> P["Property CID"]
    P --> D["Developer proves the comparison correct for every pair of values"]
    D --> I["One proof on IPFS"]
    I --> K["Wallet checks the equivalence in Lean"]
    P --> K
    R["One RPC block hash"] --> B["Runtime bytes"]
    R --> S["Slot 0"]
    B --> K
    K --> V["Check the comparison on current values"]
    S --> V
    W["Wallet's expected owner"] --> V
    V --> Y["PASS or FAIL"]
```

The [author](OwnerCheck.lean) specifies the order of the arguments in [ethotype.toml](ethotype.toml). The first argument is always the runtime. The input sources and their order are part of the property CID.

```toml
[properties]
owner-check = { file = "OwnerCheck.lean", inputs = ["storage:0", "wallet:owner"] }
```

The [developer](Proof.lean) supplies a Boolean function and proves it agrees with the property for every possible pair of values. This is the entire theorem statement.

```lean
theorem certificate (owner expected : Nat) :
    Target.property Target.runtime owner expected ↔ evaluate owner expected = true
```

The author and developer can publish before knowing the owner. The wallet checks the equivalence and uses Lean's kernel to reduce the comparison. A missing input, invalid proof or inconclusive reduction yields UNKNOWN.

## Try each role separately

Run the following commands on the respective machines with [Kubo running](../../docs/catalogs.md#publish-from-a-shared-node). The developer needs the property CID and its own compiled runtime. The wallet needs the property CID, a deployed address, a trusted RPC and the expected owner.

```sh
# Author, in this directory
ethotype build
ethotype show owner-check
ethotype publish property owner-check

# Developer, in the directory containing the proof
proof=$(ethotype publish proof "$property" runtime.hex --lean Proof.lean)

# Wallet
ethotype check "$property" "$address" --proof "$proof" --input owner="$expected_owner"
```

A wallet may combine this check with an independent [right-to-exit rule](../wallet-rules/RightToExit.lean) in a catalog. The two rules answer different questions about the selected deployment.
