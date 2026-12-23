# Verify two exit proofs offline

From the checkout, run `ethotype setup`, then `./tools/examples quickstart`. The [demo](../../tests/integration/quickstart.py) uses the same [offline verifier](../../src/ethotype/verifier.py) as `ethotype check`. It checks both the rule and the proof against the supplied runtime bytes.

```text
PASS  ImmediateExit  The owner can switch in one call.
FAIL  VendorVeto     The vendor can block the switch.
```

The demo succeeds when Lean establishes both results. A failed proof check would produce UNKNOWN.

## Inspect the question

The [Lean rule](../wallet-rules/RightToExit.lean) asks whether the owner can change implementations within 172,800 seconds. [RightToExit.expr](RightToExit.expr) is its 194-byte expression table. The verifier derives the property CID from this table and the installed model, then compares it to the pinned CID.

```text
bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4
```

[ImmediateExit](../../tests/contracts/src/Exit.sol) accepts a new implementation directly from the owner. VendorVeto requires prior approval. [The counterexample](../../tests/contracts/Exit.lean) starts with no approval and a silent vendor.

## Inspect the evidence

Each file is a compressed proof block. The example uses runtime hex from [tests/contracts/runtime](../../tests/contracts/runtime/). The installed checker reads data from the proof blocks. It never compiles code supplied inside a block.

| File | Compressed bytes | Proof CID |
| --- | ---: | --- |
| ImmediateExit.zlib | 14,390 | `bafkreifvesw3t73hdm4tkrx4todjnmqi46qcujxhcv3bqa7okziqgqwb5m` |
| VendorVeto.zlib | 11,712 | `bafkreibn7xtbmjlxexa5pkdrv6l6z2kq5keihwa7yaom2g6num6k645zhu` |

## Reproduce from source

With the [full demo prerequisites](../../docs/ipfs.md#run-the-whole-exchange-locally), run `./tools/examples ipfs --hours 48`. It rebuilds the Solidity runtimes and Lean proofs, deploys to Anvil, and uses three independent Kubo nodes. The wallet receives the property CID and deployed addresses and discovers the evidence over IPFS. It also checks a contract with a 48-hour delay and another contract with no proof.
