# Which account should a wallet offer on restore?

Suppose a registry lists your phone and laptop keys for two accounts. Someone else could have registered your public keys on an account whose code also accepts an administrator acting alone. A wallet can check the payment rule before showing either candidate as a match.

The [wallet rule](RequireBoth.lean) asks whether `canWithdraw` returns **exactly** `phone && laptop` for every combination of three approval flags. An administrator can neither replace a missing approval nor veto a valid pair.

| [Compiled policy](../../tests/contracts/src/Policies.sol) | Wallet result | Evidence |
| --- | --- | --- |
| `PhoneFirst` | PASS | [Proof](PhoneFirst.lean) by checking all eight inputs |
| `Backdoor` | FAIL | [Refutation](Backdoor.lean) with phone false, laptop false, admin true |

For a separate rule covering a single recovered signer, [try the CREATE2 exercise](../recovery/). It reads authenticated storage and tests signed payments on a local chain.

## Check the runtime bytes

Run from the repository root. Ethotype retrieves the [published property and proofs](../../docs/ipfs.md) over HTTPS by default. The wallet needs the property CID and its own copy of the runtime bytes. The catalog of the publisher says where the proofs are, so read it once.

```sh
ethotype list winterlock.app
rule=bafyreid4tb5quskz6k42hsodn6loms2evh6zqxws3uwikwyo34dwthf42e
ethotype check "$rule" tests/contracts/runtime/PhoneFirst.hex
ethotype check "$rule" tests/contracts/runtime/Backdoor.hex
```

The second command should exit with status 1 for a verified refutation. Unavailable evidence yields UNKNOWN (2). The demonstration uses [local runtime fixtures](../../tests/contracts/runtime/). For a deployed policy, supply the address in place of `--runtime FILE`.

## Reproduce the property and evidence

Run from the repository root. Building and computing the CID work offline.

```sh
(cd examples/restore && ethotype build)
rule=$(cd examples/restore && ethotype id restore-both-keys)
echo "$rule"
```

Use a running Kubo node and share the [index name](../../docs/ipfs.md#proof-indexes) with readers via `ETHOTYPE_INDEXES`. These commands publish to the configured IPFS network.

```sh
# Wallet rule author
(cd examples/restore && ethotype publish property restore-both-keys)

# Developer proving the rule, or a reviewer refuting it
index=$(ethotype init --index)
echo "$index"
export ETHOTYPE_PUBLISH_INDEX="$index"
ethotype publish proof "$rule" tests/contracts/runtime/PhoneFirst.hex --lean examples/restore/PhoneFirst.lean
ethotype publish proof "$rule" tests/contracts/runtime/Backdoor.hex --lean examples/restore/Backdoor.lean
```

## What this establishes

The [model](RequireBoth.lean) checks every byte of the two supported Solidity layouts and follows their branches one basic block at a time. It covers zero-value calls with the canonical selector and three ABI Boolean words, ignoring gas. Any other layout gives `none`. We checked that this model agrees with the [instruction interpreter](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/demo/Demo.lean) on all eight inputs for each fixture.

The flags stand for independently authenticated approvals of the same payment. The examples are pure policy contracts. They do not authenticate signatures or move funds. A wallet would still need evidence that the account uses this policy for every withdrawal, that the two flags correspond to the recovered keys, and that other code cannot bypass it.
