# Does this Lean Account still match my initial setup?

A wallet restores Alice's signing key and discovers an address. This rule asks whether the address has the expected proxy code and the stored configuration of a freshly initialized, single-signer ECDSA account.

```mermaid
flowchart LR
    F["UniversalAccountFactory"] -->|deploy| P["Account address · ERC-1967 proxy"]
    P -->|implementation slot| B["LeanAccount bootloader"]
    P -->|signer storage| S["Count, update nonce, verifier, key"]
    P -->|runtime and five words at one block| W["Wallet checks Lean proof"]
    E["Expected bootloader, verifier and signer"] --> W
```

**A match means the configuration agrees.** A wallet can use this to filter recovery candidates. The proxy points to code at another address. An address comparison alone cannot establish what that code allows.

## Reproduce locally

Use the [demo prerequisites](../../docs/ipfs.md#run-the-whole-exchange-locally), Git, Cast and Solidity 0.8.33. From the Ethotype checkout, prepare a trusted source tree once. The first Forge build can install the compiler.

```sh
upstream=$(mktemp -d)/lean-account
git clone https://github.com/kassandraoftroy/lean-account.git "$upstream"
git -C "$upstream" checkout --detach c7b41de06c2dd47e38de9a50174bd767f01b182c
git -C "$upstream" submodule update --init --depth 1 lib/openzeppelin-contracts lib/account-abstraction
(cd "$upstream" && forge build src/UniversalAccountFactory.sol src/verifiers/EcdsaVerifier.sol)
./tools/examples lean-account "$upstream"
```

The [test](../../tests/integration/lean_account.py) builds the upstream contracts offline, deploys to a temporary Anvil chain, and publishes the rule and one proof on private Kubo nodes. A fresh wallet discovers the proof over IPFS. It uses no native Frames instructions.

| Account at the observed block | Expected result |
| --- | --- |
| Factory predicts the address, no deployed code yet | UNKNOWN |
| Proxy deployed, signer list empty | FAIL |
| Proxy initialized with the expected signer | PASS |
| Wallet expects a different signer, verifier or bootloader | FAIL |
| Factory creates another account with the same first signer and an additional signer | FAIL |

FAIL means the initial single-signer rule is false. A legitimate rotation or hybrid configuration can also fail this rule.

## What the wallet supplies

```sh
ethotype check "$property" "$account" \
  --input bootloader="$expected_implementation" \
  --input verifier="$expected_ecdsa_verifier" \
  --input signer="$restored_signer_address"
```

The wallet starts with its reviewed property CID and independent expectations for this chain. The demo derives the bootloader address from the factory's first CREATE, checks the factory getter, deploys the verifier itself and uses a public test signer. In a wallet, source these expectations from the chosen deployment configuration and the recovered credential. Reading them back from the candidate would make the comparison circular.

The [rule](LeanAccount.lean) pins the exact 141-byte OpenZeppelin proxy runtime, including compiler metadata. Its [input declarations](ethotype.toml) select five storage words at the **account address**. The [developer proof](Proof.lean) covers all possible values.

| Word | Expected value |
| --- | --- |
| [ERC-1967 implementation slot](https://eips.ethereum.org/EIPS/eip-1967#implementation-address) | Expected bootloader address |
| [Signer array length](https://github.com/kassandraoftroy/lean-account/blob/c7b41de06c2dd47e38de9a50174bd767f01b182c/src/interfaces/IPortableAccountCore.sol#L6-L24) at `SIGNER_STORAGE` | 1 |
| Next word | Update nonce 0 |
| First element at `keccak256(abi.encode(SIGNER_STORAGE))` | Expected verifier address |
| Following word | [Short Solidity bytes](https://docs.soliditylang.org/en/latest/internals/layout_in_storage.html#bytes-and-string) containing the 20-byte signer address and length marker 40 |

## How the default hybrid setup would fit

The [upstream default](https://github.com/kassandraoftroy/lean-account/blob/c7b41de06c2dd47e38de9a50174bd767f01b182c/README.md) pairs ECDSA with a 40-byte leanSPHINCS key. This demo deliberately selects a simpler supported configuration. Its eight inputs fill the current limit.

A wallet could require two rules in one pinned catalog at the same address and block. For a fixed ECDSA-first ordering, the first rule would check the proxy, bootloader, update nonce, **count of two** and first signer. The second would compare the second verifier and the long key's length word and two data words with the wallet's expectations. Both would need to pass. That design fits the existing limits and still needs its own proofs and tests. The one-signer rule here would correctly reject the pair.

## Where the next proof belongs

Before deployment, check the [factory](https://github.com/kassandraoftroy/lean-account/blob/c7b41de06c2dd47e38de9a50174bd767f01b182c/src/UniversalAccountFactory.sol) and derive the CREATE2 address from the ordered initial signers, deployment nonce and exact proxy init code. A prediction alone cannot guarantee successful initialization. The factory even supports creation and migration in one transaction.

After deployment, the wallet needs to follow the proxy to the **current** implementation and bind that code and its dependencies to the same block as the proxy storage. The next behavior proof should cover when the [bootloader](https://github.com/kassandraoftroy/lean-account/blob/c7b41de06c2dd47e38de9a50174bd767f01b182c/src/LeanAccount.sol) may [change signers or migrate](https://github.com/kassandraoftroy/lean-account/blob/c7b41de06c2dd47e38de9a50174bd767f01b182c/src/LeanAccountBase.sol). A migrated account needs evidence for the successor. This example relies on a trusted RPC and makes no claim about exclusive control, factory provenance or the ability to execute transactions.

Proxy runtime from [OpenZeppelin Contracts](https://github.com/OpenZeppelin/openzeppelin-contracts/tree/fcbae5394ae8ad52d8e580a3477db99814b9d565), under the [MIT license](LICENSE-OpenZeppelin).

## What to reuse in a wallet

The property root is 99 bytes, the predicate is 2,096 bytes and the compressed proof is 3,387 bytes. Different users of this exact proxy runtime can share all three. No public key from a particular account is embedded in the rule.

A timing experiment on one development host with other tests running gave the following results. These timings exclude RPC and IPFS.

| Experiment | Observation |
| --- | --- |
| Start the current portable verifier from scratch, compile the local modules, check one proof and evaluate one input tuple | 15.7–17.3 seconds across two runs, about 1.8 GiB peak RSS |
| Start with precompiled local model and predicate modules | 4.5–6.1 seconds across two runs |
| Keep the kernel environment after checking the proof and run only the input-dependent check 1,000 times | 0.63 seconds total, 500 matches and 500 mismatches |

The last two rows used temporary instrumentation. The last row varied the stored key and expected address, rebuilding and kernel-checking the equality for every result. The shipped CLI starts fresh each time.

A companion app could keep a verified evaluator in memory for the exact property CID, runtime digest, proof CID and installed verifier version. Each check would collect fresh observations and evaluate them. A cached PASS would be unsafe after a signer rotation. Following implementation and verifier pointers would also require checking the code at those addresses at the same block.
