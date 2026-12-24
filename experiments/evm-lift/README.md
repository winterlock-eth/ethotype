# Can I withdraw from an address that has no code yet?

For this [Ethereum account](../../examples/recovery/account.py), a wallet can check a conditional withdrawal guarantee before deployment. One [Lean certificate](Certificate.lean) covers the exact 20-byte factory, a 173-byte constructor with two arbitrary address operands, and the 117-byte single-signer runtime.

## Run it

From a Linux checkout with [the program built](../../README.md#work-on-ethotype), Python 3.11+, Git, uv, Elan and Foundry’s Anvil, run

```sh
./tools/examples lifecycle --out lifecycle-checked
```

The first run downloads and builds [pinned Lean dependencies](dependencies.py) in `~/.cache/ethotype-evm`. Allow several GB of disk space and time for Lean compilation. Later runs reuse this build. Ethotype reads via [HTTPS gateways](../../docs/ipfs.md#reading-through-https) by default. Set `IPFS_PATH` to read via Kubo. If IPFS cannot reach a provider, run `./tools/examples lifecycle --build` to produce the evidence locally.

The command fetches four IPFS blocks, rechecks the proof and runs [the wallet test](wallet_test.py) on a disposable Prague chain. Expect `PASS` for the single-signer account before and after deployment and `UNKNOWN` for both 124-byte variants. The test prefunds the predicted address, deploys the account and pays the full balance to a fresh recipient. Omit `--out` for a disposable run.

```mermaid
flowchart TD
  A[Recovered signer and proposed CREATE2 address] --> B[Authenticate the factory and unused target at one state root]
  B --> C[Rebuild init code and recompute the address]
  C --> D[Check runtime hash and primary signer]
  D --> E[CREATE2 installs the predicted code and slots]
  E --> F[Prefunded balance survives]
  F --> G[Signed withdrawal pays a fresh recipient]
```

| Wallet question | What Lean proves |
| --- | --- |
| [What gets deployed?](Properties/Deployment.lean) | The factory returns the predicted address. The constructor installs the exact runtime, writes both signer words, leaves the payment nonce at zero and preserves any prefunding. |
| [Who can authorize a payment?](Properties/Authorization.lean) | Every successful nonempty call recovers the signer in slot 0 for that exact payment. Slot 1 grants no additional spending authority here. |
| [Can the signer withdraw?](FirstPayment.lean) | If the installed code and storage carry over to the first payment, a qualifying signed transfer succeeds. The recipient gains exactly the signed amount. |

## What the wallet does

A wallet build verifies the [combined rule](Properties/Deployment.lean) and proof once. At recovery time the [wallet](../../examples/recovery/wallet.py) authenticates evidence against a trusted state root. Before deployment it checks factory code and nonce, target availability, the full constructor and the address derived from the factory, salt and init code. After deployment it reads the runtime and slot 0 from authenticated state.

The 312-byte prepared file binds the rule, proof and runtime hash. Once the evidence matches, the wallet runs two comparisons.

```text
wallet signer ≠ 0  AND  storage[0] = wallet signer
```

Before deployment, the constructor's primary address supplies the predicted slot 0. [Lean checks the instruction layout](Proofs/Deployment/InitImage.lean) for every pair of 20-byte operands. [The constructor proof](Proofs/Deployment/Install.lean) covers both writes, the runtime copy and code deposit. [The factory proof](Proofs/Deployment/FactoryRun.lean) follows the calldata copy, CREATE2 and return value for every salt.

The factory frame needs at least **110,000 gas at PC 0**, an empty stack and memory, no pending error, permission to write, depth for creation and room to increment the factory nonce. The distinct target needs nonce zero and empty code. The wallet also checks empty storage and ordinary addresses. A caller must supply the exact factory calldata and refresh the evidence if state changes. A successful outer receipt alone can hide a zero return on a collision.

The EVM proofs start at frame entry. The wallet still trusts its header source, trie verifier, byte decoding and transaction construction. Inclusion, finality and any intervening changes are separate from the proof.

## What counts as a withdrawal?

[Ready](Properties/Withdrawal.lean) requires a positive amount within the account balance, a distinct code-free recipient outside the precompiles, room to credit the amount and increment the nonce without overflow, and 160 bytes of calldata whose signature recovers the nonzero owner. The signed message covers `0x1900`, account address, chain ID, nonce in slot 2, the entire recipient word and amount.

The account enters with clean execution state, empty stack and memory, permission to write, depth for a child call, and **at least 75,000 gas at PC 0** with gas fitting a word. This is a sufficient allowance for the account frame. Transaction and wrapper overhead are separate. The model covers Prague, Osaka, BPO1 and BPO2 and requires direct precompile dispatch at address 1.

[The proof](Proofs/Withdrawal/Liveness.lean) constructs an execution from PC 0 and proves that every execution has that same successful result. It follows the [actual calldata and hash](Proofs/Withdrawal/Input.lean), [precompile](Proofs/Withdrawal/Recover.lean), [signer and nonce guards](Proofs/Withdrawal/Guard.lean) and [value call](Proofs/Withdrawal/Send.lean). The final world state is the result of writing the next nonce, debiting the sender and crediting the recipient. The amount may be the entire balance.

The conservative gas bounds leave at least 40,688 gas at the value call. The proof allows for a cold, previously unused recipient.

| Stage | Maximum gas charged before the value call |
| --- | ---: |
| Dispatch, first nonce read and request assembly | 2,295 |
| Precompile and return flag | 5,619 |
| Signer checks and owner read | 2,146 |
| Nonce read, increment, storage write and overflow check | 24,231 |
| Call setup | 21 |
| **Total** | **34,312** |

The [authorization rule](Properties/Authorization.lean) also covers calls to contracts, which can run arbitrary code. It establishes the nonce at handoff. Empty calldata preserves the incoming world state. The [withdrawal guarantee](Proofs/Withdrawal/Liveness.lean) assumes a valid signature and a recipient without code.

## Verify once, evaluate offline

The [wallet policy](policy.py) independently pins the lifecycle property. The [example proof CID](check.py) locates evidence on IPFS. A valid proof for a weaker rule cannot substitute for the selected property, even if its wallet program is identical.

```sh
# Use this only if it matches the prepared CID printed by your own replay.
pin=bafkreibligbt5xzhncgkmfffynhhbkzsg7xyclgf5kv2fhvpgxx3d5rdyu
ethotype evaluate lifecycle-checked/prepared.json lifecycle-checked/runtime.hex \
  --expect "$pin" --input storage:0=7 --input wallet:signer=7
```

These synthetic inputs give `PASS`. Changing the signer to 8 gives `FAIL`. Substituting different runtime bytes gives `UNKNOWN`. Evidence authentication happens before this offline evaluation.

```sh
# Replay from just property.expr and proof.zlib with the installed model.
./tools/examples lifecycle --replay lifecycle-checked

# Rebuild from source and run the same checks without retrieving a proof.
./tools/examples lifecycle --build --out lifecycle-build
```

The producer [exports Lean terms](Verifier/Pack.lean) over the [model](Model.lean). The [verifier](Verifier/Replay.lean) checks the combined rule, the proof against the local runtime and the equality of the reconstructed guard to the proved evaluator. The kernel also rejects a control that omits the nonzero check. The [first-payment theorem](FirstPayment.lean) is a corollary checked during the source build.

| IPFS block | Contents |
| --- | --- |
| `property.cbor` | 99-byte root linking the model manifest and predicate |
| `model.json` | Winterlock source revision and hashes of the model imports, toolchain and Lake lockfile |
| `property.expr` | 10,564 bytes of Lean terms with ordered input names |
| `proof.zlib` | 446,915 bytes of compressed certificate and evaluator |

| Published identifier | CID |
| --- | --- |
| Property | `bafyreift4fcqmmqzqse44ajfz3c7tzvxnnysfure6c3bjbyzmhnpnigzpm` |
| Proof | `bafkreidsex5kzvosulnyd37dhj7ecaz523dtc34sgr5tb6fx2h3hik55se` |

Only `--build --publish` pins these four blocks on the configured Kubo node. It leaves the prepared file, test credentials and chain data local. The verifier uses the local model and never executes source supplied through IPFS.

This experiment uses Lean 4.35.0 with Blanc and Jaune. Standard Ethotype preparation uses Lean 4.36.0. Both share the [term and guard codec](../../lean/PccCodec.lean) and [offline evaluator](../../src/predicate.rs). The EVM proof budget is 512 KiB compressed and 1.5 MiB expanded, with at most 114,688 rows. Run `python3 experiments/evm-lift/test_exchange.py` for the policy and transfer tests.
