# Which account belongs on the restore screen?

A directory returns three addresses for the signer you recovered from a test mnemonic. Your signature works on all three. **Can another signer authorize an ETH transfer alone?**

From the repository root, after [installing Ethotype](../../docs/install.md), install [Kubo](https://docs.ipfs.tech/install/command-line/), [Anvil](https://getfoundry.sh/) and [uv](https://docs.astral.sh/uv/). Run

```sh
./tools/examples recovery
```

The [runner](../../tests/integration/recovery_flow.py) starts two isolated IPFS nodes and a local Anvil chain. It creates its own test keys and uses local test ETH. It takes several minutes to build, publish and prepare the proofs. Each run produces fresh addresses and state roots.

| Candidate | Runtime | Slot 1 | Before CREATE2 | After deployment | Second signature alone works |
| --- | --- | --- | --- | --- | --- |
| `single` | 117 bytes | Empty | PASS | PASS | No |
| `empty-second` | 124 bytes | Empty | PASS | PASS | No |
| `shared` | Same 124 bytes | Another signer | FAIL | FAIL | Yes |

The last two accounts use **the same bytecode and the same proof**. The second signer in storage changes the answer. FAIL means the recovered signer lacks exclusive authority. A shared account can be fine for a user who expects one.

## What the wallet checks

```mermaid
flowchart TD
    R["Wallet chooses a state root"] --> A["Before deployment<br/>Factory code + unused address"]
    R --> B["After deployment<br/>Account code + slot proofs"]
    I["Salt and exact constructor"] --> A
    A -->|Reconstruct| S["Runtime and two signer slots"]
    B -->|Authenticate| S
    S --> V["Offline predicate evaluator"]
    W["Wallet's rule CID and recovered signer"] --> V
    P["Property and proof from IPFS"] --> L["Lean checks once at build time"]
    L -->|Prepared file and trusted CID| V
    V --> D["PASS · FAIL · UNKNOWN"]
```

**Before deployment** the [wallet](wallet.py) authenticates the factory code and checks the target is absent or only prefunded. It recomputes the [CREATE2 address](https://eips.ethereum.org/EIPS/eip-1014) from factory, salt and exact creation code. One supported constructor writes both signer slots and returns the embedded runtime. The prediction is conditional on successful deployment through this path.

**After deployment** the [state verifier](state.py) checks [account and storage proofs](https://eips.ethereum.org/EIPS/eip-1186) under one wallet-supplied state root. It matches the runtime to the authenticated code hash and verifies slots 0 and 1, including absence for a zero slot. A code hash mismatch, missing evidence or a proof for another runtime gives UNKNOWN.

## What the account developer proves once

The [Lean property](SoleSigner.lean) requires a nonzero expected signer in slot 0. For every possible signature recovery result, the payment guard must admit it exactly when it equals that signer. The [single](Single.lean) and [shared](Shared.lean) certificates prove equivalent tests over the two slots and the wallet's signer. The second test also requires slot 1 to be empty or equal to the expected signer.

The developer publishes both proofs **before the mnemonic exists**. The reader discovers them by rule CID and runtime through IPFS. The property uses a 99-byte root and a 2,926-byte predicate with the shared model. The two compressed proofs weigh 2,559 and 3,922 bytes. The wallet build uses `ethotype prepare` to produce two pinned files of 324 and 332 bytes. The exercise shuts down IPFS before recovery. The wallet then checks fresh observations with `ethotype evaluate`, in an environment without Lean, a home folder or other programs.

[Keep the files and run both verdicts yourself](../../docs/runtime.md) with `./tools/examples recovery --out wallet-build`.

The [account](account.py) accepts [EIP-191](https://eips.ethereum.org/EIPS/eip-191) signatures binding the account, chain, nonce, recipient and amount. A separate relayer submits payments. The exercise checks balances and nonces, including replay, changed payment fields and invalid signatures. It also checks that a mismatched constructor is rejected even at its correct CREATE2 address.

## Trust boundary

This is a local integration exercise. The directory is simulated and Anvil supplies the trusted headers. A wallet needs its own trusted, fresh chain view. Lean decodes the signer comparisons and matches the surrounding byte sequences. The interpretation of the fixed signature and payment blocks, factory and constructor still relies on review and execution tests. The wallet trusts the prepared file CID from its build and the small interpreter.

## Follow the single-signer account through the EVM

The [lifecycle experiment](../../experiments/evm-lift/) checks the 20-byte factory, both constructor writes, runtime installation, payment authorization and withdrawal in Lean. Run `./tools/examples lifecycle` to verify its published certificate. This stronger property covers the 117-byte runtime. The two 124-byte candidates give `UNKNOWN` under that property.
