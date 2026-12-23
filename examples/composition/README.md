# Can the wallet reuse an implementation proof across accounts?

Alice's proxy holds ETH. Its storage contains the owner's address in slot 0 and the address of the program to run in slot 1. The wallet wants to know whether the recorded owner is Alice and whether a call by anyone else can attempt to pay that caller.

Run from the [repository root](../../README.md) with the [local demo tools](../../docs/ipfs.md#run-the-whole-exchange-locally).

```sh
./tools/examples composition
```

The [test](../../tests/integration/composition_flow.py) creates five private IPFS nodes for the property author, proxy developer, implementation developer, composition author and wallet. It deploys and funds real EVM contracts on temporary Anvil. The wallet starts without any of the example files or proof CIDs.

## Three proofs, one wallet question

```mermaid
flowchart TD
    W["Wallet chooses OwnerOnly CID, account and expected owner"]
    W --> P["Read proxy runtime and slots 0 and 1 at block H"]
    P -->|slot 1| I["Read implementation runtime at H"]
    P --> R["Proxy proof · delegates through slot 1"]
    I --> G["Implementation proof · only the owner can receive a payment"]
    P --> L["Composition theorem for this proxy"]
    R --> K["Lean applies the theorem to both proofs"]
    G --> K
    L --> K
    K --> V["Evaluate with slot 0 and the expected owner"]
```

| Publisher | Claim | Evidence |
| --- | --- | --- |
| Proxy developer | [Delegates](Delegates.lean) identifies the slot loaded by the delegate call. | [Proxy.lean](Proxy.lean) |
| Implementation developer | [Guarded](Guarded.lean) describes the attempted payout for every owner, caller and balance. | [A.lean](A.lean) or [B.lean](B.lean) |
| Composition author | [OwnerOnly](OwnerOnly.lean) follows from those two claims and the wallet's owner comparison. | [Link.lean](Link.lean) |

The two implementations put the caller and the stored owner on the EVM stack in opposite orders. The same link theorem covers both. It quantifies over **any implementation runtime** for which the second claim holds.

The property CID fixes the mathematical question and [how to observe its inputs](ethotype.toml). The first source, `code:1`, tells the wallet to read the code at the address stored in the proxy's slot 1. The two numbers passed to Lean are the exact byte length and the big-endian byte string as a natural number. Keeping the length preserves leading zeroes. The owner value comes from the **proxy**, because a delegate call executes against the caller's storage.

## What happens when the code changes?

| Test | Result required |
| --- | --- |
| A is installed but its evidence is unavailable | UNKNOWN |
| 100 funded proxies point to A, with Alice recorded as owner | 100 PASS |
| Wallet supplies the wrong expected owner | FAIL |
| Two proxies share the code but have different owners | PASS and FAIL in one batch |
| Slot 1 changes to B and B has its own proof | PASS |
| One batch mixes A and B | UNKNOWN, check the two code pairs separately |
| Unrestricted payout code has no proof | UNKNOWN |
| A's proof is advertised for unrestricted payout code | UNKNOWN |
| Publisher also rewrites A's proof header to match the unrestricted code | UNKNOWN |

Anvil changes the implementation slot directly for the test. The tiny proxy has no upgrade function. The demo also sends transactions and compares balances after accounting for gas. An outsider can collect the balance through the unrestricted implementation. The verifier reports UNKNOWN because it has no checked refutation of the requested property.

## How to publish and check

The demo performs these operations on separate nodes. Each publisher sets `ETHOTYPE_PUBLISH_INDEX` to their [index name](../../docs/ipfs.md#proof-indexes). The wallet sets `ETHOTYPE_INDEXES` to the comma-separated list of those names. The shell variables below stand for the CIDs and runtimes from that run.

```sh
# Property author, from this example directory with ethotype on PATH
ethotype build
ethotype publish
ethotype list

# Independent developers
ethotype publish proof "$delegates" Proxy.hex --lean Proxy.lean
ethotype publish proof "$guarded" A.hex --lean A.lean
ethotype publish proof "$guarded" B.hex --lean B.lean

# Author of the composition theorem
ethotype publish proof "$owner_only" Proxy.hex --lean Link.lean --using "0:$delegates" "1:$guarded"

# Wallet
ethotype check "$owner_only" "$account" --input owner="$alice"
ethotype check "$owner_only" "$account" --also "$another" --input owner="$alice"
```

The [resolver](../../src/ethotype/resolver.py) discovers the link proof by the final property CID and proxy runtime digest. Here the link header assigns the delegates property to the proxy (index 0) and the guarded property to the first code input (index 1). For each, the wallet discovers evidence by the observed runtime's digest. Providers never choose an implementation address. The [kernel checker](../../src/ethotype/lean/Verify.lean) validates both premises independently, then checks the result of applying the link theorem to the observed implementation and both proof terms. The final goal comes from the wallet's original property.

A batch uses one block hash, one pair of exact runtimes and one set of wallet expectations. Each proxy supplies its own observed inputs. A later check takes a fresh snapshot.

## Measured sizes

The three property expressions and their DAG roots add 5,146 bytes beyond the shared Bytecode model. The proxy certificate is 477 bytes compressed, the link theorem 2,447 bytes, and the implementation certificates 1,440 bytes for A and 1,223 bytes for B. Verifying A therefore uses 4,364 bytes of proof data.

In one private run the wallet had already fetched the properties, proxy proof and link theorem when it checked for the missing implementation proof. After A was published, all 100 proxies passed in a single batch with 1,652 additional Bitswap bytes. That measurement excludes the earlier downloads, chain reads, protocol overhead and the local installation.

## Scope of the experiment

This is a small, explicit model of one delegate call and the exact payment instruction sequences shown in the rules. An unsupported instruction sequence has no modeled outcome. The claim covers attempted value paid to the immediate caller. It excludes gas, successful delivery, recipient execution, reentrancy, future changes to storage and other bytecode patterns. The opcode interpretation and the trusted RPC are assumptions. A production wallet would need stronger EVM semantics and authenticated state.
