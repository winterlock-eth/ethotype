# Check a deployed contract from a property CID and an address

[More examples](examples.md) · [Author a property](authoring.md) · [DNS and ENS catalogs](catalogs.md) · [The exit rule](https://github.com/johba37/proof-carrying-contracts/blob/main/docs/exit.md)

**Can I switch implementations within 48 hours if the vendor disappears?**

The wallet chooses the rule, reads the deployed runtime from its Ethereum node and checks a proof it discovers over IPFS. It finds the proof index of a publisher in their [catalog](catalogs.md#describe-the-rules-and-point-to-the-proofs).

```sh
property=bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4
ethotype check "$property" "$address"
```

This assumes an address with published evidence and trusts the [Ethereum service](install.md#online-checks) that supplies its code. An own endpoint in `ETH_RPC_URL` must support canonical block-hash reads. To try it from scratch, run the private test below.

```mermaid
flowchart LR
    C["Community"] -->|Rule and model| I["IPFS"]
    D["Developer"] -->|Proof and index| I
    I -->|Candidate evidence| W["Wallet checks with Lean"]
    E["Ethereum RPC"] -->|Deployed bytes| W
```

## Reading through HTTPS

Ethotype requests [raw IPFS blocks](https://docs.ipfs.tech/reference/http/gateway/) from `https://ipfs.winterlock.app`, which holds the Winterlock rules and proofs. The public gateways `https://ipfs.filebase.io`, `https://gateway.pinata.cloud` and `https://trustless-gateway.link` follow in that order. Every block must match its CID and size limit. Ethotype asks the next gateway after a redirect, HTTP error, oversized response or CID mismatch, or if there is no answer within a second. The first verified answer wins. Lean checks the certificate locally. If Ethotype cannot establish a verdict, `check` returns UNKNOWN.

Gateway operators can see your IP address and requested identifiers. Configure up to four comma-separated HTTPS origins with `ETHOTYPE_GATEWAYS` to replace the defaults. Each origin must serve `/ipfs/<cid>?format=raw` directly. Ethotype keeps up to 64 MiB of downloaded blocks in `$XDG_CACHE_HOME/ethotype/blocks`, normally `~/.cache/ethotype/blocks`, and checks each one against its CID again before use. IPNS lookups are never stored. The folder shows which rules and proofs you looked at. You can delete it at any time, or set `ETHOTYPE_NO_CACHE=1` to disable reuse.

For local or private data, set `IPFS_PATH` to the Kubo repository before running Ethotype. This setting and `LIBP2P_FORCE_PNET=1` disable all gateway requests, including fallback on a miss, and leave the block folder unused. Publishing always uses the node you configure this way.

## Check values that can change

A property can name storage slots, the deployed address, the chain ID and values supplied by the wallet. These sources belong to the property CID. Their current values stay out of IPFS. One developer proof can therefore cover different owners of the same runtime. Try the [live input demo](../examples/owner-check/).

```sh
./tools/examples inputs
```

The wallet asks its trusted RPC for the latest block hash and uses that hash with `requireCanonical` when reading code and storage. An unsupported RPC or missing input yields UNKNOWN. Each verified address result includes the block number and hash. Rules in one catalog check share that block and reuse repeated reads of the same slot. A new check starts with a fresh snapshot. The same proof can give a different verdict at a later block.

## Discover a proof graph

Run [the proxy example](../examples/composition/) with `./tools/examples composition` or [the shared proof example](../examples/graph/) with `./tools/examples graph`. The wallet starts with the property CID, target address and any named inputs. It reads all code paths declared by that property at one block hash.

A link proof names the property and code positions for each premise. Position 0 is the target of that proof. Further positions follow its declared code inputs. The wallet resolves each premise by property CID and observed runtime digest, repeating until it reaches ordinary positive proofs. It checks each distinct claim once per graph, even when two branches need it. Supplying `--proof` chooses the final proof only.

Each compressed proof is an independent raw IPFS block. Link headers contain text references. Pin the properties and their evidence separately. A developer can publish a replacement implementation proof without republishing the composition theorem. Link proofs from the earlier fixed-pair experiment need to be rebuilt with [indexed references](authoring.md#compose-proofs). Existing property CIDs and ordinary proofs are unchanged.

## Verify offline

```mermaid
flowchart LR
    W["Wallet chooses property CID"] --> R["Resolver"]
    W --> V["Offline verifier"]
    E["Ethereum RPC + wallet values"] --> R
    I["IPFS properties + proofs"] --> R
    R -->|Code bytes, values, claims| V
    V --> D["PASS / FAIL / UNKNOWN"]
```

A wallet can call the [verifier](../src/ethotype/verifier.py) directly. Here is the internal Python interface for a property with a wallet input named `owner`. The wallet chooses `prop`, `address` and an integer `owner`.

```python
from ethotype import ethereum, inputs, property_dag, resolver, verifier

# Online
rule = property_dag.fetch(prop)
snapshot = ethereum.subject(address)
codes, addresses, rows = resolver.observe([snapshot], inputs.names(rule), {"owner": owner})
candidates = resolver.resolve(prop, rule, codes)
claims = next(candidates, ())

# Offline, with the pinned Lean toolchain and reviewed local model
statuses = verifier.verify(prop, codes, rows, claims)
```

`codes` starts with the target runtime, followed by the declared code inputs. Each row holds one account's scalar observations. Each claim contains code positions, a predicate table and its compressed proof. The verifier recomputes the property CIDs, reconstructs the graph and runs Lean. A status of 0 means PASS, 1 means FAIL and 2 means UNKNOWN. The CLI tries further candidates when a check returns UNKNOWN.

A replay answers the question for the supplied bytes and values. The wallet remains responsible for authenticating them and deciding whether its snapshot is fresh enough. Keep the block hash and addresses with the wallet's record of the check. A new block may change the result.

Run `./tools/examples graph` to see the same six claims checked in a [separate installation](../tests/integration/install_wallet.py) with only the verifier and its dependencies. The [test](../tests/integration/offline.py) uses a private network namespace when available on Linux. The interface stays internal. There is no new file format or publication step.

## Check bytes from another source

A companion app can obtain the runtime independently and supply a hex file, optionally prefixed with `0x`. The portable verifier accepts 1–24,576 bytes and preserves leading zeroes.

```sh
ethotype check "$property" --runtime runtime.hex
ethotype check "$property" --runtime runtime.hex --proof "$proof_cid"
```

With a property CID these checks need only IPFS and the installed verifier. A result marked `source=runtime` applies to the supplied bytes. The caller must establish which contract or deployment those bytes belong to. A rule using the exit interpreter still assumes its EVM semantics.

## Proof indexes

A catalog tells you which question to ask. A proof index tells you where to look for an answer. One index can cover many properties and contracts. Anyone can run one. The verifier checks each answer against the selected property and actual bytes.

```mermaid
flowchart LR
    A["Property CID + runtime digest"] --> K["Lookup key"]
    N["Optional publisher IPNS name"] --> I["Index snapshot CID"]
    K --> I
    I --> P["Proof CID"]
    P --> V["Local Lean verifier"]
```

**Share one proof.** Run `ethotype publish proof "$property" runtime.hex --lean Proof.lean` with `IPFS_PATH` set to any running Kubo node. The proof CID goes to stdout. Pass it to `ethotype check` with `--proof CID` to skip the top-level lookup. By default Ethotype also pins a one-entry index and prints its snapshot CID on stderr. No signing key is needed.

**Publish a collection.** Create a secondary [IPNS name](https://docs.ipfs.tech/concepts/ipns/) once. Keep the printed name for future updates and share it with readers. The Kubo node holds the signing key. Keep that key on a node you control if you need exclusive control of updates.

```sh
# Publisher, once
index=$(ethotype init --index)
echo "$index"

# Publisher, for each release
export ETHOTYPE_PUBLISH_INDEX="$index"
ethotype publish proof "$property" runtime.hex --lean Proof.lean

# Reader, using the public name or a fixed snapshot CID
export ETHOTYPE_INDEXES="$index"
ethotype check "$property" --runtime runtime.hex
```

Better, name the index in your [catalog](catalogs.md#describe-the-rules-and-point-to-the-proofs). Whoever checks a rule through the catalog then needs no setting. Ethotype searches the indexes in `ETHOTYPE_INDEXES` first, up to 32 sources separated by commas, then those of the catalog in use. Without the setting it also searches the [Winterlock snapshot](#mirror-the-winterlock-examples) and the indexes of every catalog it has read. This includes the indexes for any premises of a linked proof. Pinning a proof alone does not advertise it to all readers. A check with no verified answer returns UNKNOWN.

HTTPS readers resolve links locally in verified Ethotype snapshots and flat UnixFS proof directories. For an IPNS name, the gateway must return the raw index at `/ipns/<name>?format=raw` with its CID in `X-Ipfs-Roots`. Ethotype checks the block against that CID and treats the name resolution as an untrusted hint. Use a fixed snapshot for a specific release or Kubo for signed IPNS resolution and sharded directories.

**Mirror a release.** Run `ipfs pin add "$snapshot"` on any node with the index snapshot CID from stderr. This retains the proofs through IPLD links. Pin the property roots separately. A fixed snapshot survives a publisher going offline as long as a mirror serves it. Following future updates requires the publisher to maintain the IPNS record.

### Mirror the Winterlock examples

These are the existing public catalog, three property graphs and five-proof directory. Run from the repository root with the intended mirror's Kubo configuration.

```sh
catalog=bafkreifpo3nhnatix5tr2fu377wr3qdxdg7hx7xvtjnevkisxb6vo5nodu
index=bafybeifo44wje3g36midckboudqoqcqr344pfo7xgxolvollwty7fwhukq
ipfs pin add "$catalog" "$index"
ethotype list "$catalog" | while read -r label property; do
    ipfs pin add "$property"
done

# Separate lifecycle property and evidence
ipfs pin add bafyreift4fcqmmqzqse44ajfz3c7tzvxnnysfure6c3bjbyzmhnpnigzpm
ipfs pin add bafkreidsex5kzvosulnyd37dhj7ecaz523dtc34sgr5tb6fx2h3hik55se
```

### Index format

The lookup key is the raw CIDv1 of `b"pcc\0"` followed by the ASCII property CID and the 32-byte SHA-256 digest of the runtime. An index is a DAG-CBOR map with `format` set to `pcc-index-v1` and up to 8,192 lookup keys pointing directly to raw proof CIDs. For a lookup the reader resolves `/ipfs/<snapshot>/<key>`. This path also works with a UnixFS directory like the Winterlock snapshot.

Each update pins a new snapshot, replacing the mapping for that claim while preserving other entries. Prior snapshots remain pinned. Use one writer per name. Concurrent CLI processes sharing the same user state directory serialize updates. Ethotype only updates secondary keys it created, leaving the node's default IPNS name and mutable filesystem alone. Multiple publishers can share one Kubo daemon. Access to the daemon is privileged.

## Retrieve the mathematical definitions

Reproduce the example CID offline from the [wallet rules](../examples/wallet-rules/). Then retrieve the published blocks to inspect what that CID commits to.

```sh
(cd examples/wallet-rules && ethotype build)
property=$(cd examples/wallet-rules && ethotype id right-to-exit)
ethotype show "$property"
ethotype fetch --predicate "$property" > rule.expr
ethotype fetch --definitions "$property" > model.ndjson
ethotype fetch --raw "$property" > property.cbor
```

Each property links a Lean expression and one [model](../src/ethotype/models.py), the definitions that the expression uses. A wallet downloads a model that it doesn't have. For the exit example the model is [ExitModel](../src/ethotype/lean/ExitModel.lean). The 48-hour deadline lives in [the expression](../examples/wallet-rules/RightToExit.lean). `show` renders it in Lean. `fetch --definitions` checks all five blocks and emits the shared export of 694 declarations (1,298,108 bytes).

```mermaid
flowchart TD
    A["Right to exit · 99 B"] --> P["Predicate · 194 B"]
    B["No outsider writes · 99 B"] --> Q["Predicate · 300 B"]
    A --> C["Definitions · 122 B"]
    B --> C
    C --> D["Model · 188,641 B"]
    C --> E["Exit rules · 6,576 B"]
```

The root and definitions index use DAG-CBOR. Each predicate is a raw expression table. The two compressed definition blocks are zlib streams. The entire right-to-exit graph occupies 195,632 bytes. Adding the second property costs 399 bytes. Pin each root recursively to retain all its dependencies.

A rule like `code.size < 512` uses the smaller Bytecode model. Its graph consists of a 99-byte root, a 180-byte predicate, a 76-byte index and one 54,761-byte compressed block. That totals 55,116 bytes. Other bytecode rules reuse the index and model. The two environments have separate exports, so a catalog using both pins both sets of blocks.

[Rebuild and check the exported definitions](../tools/exit-model/README.md) with the pinned QED reader. QED checks the reconstructed declaration hashes and axiom sets at build time. The CID identifies an exact encoding, so changing serialization or compression can change it. Wallets compare the property to the reviewed model locally and can check a runtime without downloading the exported definitions, Rust or QED.

The compact `proof-v2` format requires rebuilding and reannouncing earlier proofs. This proof format change preserves property CIDs. The two rules in [wallet-rules](../examples/wallet-rules/) keep their existing CIDs. Bytecode-only predicates previously linked to ExitModel now have new CIDs. Rebuild and republish those properties, proof announcements and affected catalogs. Review the new CIDs before updating wallet pins.

## Run the whole exchange locally

Use a reviewed checkout on Linux with Python 3.11+, Lean 4.36.0, Kubo (`ipfs`) and Foundry (`forge` and `anvil`). Run `(cd tests/contracts && forge build)` once to cache Solidity 0.8.33 for offline compilation. Tested with Kubo 0.43.1 and Foundry 1.9.0.

The test starts a fresh Anvil chain and three temporary Kubo nodes with separate identities, homes and blockstores. They connect only over loopback with a fresh private swarm key. No public bootstrap peers or existing IPFS repositories are used.

```sh
./tools/examples ipfs
./tools/examples ipfs --hours 0
```

| Deployed contract | 48 hours | 0 hours | 48-hour proof bytes, raw → compressed |
| --- | --- | --- | ---: |
| ImmediateExit | PASS | PASS | 39,450 → 14,390 |
| DelayedExit | PASS | FAIL | 90,602 → 32,313 |
| VendorVeto | FAIL | FAIL | 30,986 → 11,712 |
| Simple, an unrelated contract | UNKNOWN | UNKNOWN | — |

These measurements exclude discovery and network overhead. In the 48-hour run the developer fetched 293 bytes for the property. The fresh wallet received 59,370 bytes over Bitswap for all four checks.

The test also checks that ImmediateExit returns UNKNOWN before publication. It prints addresses, runtime hashes and Bitswap payload sizes, then removes the temporary chain and nodes.

To inspect the wallet separately, install it from a trusted copy of the same revision **before** starting the publishers. The [installer](../tests/integration/install_wallet.py) copies the checker, model and tooling without producer proofs, contract fixtures or compiled modules.

```sh
wallet=$(mktemp -d)/wallet
python3 tests/integration/install_wallet.py "$wallet"
./tools/examples ipfs --wallet-dir "$wallet"
```

## Add a new implementation

```sh
./tools/examples external
```

[StrictExit](../examples/strict-exit/) accepts only a packed 20-byte replacement address. The same wallet checks the deployed controller before and after the developer publishes a proof. Its result changes from `UNKNOWN` to `PASS` without installing any new code.

The developer uses the following command on a running Kubo node with the published property CID and compiled runtime. The [example proof](../examples/strict-exit/Proof.lean) imports the generated target and proves `Target.property Target.runtime`.

```sh
ethotype publish proof "$property" runtime.hex --lean Proof.lean
```

Pass only trusted local source to `--lean`. The developer compiles it locally. The wallet checks proof data against the model that the rule pins without loading the developer's source.

## What each participant does

The [private harness](../tests/integration/local.py) starts ordinary Kubo nodes. It shares the public index names before any proof exists. Each participant uses its own blockstore.

1. The community runs `ethotype build` and `ethotype publish --expect "$reviewed"` in its project. A catalog lists the property CIDs.
2. The developer runs `ethotype publish proof "$property" runtime.hex --lean Proof.lean` with `ETHOTYPE_PUBLISH_INDEX` set. The new snapshot links the lookup key to the proof CID.
3. The wallet selects the property, reads the deployed runtime, searches its configured indexes and verifies the returned evidence locally.

## What the result means

**PASS (0)** proves the selected property in its model. **FAIL (1)** proves its negation. **UNKNOWN (2)** means the check could not establish either result. Missing, invalid or unavailable evidence must never count as approval.

The wallet trusts its installed Lean toolchain, [proof checker](../src/ethotype/lean/Verify.lean), the rule with its model and the Ethereum RPC endpoint. The checker requires an exact match to the expected property encoding and checks the installed toolchain file and model sources against recorded hashes. The kernel checks the proof against the exact statement the wallet builds from the runtime and policy. No downloaded Lean source runs. Providers can withhold evidence or delay discovery. A block number alone does not establish finality or authenticate chain data.

The [right-to-exit example](https://github.com/johba37/proof-carrying-contracts/blob/main/docs/exit.md#what-counts-as-a-switch-in-this-demo) checks the ability to change a pointer, assumes the user can act as owner, and does not establish how a real wallet routes calls through that pointer.
