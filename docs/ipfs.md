# Check a deployed contract from a property CID and an address

[More examples](examples.md) · [Author a property](authoring.md) · [DNS and ENS catalogs](catalogs.md) · [The exit rule](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md)

**Can I switch implementations within 48 hours if the vendor disappears?**

The wallet chooses the rule, reads the deployed runtime from its Ethereum node and checks a proof it discovers over IPFS. It finds the proof index of a publisher in their [catalog](catalogs.md#describe-the-rules-and-point-to-the-proofs). A property CID alone names no catalog, and none comes with Ethotype. So read the publisher's catalog once, or name the index in [`ETHOTYPE_INDEXES`](#proof-indexes).

```sh
ethotype list winterlock.app    # once, to learn where its proofs are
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

The program keeps the two halves apart. The [resolver](../src/resolver.rs) reads the code and the declared values at one block and collects claims from the network. The [verifier](../src/verifier.rs) works offline. It gets only the property CID that the wallet chose, the code, the values and the claims.

The code starts with the target runtime, followed by the declared code inputs. Each row of values holds one account's scalar observations. Each claim contains code positions, a predicate table and its compressed proof. The verifier recomputes the property CIDs, reconstructs the graph and runs Lean. If a check gives UNKNOWN, `ethotype check` tries further candidates.

A replay answers the question for the supplied bytes and values. The wallet remains responsible for authenticating them and deciding whether its snapshot is fresh enough. Keep the block hash and addresses with the wallet's record of the check. A new block may change the result.

Run `./tools/examples graph` to see the same six claims checked again without IPFS or Ethereum. The [test](../tests/integration/offline.py) uses a private network namespace when available on Linux. The interface stays internal. There is no new file format or publication step.

## Check bytes from another source

A companion app can obtain the runtime independently and supply a hex file, optionally prefixed with `0x`. The portable verifier accepts 1–24,576 bytes and preserves leading zeroes.

```sh
ethotype check "$property" runtime.hex
ethotype check "$property" runtime.hex --proof "$proof_cid"
```

With a property CID these checks need only IPFS, the installed verifier and, without `--proof`, a [proof index](#proof-indexes) that Ethotype knows. A result marked `source=runtime` applies to the supplied bytes. The caller must establish which contract or deployment those bytes belong to. A rule using the exit interpreter still assumes its EVM semantics.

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
ethotype check "$property" runtime.hex
```

Better, name the index in your [catalog](catalogs.md#describe-the-rules-and-point-to-the-proofs). Whoever checks a rule through the catalog then needs no setting. Ethotype searches the indexes in `ETHOTYPE_INDEXES` first, up to 32 sources separated by commas, then those of the catalog in use. Without the setting it also searches the indexes of every catalog it has read. This includes the indexes for any premises of a linked proof. No index comes with Ethotype. A check that knows none answers UNKNOWN and says that it needs a catalog or a proof file. Pinning a proof alone does not advertise it to all readers. A check with no verified answer returns UNKNOWN.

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

Each property links a Lean expression and one [model](../src/models.rs), the definitions that the expression uses. A wallet downloads a model that it doesn't have. For the exit example the model is [ExitModel](../lean/ExitModel.lean). The 48-hour deadline lives in [the expression](../examples/wallet-rules/RightToExit.lean). `show` renders it in Lean. `fetch --definitions` checks all five blocks and emits the shared export of 694 declarations (1,298,108 bytes).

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

### Models in several parts

The index above names its blocks `model` and `tail` and its encoding `pcc-ndjson-zlib-v0`. Such a model repeats everything that it uses, also from Lean's own library, and fits into two blocks. A larger model, for example of the whole EVM, uses the second encoding. Its index is a DAG-CBOR map with three keys in canonical order.

```
{"lean": "4.36.0", "parts": [link, link, …], "encoding": "pcc-ndjson-zlib-v1"}
```

In bytes that is `a3`, `64 "lean"`, `66 "4.36.0"`, `65 "parts"`, `81` to `90` for one to sixteen links of 41 bytes each, `68 "encoding"` and `72 "pcc-ndjson-zlib-v1"`: 48 bytes and 41 for each part. A wallet accepts no other spelling, so one list of parts has one index and one CID. The parts are a list. The same parts in another order are another model.

The parts are one export, cut at line ends and compressed with zlib level 9. A part takes whole lines of at most 1 MiB together. If that gives more than sixteen parts, it is 2 MiB, and so on up to 6 MiB. A longer line is a part of its own. So the text alone says where its parts end, and a wallet refuses parts that end elsewhere. Each part is one block of at most 1 MiB, and all parts unpack to at most 96 MiB.

Such a model leaves out what the modules `Init` and `Std` of the named Lean declare. The wallet loads it on exactly these two modules. If a part declares one of their names again, the declaration must be the same. The same holds for the names of Bytecode and of the rest of Lean, which the wallet knows but does not load. A rule on such a model can use what the model declares and what `Init` and `Std` declare. A wallet with another Lean answers UNKNOWN and names the Lean that the model needs.

Loading a large model takes longer. A check of a rule on a model of this kind can use 120 seconds of processor time and 4096 MB, and the kernel has four times its usual budget for the model alone. The rule and the proof then have the usual budget. Ethotype [keeps a model that the kernel has checked](#checked-once-then-kept), so only the first check takes that long. `ethotype build` writes the first encoding only.

### Libraries of theorems

A proof about a real contract in a model of the whole EVM needs many theorems that no rule mentions. A proof table is too small for them, and the model is not their place: the model says what a rule means, so every line of it wants a reader. A library holds them. It is more text of the same kind, with theorems and the definitions that only proofs use, and a proof names it by its CID.

```
{"base": link, "parts": [link, link, …], "encoding": "pcc-ndjson-zlib-v1"}
```

In bytes that is `a3`, `64 "base"`, a link of 41 bytes, `65 "parts"`, `81` to `90` for one to sixteen links, `68 "encoding"` and `72 "pcc-ndjson-zlib-v1"`: 82 bytes and 41 for each part. Only this spelling is a library. `base` links what the library rests on, which is the index of a model in several parts or of another library. So a library belongs to one model. A proof can need up to four libraries, one on the other, and the lowest one rests on the model of the rule. The parts are cut, compressed and limited like those of such a model: sixteen blocks of at most 1 MiB, which unpack to at most 96 MiB.

A proof with a library begins with `proof-v3`. Its first line has the CID of the uppermost library after the size and the SHA-256 of the contract, and everything else is as in a `proof-v2`: `PASS` or `FAIL` for a claim without inputs, `EVAL` and the row of the evaluator for one with inputs, and the same rows.

```
proof-v3 PASS 117 21f1…c9bc bafyrei…
proof-v3 EVAL 117 21f1…c9bc bafyrei… 7
```

The wallet fetches the libraries like the blocks of a model, from the gateways, its block folder or Kubo. A [saved copy](saving.md) of a rule does not hold them. The wallet compares every block with its CID and every index with the one spelling, and it follows `base` down to the model. If that is not the model of the rule, the answer is UNKNOWN. Then Lean works in this order:

1. It loads the model, reads the rule and checks that the rule uses only what the model and `Init` and `Std` declare. The kernel checks the statement about this contract. Now the question is fixed, and nothing of a library has been read.
2. It loads each library from the lowest one upwards. The kernel checks every declaration. A library may use everything below it, and it declares only names that are new. So it cannot change a definition of the model, of Lean or of another library, and it cannot define a name of the rule. It cannot add an axiom, a constant without a visible definition or anything that Lean calls unsafe, and none of its names begins with `_pcc`.
3. The kernel checks the proof, which may name what the libraries declare. The checker then reads everything that the proof uses, down through the theorems of the libraries, and allows the same three axioms as always. Lean has the axiom `sorryAx` for unfinished proofs, and a library can name it. A proof that rests on such a theorem gets UNKNOWN. A library with such a theorem is still good for the proofs that do not use it.

A check with libraries can use 150 seconds of processor time and 8192 MB. Like every check, it ends after 240 seconds. The kernel has 120,000,000 steps for each library. The model, the rule and the proof have the budgets that they have without a library. These limits are about three times what the proof of a real wallet contract needed when they were chosen: one library of 92.8 MB in 15 parts, 38,621,304 steps of the kernel, 48 seconds and 2.7 GB.

A `proof-v2` names no library and is checked without one, as before. A rule on Bytecode, on ExitModel or on a model in one or two blocks has no proofs with libraries. A proof with a library answers a rule about one contract, with or without scalar inputs. It cannot be a [linked proof](#discover-a-proof-graph) or a premise of one yet. Versions of Ethotype before this format answer UNKNOWN for a `proof-v3`.

### Checked once, then kept

The kernel checks every declaration of a model in several parts and of a library, and for the wallet proof above that takes most of a minute. So Ethotype keeps what the kernel has accepted. A check that ends with an answer writes each model and each library that the kernel went through as a compiled Lean module into `~/.cache/ethotype-lean`, under the CID of its index. The module of a model holds what the model adds to `Init` and `Std`. The module of a library holds what the library adds, and it imports the module of what the library rests on. The next check that needs them imports the modules and reads no text.

| The wallet proof above | Processor time | Memory |
| --- | ---: | ---: |
| First check, or every check without the cache | 49 s | 2.7 GB |
| Later checks | 4 s | 1.7 GB |

The two modules take 5.2 MB for the model and 61.7 MB for the library.

Everything else happens on every check and in the same order. The wallet fetches the blocks and compares them with their CIDs. Those CIDs say which modules belong to them: the CID of a library covers its parts and what it rests on, down to the model and its Lean. Lean reads the rule on the model alone and then brings in the libraries. The kernel checks the statement and the proof, and the checker reads everything that the proof uses, down to the axioms. The limits of a check stay the same too. A proof has as much processor time when Lean imports its model and libraries as when the kernel goes through their texts. So a proof that has its answer on the first check has it on every later one. The modules that a check imports add their size to its memory limit.

Lean trusts a module that it imports. The kernel does not see its declarations again. So Ethotype is careful about which modules it uses:

- It uses the folder only if it and the folders above it are yours and nobody else can write to them. Otherwise it keeps nothing, and the kernel checks every text in every check.
- Beside each module it stores the CID of the model or library and the SHA-256 of the file. It compares both before every use. A file that is damaged, cut short or stored under another CID is not used. Neither is the module of a library if a module below it is missing or damaged. The kernel then checks the texts as before, and the modules are written again.
- A check that fails, runs out of its limits or is interrupted keeps nothing.
- A model is not kept if its text leaves out a name that the kernel adds itself, such as a recursor of a nested type. A rule may use only the names in the text, and a module does not say which those are. The texts that `lean-export` writes list every name.
- Modules are kept apart for each version of the checker's Lean files, of Lean and of the kernel's budgets. A new checker lets the kernel check everything once more.

Two checks can need the same model or library at the same time before it is kept. Then one of them lets the kernel go through the text, and the other one waits for the module. It waits for a third of the time that it has left at most, which is 80 of the 240 seconds of a check. After that it lets the kernel go through the text as well and keeps nothing. A check that waited that long still has 160 seconds, which is more than the processor time that it may use. After a check that had its answer and no module to keep, nobody waits for that model or library any more.

The SHA-256 finds damage. It cannot find a module that somebody wrote on purpose and stored with its SHA-256. So the folder is [something that you trust](assumptions.md#what-runs-on-your-machine), like the program itself. With `ETHOTYPE_NO_CACHE=1` Ethotype reads and writes nothing there. The modules [take disk space](install.md#checked-models-and-libraries) until you delete them.

[Rebuild and check the exported definitions](../tools/exit-model/README.md) with the pinned QED reader. QED checks the reconstructed declaration hashes and axiom sets at build time. The CID identifies an exact encoding, so changing serialization or compression can change it. Wallets compare the property to the reviewed model locally and can check a runtime without downloading the exported definitions, Rust or QED.

The compact `proof-v2` format requires rebuilding and reannouncing earlier proofs. This proof format change preserves property CIDs. The two rules in [wallet-rules](../examples/wallet-rules/) keep their existing CIDs. Bytecode-only predicates previously linked to ExitModel now have new CIDs. Rebuild and republish those properties, proof announcements and affected catalogs. Review the new CIDs before updating wallet pins.

## Run the whole exchange locally

Use a reviewed checkout on Linux with [the program built](../CONTRIBUTING.md), Python 3.11+, Kubo (`ipfs`) and Foundry (`forge` and `anvil`). Run `(cd tests/contracts && forge build)` once to cache Solidity 0.8.33 for offline compilation. Tested with Kubo 0.43.1 and Foundry 1.9.0.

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

The wallet runs its own copy of the program, in a folder with nothing else in it. The test fails if that copy changes. To check that a wallet with another version understands what this one publishes, name its program.

```sh
ETHOTYPE_WALLET=/path/to/another/ethotype ./tools/examples ipfs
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

The wallet trusts its installed Lean toolchain, [proof checker](../lean/Verify.lean), the rule with its model and the Ethereum RPC endpoint. The checker requires an exact match to the expected property encoding and checks the installed toolchain file and model sources against recorded hashes. The kernel checks the proof against the exact statement the wallet builds from the runtime and policy. No downloaded Lean source runs. Providers can withhold evidence or delay discovery. A block number alone does not establish finality or authenticate chain data.

The [right-to-exit example](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md#what-counts-as-a-switch-in-this-demo) checks the ability to change a pointer, assumes the user can act as owner, and does not establish how a real wallet routes calls through that pointer.
