# What Ethotype fixes in code

The rule author chooses a predicate. The developer proves a fixed claim or proves a function that computes the answer for changing inputs. The wallet supplies the runtime bytes and any declared observations. [Right to exit](../examples/wallet-rules/RightToExit.lean) and [no outsider writes](../examples/wallet-rules/NoOutsiderWrites.lean) use the same commands and verifier.

## What the proof covers

| Fixed choice | Consequence |
| --- | --- |
| [Predicate arguments](../src/inputs.rs) | Each predicate takes the contract followed by `Nat` arguments from up to eight sources. The contract is a `Demo.Code`, or a `ByteArray` of its [plain bytes](authoring.md#rules-about-plain-bytes) in a `predicate-v2` rule, which takes no `code:SLOT` source. Each leading `code:SLOT` or nested `code:SLOT/SLOT` supplies its runtime’s byte length and bytes as two natural numbers. The property CID fixes the input order and sources. The remaining arguments are unsigned 256-bit values from contract storage, the deployed address, the chain ID or named local inputs. |
| [Runtime input](../src/ethereum.rs) accepts 1–24,576 bytes | A deployed check uses `eth_getBlockByNumber` to select the latest block hash. Both `eth_getCode` and `eth_getStorageAt` must accept that hash with `requireCanonical`. The wallet trusts the selected RPC, by default [a public service](install.md#online-checks). There is no independent state proof or finality check. File checks trust the caller to identify the bytes and allow only local wallet arguments. |
| [Models](../src/models.rs) are the Lean definitions that a rule uses | The CID of a rule covers its model, so nobody can change the meaning of a published rule. Bytecode and ExitModel come with the installation and are compared with their [exports](../tools/exit-model/README.md). Any other model is [loaded as data](../lean/PccModel.lean). The kernel checks each of its declarations. It can't add axioms or change anything that the installed Lean 4.36.0 already defines. |
| A [library](ipfs.md#libraries-of-theorems) belongs to a proof, never to a rule | A `proof-v3` names up to four libraries of theorems, one on the other, on a model in several parts. The checker fixes the rule and the statement about the contract on the model alone and reads the libraries after that. A library declares only names that are new and adds no axiom. Whoever writes a proof chooses its libraries, so nothing in them needs your trust: the kernel checks each declaration, and the checker reads what the proof uses down to the axioms. |
| A model says what its author wants it to say | The kernel checks that definitions are well formed, never that they describe Ethereum correctly. Names are the author's choice too. Read the definitions with `show RULE --print NAME`. A rule can use only what its own model declares, so a later Lean cannot change its meaning. |
| The verifier's own modules are loaded beside the model | It rejects any predicate or proof that refers to them. For rules on the two installed models, other references to the standard library depend on the pinned Lean. |
| [Exit interpreter](../lean/ExitModel.lean) models five storage slots, 23 opcodes and 64 execution steps per call | These assumptions apply to rules using `Exit.run`. Unsupported execution returns `none`. A predicate must say how to handle that result. A byte-length rule never runs the interpreter. |

The [Lean Account demo](../examples/lean-account/) checks the implementation address and signer configuration. The [composition demo](../examples/composition/) also reads the implementation's code. Both rely on the same RPC. The property author must specify the correct pointer slot, storage context and execution semantics. Ethotype does not simulate a factory.

[Composition](../src/composition.rs) uses the Bytecode model. Only the wallet's chosen property can authorize code reads. Each pointer must be a nonzero 20-byte address distinct from its immediate parent, without packed high bits. A batch supports at most 100 targets at one block with identical ordered runtimes.

The [offline verifier](../src/verifier.rs) checks an acyclic graph of up to 32 claims with up to eight premises each. Each premise is a positive claim with no scalar inputs. Only the final claim may use scalar observations. The [resolver](../src/resolver.rs) bounds each graph search to four offers per lookup, 256 candidate expansions and four complete kernel replays. If the wallet finds no valid proof within the budget, it returns UNKNOWN. A failed premise alone cannot refute the final rule.

## What the tools assume

| Area | Fixed choices |
| --- | --- |
| [Authoring](../src/project.rs) | `ethotype.toml`, one local Lean file per rule, a definition matching its filename, helpers inlined. The [proof exporter](../lean/Prove.lean) requires a theorem named `certificate`. It proves the property or its negation for fixed claims. For additional arguments it proves an [equivalence for all values](../examples/owner-check/Proof.lean). |
| [Evidence](../lean/Predicate.lean) | `predicate-v1` and `predicate-v2` tables up to 256 KiB and 16,384 rows, `proof-v2` and `proof-v3` tables up to 1 MiB and 65,536 rows. The kernel checks terms with only `propext`, `Classical.choice` and `Quot.sound` allowed as axioms. Lean 4.36.0 has these three and `sorryAx` for theorems, and no axiom that lets the kernel trust compiled code. The checker has time and memory limits: 35 seconds of processor time and 3072 MB for a check, 120 seconds and 4096 MB for a rule on a [model in several parts](ipfs.md#models-in-several-parts), or 150 seconds and 8192 MB for a proof with [libraries](ipfs.md#libraries-of-theorems). The two larger limits are for a check in which the kernel goes through such a model or library. Once they are [kept](ipfs.md#checked-once-then-kept), a check has the first limits, and as much more memory as the kept files take. A proof that somebody else published can cost a wallet that much before the answer is UNKNOWN. |
| [IPFS](../src/ipfs.rs) | [HTTPS gateways](ipfs.md#reading-through-https) or Kubo, CIDv1 with SHA-256, DAG-CBOR and raw blocks, zlib compression. Discovery uses the property CID and runtime SHA-256, and [proof indexes](ipfs.md#proof-indexes) selected by CID or secondary IPNS name (1–32, or those named by catalogs). A known proof CID skips the top-level lookup. A missed proof yields UNKNOWN. |
| [Catalogs](../src/catalog.rs) | At most 32 KiB of canonical JSON with nonempty labels up to 63 characters. Local TOML allows 256 KiB. A whole-catalog check requires every rule and runs once per distinct CID. |
| [Domains](../src/domains.rs) | Lowercase ASCII names, DNSLink at `_dnslink.pcc.<domain>` with DNSSEC for adoption and checking, validated locally whichever resolver answers, or onchain ENS contenthash at `pcc.<name>.eth` through a fixed Ethereum mainnet Universal Resolver. |

## What runs on your machine

| Part | What you trust it for |
| --- | --- |
| The [program](../src/) | It reads blocks, chain data and DNS answers, builds the exact statement for Lean and reports the answer. A mistake here can give a wrong verdict. `ethotype evaluate` relies on [its small interpreter](../src/predicate.rs) alone. |
| Its [crates](../Cargo.toml) | zlib, TLS, hashes and signatures, HTTP, JSON and TOML. [Cargo.lock](../Cargo.lock) fixes the version and checksum of each one. |
| The [Lean files](../lean/) in the program | They read the proof, check its axioms and hand it to the kernel. They are part of the program, so nobody can change them on disk. Lean compiles them on your machine, into a private cache. |
| The folder `~/.cache/ethotype-lean` | It holds those compiled files and each [model in several parts and library that the kernel has checked](ipfs.md#checked-once-then-kept). Lean trusts what it imports from there, so whoever can write into this folder can make a check say PASS. Ethotype uses the folder only if it and the folders above it are yours and nobody else can write to them. It compares each file with a SHA-256 that is stored beside it, which finds a damaged file and not one that somebody replaced together with its SHA-256. With `ETHOTYPE_NO_CACHE=1` nothing is read from the folder. |
| Lean 4.36.0 | Its kernel decides whether a proof is valid. The program compares the official release with a checksum before it unpacks it. If Elan already has this version, the program uses that copy as it is. |
| The npm package | GitHub builds the program from the public source, tests it on each platform and publishes the same files. You can also [build it yourself](install.md#without-nodejs). |

Proofs and gateways need no trust, because the program checks everything that they deliver. A catalog decides which rule a name stands for, so read the rule.

## Cost of large runtimes

The [boundary test](../tests/lean/test-runtime) proves a claim over a 24 KiB input and rejects a one-byte change. Evidence binds the exact byte length and SHA-256 digest. A proof row `r` refers to the integer reconstructed from the verifier's own bytes. Predicates cannot use this reference.

| Same boundary test | Raw | zlib |
| --- | ---: | ---: |
| Previous repeated decimal runtime | 119,068 B | 57,323 B |
| Digest and local runtime reference | 765 B | 388 B |

This fixture deliberately mentions the whole runtime in its proof. Larger proofs dominated by other terms see smaller savings. The decompressed proof is limited to 1 MiB.

## Demo choices

The [integration fixture](../tests/integration/e2e.py) selects three controllers and two deadlines, 0 and 48 hours. Other deadlines go in the author's Lean file. The [local payments demo](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/payments.md) keeps its 512-byte reader, two signing rules and certificates. Neither fixture selects proofs for the IPFS checker.
