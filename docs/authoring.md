# Publish a Lean security property

[Try a local proof before publishing](local-proofs.md) · [Inspect and type-check Lean files](lean-env.md)

An organization can publish a rule from its own repository. An account developer imports the rule by CID, then supplies a proof about a specific runtime. The wallet verifies both against the installed Lean model.

```mermaid
flowchart LR
    L["Local Lean file"] --> B["ethotype build"]
    B --> C["ethotype publish"]
    C --> I["Catalog on IPFS"]
    I --> P["Property CID"]
    P --> D["Developer proves it"]
    P --> W["Wallet checks it"]
    D -->|proof via IPFS| W
    R["Runtime from Ethereum"] --> W
```

The [example project](../examples/wallet-rules/) publishes a 48-hour exit rule and a separate restriction on outsider writes. The [StrictExit proof](../examples/strict-exit/Proof.lean) works with the exit rule.

## Create and review a project offline

[Install Ethotype](install.md), then start in a new directory.

```sh
mkdir wallet-rules
cd wallet-rules
ethotype init
```

This creates two files. The catalog label goes in `ethotype.toml`.

```toml
[properties]
size-limit = "SizeLimit.lean"
```

For a bytecode-only rule, the public definition matches the filename and has type `Demo.Code → Prop`.

```lean
import Bytecode

def SizeLimit (code : Demo.Code) : Prop := code.size < 512
```

Run the following only on trusted local sources. Compiling Lean can execute code.

```sh
reviewed=$(ethotype build)
ethotype list
ethotype show size-limit
ethotype id size-limit
```

The build prints the catalog CID on stdout and the rules and sizes on stderr. It inlines local helpers, exports the predicate as a compact Lean expression, and checks its type and dependencies with the installed kernel. It rejects unfinished terms and unauthorized axioms. Review what the predicate actually says. Lean can also type-check a rule that always returns true. Notation can hide something too, for example an unusual meaning of `<`. `show` then prints the rule a second time with everything spelled out.

Keep one file per property in the project directory. Put any helper definitions in that file. Import [Bytecode](../lean/Bytecode.lean) for byte-level rules or [ExitModel](../lean/ExitModel.lean) for the exit interpreter. A proof must work with the same definitions as its rule. The portable format supports closed predicates and a bounded subset of Lean expressions.

## Bring your own definitions

Some rules need more than byte access or the exit interpreter, for example a list of all instructions or a larger part of the EVM. Put such definitions into one Lean file and name it at the top of `ethotype.toml`, above `[properties]`.

```toml
model = "Opcodes.lean"
```

Rules and proofs can then `import Opcodes`. The file itself can import `Bytecode` or `ExitModel`. New inductive types, structures and recursive functions are fine. Axioms, `sorry` and unsafe code are not. `build` exports what the file defines, and `publish` uploads the export with the rules that use it. Theorems, notation and tactics stay with you. The export also contains the usual logic, numbers and lists. If a rule uses something else from the Lean library, `build` asks you to use it in the file too. So the CID fixes the meaning of everything in the rule.

Wallets need no update. They fetch the definitions with the rule and check them with Lean's kernel. The CID of the rule covers them, so any change to a definition gives the rule a new CID. Rules that use none of your definitions keep the CID that they have without the file.

Whoever writes a proof for such a rule needs your Lean file and the same line in their `ethotype.toml`. The compressed export is limited to 1 MiB. Wallets also read [models in up to sixteen such blocks](ipfs.md#models-in-several-parts), which `build` does not write yet.

[This example](../examples/own-model/) asks whether a contract is free of instructions that run foreign code.

## Publish the reviewed build

Use a [running Kubo node](catalogs.md#publish-from-a-shared-node). In the author project, run

```sh
catalog=$(ethotype publish --expect "$reviewed" --domain example.org)
ethotype list "$catalog"
```

Replace the example domain with yours or omit `--domain`. The CLI prints the DNSLink or ENS record for the owner to set. It pins the catalog, roots, predicate tables and each required model once. It checks every predicate before pinning. Changing the source files requires another build. `--expect` refuses publication if the catalog CID differs from the one you reviewed.

Commit the Lean sources and `ethotype.toml`. The local `.ethotype-build.json` is disposable. Ethotype only uses one that you built yourself on this machine, because a copied one could contain other rules than the sources. Source files, filenames and the build cache stay local. The published expressions reveal the logic of the rules.

## Prove and verify

A developer can inspect that predicate from the catalog CID alone. `fetch --predicate` writes its expression table. `fetch --definitions` writes the shared model export. The installed Lean environment supplies the standard library.

```sh
ethotype show "$catalog/size-limit"
ethotype fetch --predicate "$catalog/size-limit" > size-limit.expr
ethotype fetch --definitions "$catalog/size-limit" > model.ndjson
```

For a runtime shorter than 512 bytes, the developer's local `Proof.lean` can be this small.

```lean
import Target

theorem certificate : Target.property Target.runtime := by
  change Target.runtime.size < 512
  decide
```

```sh
# Developer
proof=$(ethotype publish proof "$catalog/size-limit" runtime.hex --lean Proof.lean)

# Wallet
ethotype check "$catalog/size-limit" "$address" --proof "$proof"
```

To publish many proofs under one stable name, set up a [proof index](ipfs.md#proof-indexes). Readers can then omit `--proof`.

The developer can also prove the negation with `¬ Target.property Target.runtime`. The wallet reconstructs the exact target from the selected predicate and Ethereum bytecode. It kernel-checks the downloaded data without compiling the author's or developer's source. A valid refutation yields FAIL. Unavailable or rejected evidence yields UNKNOWN.

## Rules about plain bytes

A rule can take the contract as Lean's own `ByteArray` in place of `Demo.Code`. Ethotype sees the type of the first argument and writes a table that begins with `predicate-v2`.

```lean
def StartsWithPush (code : ByteArray) : Prop := 0 < code.size ∧ code[0]! = 0x60
```

The checker applies such a rule to one closed term, the one that Lean itself writes for these bytes:

```lean
ByteArray.mk (@List.toArray UInt8 [b₀, b₁, …])   -- each bᵢ is @OfNat.ofNat UInt8 n (@UInt8.instOfNat n)
```

The list is built from `List.cons` and `List.nil`, and `n` is the byte as a literal from 0 to 255. Every byte of the contract is in the list, leading zero bytes too, and a contract without bytes has the empty list. The commands of a wallet still ask about 1 to 24,576 bytes. `Target.runtime` is this term in a proof. The kernel reads the whole list each time a rule asks for its length or for a byte by its place, so a proof about 24,576 bytes can ask a few such questions within its limits.

A rule about plain bytes takes scalar inputs like any other rule. It takes no `code:SLOT` input yet and cannot use or be a premise of a [linked proof](#compose-proofs). If your project has a model of its own, use `ByteArray` in a definition of the model file, so that the model declares what the bytes are written with.

## Proofs with a library

A proof table holds 1 MiB. A proof about a real contract in a large model needs more: lemmas about the model, and definitions that only proofs use. They go into a [library](ipfs.md#libraries-of-theorems), which the proof names by its CID. A library is for a rule on a [model in several parts](ipfs.md#models-in-several-parts), and neither `ethotype.toml` nor `ethotype publish proof` writes one yet. The lower-level tools do, from trusted local sources:

```sh
# The model as text, and the lemmas that a proof needs. Name the theorems. What they use comes along.
ethotype lean-export --define-large Model.lean model.ndjson
ethotype lean-export --large Model.lean model.ndjson --define-library Lemmas.lean lemmas.ndjson Lemmas.sized Lemmas.other

# The blocks to pin: parts/part-00.zlib, … and parts/library.cbor. Prints the CID of the library.
model=$(ethotype lean-export --cut model.ndjson model-parts)
ethotype lean-export --cut-library lemmas.ndjson "$model" parts

# A proof that imports Lemmas.lean, and the check that a wallet's Lean runs.
ethotype lean-export --large Model.lean model.ndjson --library Lemmas.lean lemmas.ndjson rule.expr runtime.hex Proof.lean proof.pcc
ethotype lean-check --large model.ndjson --library lemmas.ndjson verify rule.expr runtime.hex proof.pcc
```

`Lemmas.lean` imports the model file, and `Proof.lean` imports `Target` and `Lemmas`. The library gets the named declarations and everything that they use, with the proofs of the theorems, and leaves out what the model and `Init` and `Std` declare. For a second library on the first, repeat `--library SOURCE TEXT` in order, and give `--cut-library` the CID of the library below. Four are the most.

A library declares only names that are new, so keep its names apart from those of the model. It has no axiom and nothing that Lean compiles without the kernel: `sorry`, `native_decide`, `partial` and `unsafe` definitions and `opaque` constants stay out. The tools refuse most of this when they write the library, and the wallet refuses a proof that uses the rest. The proof is a `proof-v3`, and `proof.pcc` is its text. A wallet takes it compressed with zlib, as a file or as a raw block: pin that block and the blocks of the library on your node and give the wallet the CID with `--proof`. No command adds such a proof to a [proof index](ipfs.md#proof-indexes) yet, and it has no `--using` premises.

## Add deployment or wallet inputs

Declare up to eight distinct sources. For each scalar source, append a `Nat` argument to the Lean definition after the contract, in the same order. Scalar values are unsigned 256-bit integers. The [owner example](../examples/owner-check/) includes the full project and a reusable developer proof.

```toml
[properties]
owner-check = { file = "OwnerCheck.lean", inputs = ["storage:0", "wallet:owner"] }
```

| Source | Supplied by |
| --- | --- |
| `storage:0` | RPC storage word at the selected contract and block. Use a decimal slot index. |
| `wallet:owner` | Wallet via `--input owner=VALUE`. Use a public value in decimal or 0x hex. |
| `address` | The deployed address being checked |
| `chainid` | The chain ID reported by the configured RPC |

The property CID commits to the source list and its order. Concrete values stay out of IPFS discovery and publication. A check of a file can only take wallet inputs. Chain inputs require a deployed address. Supply each wallet label once. For catalog checks supply the union of the required wallet labels.

The developer defines `evaluate` with the same extra arguments and a Boolean result. The certificate proves the equivalence for all input values. The proof is reusable for every deployment with that exact runtime. The wallet verifies the proof on each check and kernel-checks the result for its actual inputs. The CLI currently performs both steps locally, without a verification cache.

## Compose proofs

The wallet's property defines what to read. A developer can prove that property by combining claims about the target and any declared code inputs.

```toml
[properties]
owner-only = { file = "OwnerOnly.lean", inputs = ["code:1", "storage:0", "wallet:owner"] }
```

```sh
ethotype publish proof "$owner_only" Proxy.hex --lean Link.lean --using "0:$delegates" "1:$guarded"
```

The number before each property selects a contract. **0** means the target. **1** means the first code input, **2** the second, and so on. These are positions in the input list, independent of storage slot numbers. The order of the arguments after `--using` gives the Lean names `Target.p0`, `Target.p1`, etc. Several claims can use the same contract.

Declare all code inputs first. Each uses one of eight available sources and supplies two Lean `Nat` arguments, the byte length and the big-endian bytes. The wallet reads each pointer and runtime at the same block hash.

| Source | Where the wallet looks |
| --- | --- |
| `code:7` | Read slot 7 on the target, then fetch the code at that address. |
| `code:7/2` | Read slot 2 on the contract found through slot 7. Declare `code:7` first. |
| `storage:2` | Read a scalar word from the original target. |

A premise on subject 1 with its own `code:2` input needs the path `code:7/2` in the example above. Ethotype derives that mapping automatically. A delegate call using the original target's storage needs a path from the target.

Write the [link theorem](../examples/composition/Link.lean) with one `Demo.Code` argument per code input, then the premise proofs in order, then any scalar arguments. With scalar arguments, prove equivalence to `evaluate` for every value. Without them, [prove the conclusion directly](../examples/graph/Safe.lean). A link can use 1–8 premises. Each can itself be proved by composition. The leaves supply positive proofs. Scalar inputs belong to the final property. See the [complete graph example](../examples/graph/) and [limits](assumptions.md).

## Test on a private network

From the full checkout, run `tools/test flow/author` with the [local demo dependencies](ipfs.md#run-the-whole-exchange-locally). It builds with IPFS disabled, uses three independent Kubo stores, verifies a deployed controller, and deliberately advertises the same proof against a stricter property.

## Identity

Each authored root is a DAG-CBOR map linking the selected model and a raw expression table. The table begins with `predicate-v1`, or with `predicate-v2` if the rule takes [plain bytes](#rules-about-plain-bytes). The label belongs to the catalog. Changing the label preserves the property CID and changes the catalog CID. To publish just one rule, run `ethotype publish property size-limit`. It returns the same CID as `ethotype id size-limit`. Two rules that produce different expression tables have different CIDs, even if they are mathematically equivalent.

For a real example, see [RightToExit.lean](../examples/wallet-rules/RightToExit.lean). The time limit is part of the predicate. The wallet applies every predicate to the deployed bytes in exactly the same way. See [the assumptions shared by all rules](assumptions.md).
