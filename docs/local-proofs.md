# Prove a rule against your runtime locally

Start with the full [Ethotype installation](install.md) and its pinned Lean toolchain. This exercise runs offline and publishes nothing. Only compile Lean sources you trust. Lean can run code while compiling them.

## Try a one-byte contract

In a new directory, make a rule that requires fewer than 512 bytes and a runtime consisting of one EVM `STOP` instruction.

```sh
mkdir proof-demo && cd proof-demo
ethotype init
ethotype build
printf '0x00\n' > runtime.hex
ethotype prove size-limit runtime.hex --init Proof.lean
cat Proof.lean
```

If you change the rule, keep the exported definition and filename in sync. For example, `def TinyRuntime` goes in `TinyRuntime.lean`. Update the filename in `ethotype.toml` and rebuild. The catalog name can still be `size-limit`.

The starter imports a temporary module that Ethotype assembles for each proof. `Target.property` is the selected rule. `Target.runtime` contains the exact bytes you supplied. The theorem claims the rule holds for those bytes. The two tactics expand the definitions and try to solve the resulting question by computation.

```lean
import Target

theorem certificate : Target.property Target.runtime := by
  unfold Target.property Target.runtime
  decide
```

After reviewing the starter, compile the evidence and replay it.

```sh
ethotype prove size-limit runtime.hex --lean Proof.lean
ethotype check size-limit --runtime runtime.hex --proof runtime.pcc
```

Expect **CHECKED** from `prove` and **PASS** from `check`. The exporter checks the certificate with the wallet verifier before writing the file. A valid refutation also gives CHECKED. Use `check` to obtain the verdict and its exit code. PASS is 0, FAIL is 1, and UNKNOWN is 2. A compilation error leaves the question open.

The output defaults to the runtime path with its extension replaced by `.pcc`. Use `--out another.pcc` to keep multiple attempts. Both starter and proof creation refuse to overwrite files. The file contains the same compressed proof block used for IPFS. Keep the property CID and exact runtime with it. A recipient can use `ethotype check` without compiling your Lean source.

## Replay from a separate directory

After the one-byte example, export the built rule with its local name. This works offline before publication.

```sh
ethotype id size-limit
ethotype fetch size-limit --out reviewed
cp runtime.hex runtime.pcc reviewed/
(
  cd reviewed &&
  ethotype id size-limit &&
  ethotype check size-limit --runtime runtime.hex --proof runtime.pcc
)
```

The two IDs should match. A recipient with the same Ethotype installation and pinned Lean toolchain can repeat the last two commands in the saved directory. Compare the ID with the one you reviewed separately. Changing the runtime requires fresh evidence even if it still meets the size limit.

## Use your Solidity build

From a Foundry project, export the deployed bytecode and use its absolute path in your Ethotype project.

```sh
forge inspect MyContract deployedBytecode > MyContract.hex
runtime="$PWD/MyContract.hex"
```

Use the runtime hex only, between 1 and 24,576 bytes, with an optional `0x` prefix. Creation bytecode includes constructor logic. Check the actual deployed bytes if your deployment links libraries or patches immutable values. Compiler version, optimizer settings and metadata can also change the bytes. A changed runtime needs its own evidence.

In the directory with the built size-limit project, try the same proof against this new runtime.

```sh
ethotype prove size-limit "$runtime" --lean Proof.lean --out contract.pcc
ethotype check size-limit --runtime "$runtime" --proof contract.pcc
```

If the runtime has at least 512 bytes, the claim is false. To prove that, copy the starter to `Refute.lean` and replace its theorem declaration with the following line. Keep the two tactics underneath.

```lean
theorem certificate : ¬ Target.property Target.runtime := by
```

```sh
ethotype prove size-limit "$runtime" --lean Refute.lean --out refutation.pcc
ethotype check size-limit --runtime "$runtime" --proof refutation.pcc
```

Expect **FAIL** after a verified refutation. For more complex properties, `decide` may fail even when the claim holds. Read the goal in the Lean diagnostic, then replace the starter tactics with a proof specific to the rule. See the [eight-case proof](../examples/restore/PhoneFirst.lean) and [single counterexample](../examples/restore/Backdoor.lean). Check [which compiled layouts the model supports](../examples/restore/README.md) before interpreting a refutation.

## Choose a published rule

Run `ethotype list DOMAIN` and `ethotype show DOMAIN/NAME` to inspect the rule and required inputs. A remote lookup needs IPFS. To work offline afterward, run `ethotype fetch DOMAIN/NAME --out reviewed`, enter `reviewed`, and use the local name from `ethotype list`. Compare its CID to the one you reviewed.

- For scalar inputs, `--init` generates an evaluator and a theorem covering **all** input values in the declared order. Supply wallet values to `check` with `--input NAME=VALUE`. For chain inputs, give `check` the deployed address in place of `--runtime FILE` and set `ETH_RPC_URL`. See the [Safe proof](../examples/safe/Proof.lean).
- Properties with additional code inputs need [composition](authoring.md#compose-proofs). The local command produces a single standalone proof.
- To publish later, follow the [publisher instructions](authoring.md#prove-and-verify). The publication command compiles your trusted source again. The lower-level `src/ethotype/lean/export` utility writes uncompressed evidence for `lean/check`. Use `ethotype prove` for files intended for `ethotype check --proof`.
