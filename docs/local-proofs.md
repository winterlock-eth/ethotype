# Prove a rule against your runtime locally

Start with the [Ethotype installation](install.md). This exercise publishes nothing and works offline once Lean is installed. Only compile Lean sources you trust. Lean can run code while compiling them.

## Try a one-byte contract

In a new directory, make a rule that requires fewer than 512 bytes and a contract that consists of one EVM `STOP` instruction.

```sh
mkdir proof-demo && cd proof-demo
ethotype init
echo 0x00 > stop.hex
ethotype prove size-limit stop.hex
ethotype check size-limit stop.hex
```

Expect **CHECKED** from `prove` and **PASS** from `check`. PASS is 0, FAIL is 1, and UNKNOWN is 2.

`prove` compiles the rule in `SizeLimit.lean` if it changed. Then it creates `SizeLimit.proof.lean`, compiles it and checks the result with the same verifier as every wallet.

```lean
theorem certificate : Target.property Target.runtime := by
  unfold Target.property Target.runtime
  decide +kernel
```

`Target` is a temporary module that Ethotype assembles for each proof. `Target.property` is the selected rule. `Target.runtime` contains the exact bytes you supplied. The theorem claims that the rule holds for those bytes. The two tactics expand the definitions and let Lean compute the answer.

For a rule about [plain bytes](authoring.md#rules-about-plain-bytes) the first proof does not expand `Target.runtime`. It is a list with a term for each byte, and only the kernel walks through it.

As long as you leave this file as it is, `prove` also tries the opposite claim. So it gives CHECKED for a contract that breaks the rule too, and `check` answers **FAIL**. If neither works, the question stays open. Then write a better proof into the file and run `prove` again. `prove` never overwrites the file.

The result is `stop.size-limit.pcc`, the same compressed proof block that is used for IPFS. `check` finds it in the current directory by the bytes that it is about. Whoever has the rule, the contract and this file can check it without your Lean source.

If you rename the rule, keep the definition and the filename in sync. For example, `def TinyRuntime` goes in `TinyRuntime.lean`. Update the filename in `ethotype.toml`. The catalog name can still be `size-limit`.

## Replay from a separate directory

After the one-byte example, save the rule with its local name. This works offline before publication.

```sh
ethotype id size-limit
ethotype fetch size-limit --out reviewed
cp stop.hex stop.size-limit.pcc reviewed/
(
  cd reviewed &&
  ethotype id size-limit &&
  ethotype check size-limit stop.hex
)
```

The two IDs should match. A recipient with the same Ethotype installation can repeat the last two commands in the saved directory. Compare the ID with the one you reviewed separately. Changing the contract requires a new proof even if it still meets the size limit.

## Use your Solidity build

From a Foundry project, export the deployed bytecode and use its absolute path in your Ethotype project.

```sh
forge inspect MyContract deployedBytecode > MyContract.hex
runtime="$PWD/MyContract.hex"
```

Use the runtime hex only, between 1 and 24,576 bytes, with an optional `0x` prefix. Creation bytecode includes constructor logic. Check the actual deployed bytes if your deployment links libraries or patches immutable values. Compiler version, optimizer settings and metadata can also change the bytes. A changed runtime needs its own evidence.

In the directory with the size-limit rule, prove it for this contract.

```sh
ethotype prove size-limit "$runtime"
ethotype check size-limit "$runtime"
```

If the contract has at least 512 bytes, the claim is false and `check` answers **FAIL**. For more complex rules, `decide` may fail even though the claim holds. To refute one yourself, put `¬` before `Target.property`. Read the goal in the Lean diagnostic, then replace the starter tactics with a proof specific to the rule. See the [eight-case proof](../examples/restore/PhoneFirst.lean) and [single counterexample](../examples/restore/Backdoor.lean). Check [which compiled layouts the model supports](../examples/restore/README.md) before interpreting a refutation.

## Choose a published rule

Run `ethotype list DOMAIN` and `ethotype show DOMAIN/NAME` to inspect the rule and required inputs. A remote lookup needs IPFS. To work offline afterward, run `ethotype fetch DOMAIN/NAME --out reviewed`, enter `reviewed`, and use the local name from `ethotype list`. Compare its CID to the one you reviewed.

- For scalar inputs, the first proof contains an evaluator and a theorem covering **all** input values in the declared order. Supply wallet values to `check` with `--input NAME=VALUE`. For chain inputs, give `check` the deployed address instead of a file. See the [Safe proof](../examples/safe/Proof.lean).
- Properties with additional code inputs need [composition](authoring.md#compose-proofs). The local command produces a single standalone proof.
- To publish later, follow the [publisher instructions](authoring.md#prove-and-verify). The publication command compiles your trusted source again. The lower-level `ethotype lean-export` writes uncompressed evidence for `ethotype lean-check`. Use `ethotype prove` for files intended for `ethotype check`.
