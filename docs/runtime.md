# Verify once and evaluate offline

A wallet build can turn a reusable Lean proof into a small predicate. It ships the predicate with a trusted CID. Each account still needs fresh, authenticated runtime bytes and inputs.

```mermaid
flowchart LR
    subgraph Build
        A["Property + runtime + proof"] --> B["ethotype prepare"]
        B --> C["Lean checks the extracted program"]
    end
    subgraph Wallet
        C -->|File + trusted CID| D["ethotype evaluate"]
        E["Authenticated runtime and named inputs"] --> D
        D --> F["PASS · FAIL · UNKNOWN"]
    end
```

## Try the same code with two configurations

From the repository root, run the [recovery exercise](../examples/recovery/) with a new output directory. It publishes the proofs to isolated IPFS nodes, prepares both predicates, stops IPFS, and checks real account evidence against signed payments on Anvil.

```sh
./tools/examples recovery --out wallet-build
cat wallet-build/shared.json
```

The `Prepared shared` line prints the CID of the 332-byte file. For this revision it should match the pin below. Run the following in a fresh shell from the repository root, even after stopping Lean and IPFS.

```sh
pin=bafkreia7bzfqgzpngevkxbjpkbsrxkt4uhq3ll3vwmbye67rjm755vis7y
ethotype evaluate wallet-build/shared.json wallet-build/shared.hex --expect "$pin" \
  --input storage:0=42 --input storage:1=0 --input wallet:signer=42
# PASS

ethotype evaluate wallet-build/shared.json wallet-build/shared.hex --expect "$pin" \
  --input storage:0=42 --input storage:1=99 --input wallet:signer=42
# FAIL
```

These synthetic inputs illustrate the decision. For actual recovery, [wallet.py](../examples/recovery/wallet.py) authenticates the code and both slots, supplies its own signer, and calls the same evaluator. Missing evidence, a changed file or a different runtime yields UNKNOWN.

## Prepare a rule in your own build

Use a built or fetched property, the deployed runtime hex and a standalone proof. Omit `--proof` to search the configured [proof indexes](ipfs.md#proof-indexes).

```sh
pin=$(ethotype prepare sole-signer account.hex --proof account.pcc --out guard.json)
```

Store the returned CID in trusted configuration for that property and runtime. A CID from the same untrusted source as the JSON file proves nothing about verification. The JSON file commits to the property CID (including its model), the ordered input sources, runtime SHA-256, proof CID, program and format. The prepared CID covers that whole file. No account-specific answers are cached.

For a Python wallet, the only Ethotype modules needed during evaluation are [predicate.py](../src/ethotype/predicate.py), [inputs.py](../src/ethotype/inputs.py) and [content.py](../src/ethotype/content.py). They use the standard library.

```python
from ethotype.predicate import evaluate

receipt = evaluate(packet_bytes, trusted_pin, authenticated_runtime,
                   {"storage:0": primary, "storage:1": secondary, "wallet:signer": signer},
                   property_id=expected_property)
```

## How the program connects to Lean

[The checker](../src/ethotype/lean/Verify.lean) checks the original certificate for every input, extracts a program, then reads that exact program back into a Lean expression. The kernel checks the original proof against the rebuilt expression too. This second check prevents an extraction mistake from silently changing the question.

The first version supports standalone `decide` expressions over up to eight scalar inputs. Each digit from `0` to `7` pushes the corresponding input. `z` pushes zero. `=` and `!` compare two words for equality and inequality. `&` and `|` combine two Booleans. A valid program ends with exactly one Boolean. The shared account's entire program is `2z!02=1z=12=|&&`.

The wallet trusts the small interpreter and the build that selected its pin. Lean checks the program's meaning in the model. The Python interpreter itself has execution tests, with no machine-checked proof of equivalence yet. Use `ethotype check` for full Lean replay, linked proofs, or evaluators outside this subset.
