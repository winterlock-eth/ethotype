# Keep a property for offline inspection

Use `ethotype fetch` to take a copy of one rule with you. To remember just its name and CID in a working directory, use [`ethotype add`](catalogs.md#use-a-short-name).

Run these commands in a writable directory with internet access.

```sh
ethotype list winterlock.app
ethotype fetch winterlock.app/right-to-exit
cd right-to-exit
cat statement.txt
```

To choose a different directory, use `ethotype fetch winterlock.app/right-to-exit --out review`. The destination must be new, and its parent must exist. The short name stays `right-to-exit` even if you rename the directory.

## Find saved copies and catalogs

Run `ethotype list` outside a project, or `ethotype list --all` anywhere. The overview includes a command to reopen each fetched directory. If you move a directory or have a copy from an earlier release, run `ethotype list` inside it once to remember its location. Missing copies disappear from the overview. Ethotype only looks at recorded paths.

No catalog comes with the CLI. Until you read one, the overview only says how: `ethotype list DOMAIN`, for example `ethotype list winterlock.app`. After a successful DNS or ENS catalog lookup, Ethotype remembers the latest list of names and CIDs it saw for that domain, and the [proof indexes](ipfs.md#proof-indexes) that the catalog names. Use `ethotype list DOMAIN` to refresh it. The offline overview is for discovery. A full reference such as `winterlock.app/right-to-exit` still resolves online and checks never fall back to a cached selection. Use `ethotype add` to pin a choice or `ethotype fetch` to keep the rule itself.

For scripts, `ethotype list --all --json` returns `catalogs` and `fetched`. A single catalog or project listing with `--json` returns its name-to-CID map.

Ethotype stores catalog snapshots and absolute directory paths in `$XDG_CACHE_HOME/ethotype/library`, normally `~/.cache/ethotype/library`. Clearing that directory leaves fetched files and project choices in place. `ETHOTYPE_NO_CACHE=1` skips the browsing history, [downloaded blocks](ipfs.md#reading-through-https) and the Lean module cache.

## Reopen the copy

Move the whole directory to a machine with the same reviewed Ethotype installation and its pinned Lean toolchain already installed. Inside the copy, these commands work without DNS, IPFS or an Ethereum node.

```sh
ethotype list
ethotype id right-to-exit
ethotype show right-to-exit
```

Use the short name here. The full name `winterlock.app/right-to-exit` asks the domain for its current choice. Compare the ID with the property CID you recorded during review. Someone who replaces an entire directory can replace its recorded ID too.

## What's in the directory?

| File | Purpose |
| --- | --- |
| `ethotype.toml` | Identifies this as a saved copy and records one local name and a fixed property CID. |
| `statement.txt` | Readable rendering saved at download time. Use `ethotype show` to regenerate the expression from the checked data. |
| `property.cbor` | The exact property block linking the predicate to its model. |
| `predicate.expr` | The portable Lean expression table, including input declarations. |
| `definitions.ndjson` | The model's exported declarations in decompressed form. |
| `model.zlib` | The same declarations as published, if the model isn't part of the installation. |
| `model.cbor`, `part-00.zlib`, … | The list of the parts and the parts themselves, if the model has [several parts](ipfs.md#models-in-several-parts). |

Ethotype checks that the expression and model produce the recorded CID, compares the descriptor byte for byte and validates the export. It never runs code from the saved directory or trusts the text preview as evidence.

The copy contains the rule. Checking a specific contract also requires its bytecode and proof data, plus access to any required chain observations. See the [right-to-exit walkthrough](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md) for what the rule covers and the [offline quickstart](../examples/quickstart/) for an example with supplied proofs.

## Export a single file

For scripts, select a format explicitly and redirect the output to a new file. These examples use the local copy above. The shell can overwrite an existing file when you use `>`.

```sh
ethotype fetch --raw right-to-exit > ../exit.cbor
ethotype fetch --predicate right-to-exit > ../exit.expr
ethotype fetch --definitions right-to-exit > ../exit.ndjson
```

The 99-byte `exit.cbor` descriptor contains two links. Keep the whole directory to reopen the property offline.
