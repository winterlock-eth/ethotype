# Ethotype

**Check what a smart contract can do, from its bytecode, with a proof anyone can verify.**

Pick a rule, such as "the owner can leave within 48 hours without the vendor". Point Ethotype at a contract. It finds a published proof for that exact bytecode and checks it on your machine with [Lean](https://lean-lang.org/). You don't need to trust the developer, the server that delivered the proof, or an allowlist.

## Install

You need [Node.js](https://nodejs.org/) 18 or later, on Linux or macOS.

```sh
npm install -g ethotype
```

The first check also installs the pinned version of Lean, once. That is a download of about 600 MB, and 1.2 GB on disk. [More about installation](https://github.com/winterlock-eth/ethotype/blob/main/docs/install.md)

## Check a contract

```sh
ethotype list winterlock.app
ethotype show winterlock.app/right-to-exit
ethotype check winterlock.app/right-to-exit wallet.hex
```

`wallet.hex` holds the runtime bytecode of the contract. For a contract on Ethereum, give its address instead. Set `ETH_RPC_URL` to use your own node or another chain. Add `--json` for scripts.

| Verdict | Meaning | Exit code |
|---|---|---|
| PASS | The rule holds. This is proved. | 0 |
| FAIL | The rule does not hold. This is proved too. | 1 |
| UNKNOWN | No valid proof either way. Never treat this as a pass. | 2 |

A PASS covers that rule, for those bytes, in the rule's own model of the EVM. [What you still have to trust](docs/assumptions.md)

## Prove your own contract

Write a rule and prove it offline, in an empty directory. Nothing is published.

```sh
ethotype init                               # creates a first rule, shorter than 512 bytes
echo 0x00 > contract.hex
ethotype prove size-limit contract.hex      # writes a first proof and checks it
ethotype check size-limit contract.hex      # PASS
```

Then [write a proof for a real contract](docs/local-proofs.md), [define your own rule](docs/authoring.md) or [publish the certificate](docs/ipfs.md) so that every wallet can check it.

## Learn more

- [Documentation](docs/README.md) and [worked examples](docs/examples.md)
- [Proof-carrying contracts](https://github.com/johba37/proof-carrying-contracts), the idea behind this tool

## Work on Ethotype

You need [Rust](https://rustup.rs/) and a C compiler. The tests and tools also use Python 3.11 or later.

```sh
cargo build --release    # the program, at target/release/ethotype
tools/test               # unit, Lean and contract tests, in parallel
tools/test --flows       # also private IPFS and Anvil runs
tools/npm build          # the program for this machine as npm ships it
tools/npm pack           # the npm packages, into dist/npm
tools/npm trial          # install them from there into an empty home and check a contract
```

`src` holds the program. `lean` holds the checker and its models, which the program contains. Published property IDs depend on `Bytecode.lean` and `ExitModel.lean`, so a changed byte there makes the program refuse to run.

## License

Ethotype is free software under the [GNU AGPL](LICENSE), version 3 or later. The exported models include definitions from Lean, which has [its own license](npm/licenses/lean.txt). The example Solidity contracts are CC0.
