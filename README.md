# Ethotype

**Check what a smart contract can do, from its bytecode, with a proof anyone can verify.**

Pick a rule, such as "the owner can leave within 48 hours without the vendor". Point Ethotype at a contract. It finds a published proof for that exact bytecode and checks it on your machine with [Lean](https://lean-lang.org/). You don't need to trust the developer, the server that delivered the proof, or an allowlist.

## Install

You need Linux, [uv](https://docs.astral.sh/uv/getting-started/installation/) and [Elan](https://lean-lang.org/install/), the Lean version manager. Looking up rules by domain name also needs BIND's `delv`.

```sh
uv tool install git+https://github.com/winterlock-eth/ethotype
ethotype setup
```

`setup` installs the pinned Lean toolchain once. [More about installation](docs/install.md)

## Check a contract

```sh
ethotype list winterlock.app
ethotype show winterlock.app/right-to-exit
ethotype check winterlock.app/right-to-exit --runtime wallet.hex
```

If the lookup reports no validated DNS response, your resolver drops DNSSEC signatures. Ubuntu's default does this. Choose another one, for example `export ETHOTYPE_DNS_SERVER=1.1.1.1`.

To check a deployed contract, set `ETH_RPC_URL` and give its address instead of `--runtime`. Add `--json` for scripts.

| Verdict | Meaning | Exit code |
|---|---|---|
| PASS | The rule holds. This is proved. | 0 |
| FAIL | The rule does not hold. This is proved too. | 1 |
| UNKNOWN | No valid proof either way. Never treat this as a pass. | 2 |

A PASS covers that rule, for those bytes, in the installed model of the EVM. [What you still have to trust](docs/assumptions.md)

## Prove your own contract

Write a rule and prove it offline, in an empty directory. Nothing is published.

```sh
ethotype init
ethotype build
echo 0x00 > runtime.hex
ethotype prove size-limit runtime.hex --init Proof.lean
ethotype prove size-limit runtime.hex --lean Proof.lean
ethotype check size-limit --runtime runtime.hex --proof runtime.pcc
```

Then [write a proof for a real contract](docs/local-proofs.md), [define your own rule](docs/authoring.md) or [publish the certificate](docs/ipfs.md) so that every wallet can check it.

## Learn more

- [Documentation](docs/README.md) and [worked examples](docs/examples.md)
- [Proof-carrying contracts](https://github.com/johba37/proof-carrying-contracts), the idea behind this tool

## Work on Ethotype

```sh
uv run ethotype --version
tools/test            # unit, Lean and contract tests, in parallel
tools/test --flows    # also private IPFS and Anvil runs
```

`src/ethotype/lean` holds the checker and its models. Published property IDs depend on those models, so a changed byte there makes the checker refuse to run.

## License

Ethotype is free software under the [GNU AGPL](LICENSE), version 3 or later. The exported models include definitions from Lean, which has [its own license](src/ethotype/notices/Lean-LICENSE). The example Solidity contracts are CC0.
