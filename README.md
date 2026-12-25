# Ethotype

**Check a rule about a smart contract's bytecode with a published proof, on your own machine.**

Pick a rule, such as "the owner can leave within 48 hours without the vendor". Point Ethotype at a contract. It finds a published proof for that exact bytecode and checks it on your machine with [Lean](https://lean-lang.org/). You don't need to trust the developer, the server that delivered the proof, or an allowlist.

## Install

You need [Node.js](https://nodejs.org/) 18 or later, on Linux or macOS. On Windows, use WSL.

```sh
npm install -g ethotype
```

The first check also installs the pinned version of Lean, once. That is a download of about 600 MB, and 1.2 GB on disk. [More about installation](docs/install.md)

## Check a contract

```sh
ethotype list winterlock.app
ethotype show winterlock.app/safe-implementation
ethotype check winterlock.app/safe-implementation 0x4f29aA4c299e17176b48c41D67ee97aE673d29bC \
  --input implementation=0x41675C099F32341bf84BFc5382aF534df5C7461a
```

The last command asks about one Safe account on Ethereum mainnet: does it run the implementation that you expect? The expected address goes in `--input`, here the released Safe 1.4.1. Ethotype reads the account from the chain, finds the proof and checks it. The answer is PASS while the account points at that implementation. [More about this example](examples/safe/README.md)

For a contract that is not on a chain, give a file with its runtime bytecode as hex in place of the address. Set `ETH_RPC_URL` to use your own node or another chain. Add `--json` for scripts.

| Verdict | Meaning | Exit code |
|---|---|---|
| PASS | The rule holds. This is proved. | 0 |
| FAIL | The rule does not hold. This is proved too. | 1 |
| UNKNOWN | No valid proof either way. Never treat this as a pass. | 2 |

If the command line is wrong, nothing is checked. A check of a file that does not exist, for example, says so and ends with 64. Only 0 means that the rule holds.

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
- [Work on Ethotype](CONTRIBUTING.md): build it and run its tests

## License

Ethotype is free software under the [GNU AGPL](LICENSE), version 3 or later. The exported models include definitions from Lean, which has [its own license](npm/licenses/lean.txt). The example Solidity contracts are CC0.
