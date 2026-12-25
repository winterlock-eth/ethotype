# More examples

[Back to Ethotype](../README.md)

From the repository root, run `./tools/examples --help` for the full list. Try the [offline quickstart](../examples/quickstart/) with `./tools/examples quickstart`. Run `tools/test` for the test suites.

## Wallet checks

- [Recovery](../examples/recovery/) checks CREATE2 predictions and storage proofs against signed transfers on Anvil.
- [StrictExit](../examples/strict-exit/) supplies its own proof to an unchanged wallet.
- [Owner checks](../examples/owner-check/) reuse a proof when the owner changes in storage.
- [Composition](../examples/composition/) checks 100 proxies with the same pair of runtimes.
- [Shared proofs](../examples/graph/) reuse an intermediate result across two branches of a proof.
- [Lean Account](../examples/lean-account/) checks the proxy, expected bootloader, verifier and signer.
- [Right to exit](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/exit.md) compares three controllers against two deadlines.

## Rules on a full model of the EVM

[Four rules about contracts](../examples/full-model/) are stated and proved in Lean on a complete model of the EVM. A token's `transfer` starts no call, and it moves exactly the amount and changes nothing else, both for WETH9 and for DAI. Only the pool manager can make a callback of a Uniswap v4 hook succeed, for WETHHook. Every successful call with calldata to a single-signer account carries a signature of its signer. The rules, the model and the proofs are published over IPFS in formats that no release reads yet. A build of the branch [full-model](https://github.com/winterlock-eth/ethotype/tree/full-model) checks them with the ordinary command, and version 0.2.2 answers UNKNOWN.

## The idea, without the CLI

The [proof-carrying contracts](https://github.com/johba37/proof-carrying-contracts) repository explains the concept with contracts you can check using only Lean. Start with [who can approve a payment](https://github.com/johba37/proof-carrying-contracts/blob/35af92bce5e5a226d4bce829ecc0ef620926923a/docs/payments.md).
