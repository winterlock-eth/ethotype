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
- [Right to exit](https://github.com/johba37/proof-carrying-contracts/blob/main/docs/exit.md) compares three controllers against two deadlines.

## The idea, without the CLI

The [proof-carrying contracts](https://github.com/johba37/proof-carrying-contracts) repository explains the concept with contracts you can check using only Lean. Start with [who can approve a payment](https://github.com/johba37/proof-carrying-contracts/blob/main/docs/payments.md).
