# Work on Ethotype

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
