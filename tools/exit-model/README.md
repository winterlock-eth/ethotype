# Rebuild the Lean model definitions

The bytecode and exit models have independent exports. Each contains the declarations reachable from one Lean definition, including the inductive blocks those declarations use.

| Model | Root | Declarations | Compressed blocks |
| --- | --- | ---: | ---: |
| [Bytecode](../../src/ethotype/lean/Bytecode.lean) | `Demo.Code.boundary` | 279 | 54,761 B |
| [Exit](../../src/ethotype/lean/ExitModel.lean) | `Exit.Policy` | 694 | 188,641 B + 6,576 B |

The bytecode root reaches `Demo.Code`, its constructor, both fields and `Demo.Code.read`. The check rejects an export missing any of these or containing an `Exit.*` declaration. The exit export starts with the dependencies of `Exit.run` and appends the remaining policy definitions. Its blocks retain their original CIDs. The two exports overlap in mathematical content and are compressed separately.

The exports include definitions from Lean 4.36.0. See the [Lean license](../../src/ethotype/notices/Lean-LICENSE) and [upstream notices](../../src/ethotype/notices/Lean-LICENSES).

## Check a release

From the repository root on Linux, use Bash, Git, tar, a C toolchain, elan with the version in `lean-toolchain`, rustup with Rust 1.100.1 and Python 3.11+ with zlib. The release blocks use zlib 1.3 at level 9.

```sh
git clone https://github.com/stubbi/qed.git ../qed
QED_ROOT=../qed tools/exit-model/check
```

The check extracts [pinned QED source](https://github.com/stubbi/qed/tree/b3356f9b69e5daa40ec388363d363b7d4ddf98d0) from the local Git object database and builds its Lean exporter and Rust reader in a temporary directory. Cargo uses the locked dependencies. With the toolchains and crates already cached, set `CARGO_NET_OFFLINE=true`.

1. Compile both modules and export each root independently. A change to the exit model cannot affect the bytecode traversal.
2. Use QED to find reachable declarations. Reindex each export, erase local binder names and compare each compressed chunk byte for byte with the files in `src/ethotype/lean/bytecode/` and `src/ethotype/lean/exit/`.
3. Decompress and reassemble each export. Require QED to recover the same declaration hashes and axiom sets as the original Lean export. The wallet verifies each runtime proof separately.

For an intentional update, review the Lean edits, then run the same command with `--write`. This replaces each model's blocks after its QED comparison. Review and update the block bindings in `src/ethotype/models.py` and source digests in `src/ethotype/identity.py`, rerun the check and exercise the wallet before publishing.
