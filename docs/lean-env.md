# Review the Lean statement

To read a definition behind a published rule, ask for it by its fully qualified name.

```sh
ethotype show winterlock.app/right-to-exit --print Exit.ExitWithin
```

The first expression applies `Exit.Policy` with a 172,800-second budget. Its unfolding shows three obligations. The requested definition then shows the quantifiers over states, destinations, calls and times. To review the remaining obligations against the **same property**, copy the property CID from the output and use it in both commands. For the [Winterlock snapshot](catalogs.md#winterlock-snapshot), run

```sh
property=bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4
ethotype show "$property" --print Exit.NoOutsiderWrites
ethotype show "$property" --print Exit.PreservesTime
```

`show` checks the predicate before displaying it. The name selects a definition from the model of that predicate. You can also inspect a helper such as `Demo.Code.read`. A successful lookup means the name is available in the model. The predicate may use only some of the available definitions. For bytecode-only predicates, only definitions from `Bytecode` are available.

## Reproduce the property ID from source

The [right-to-exit source](../examples/wallet-rules/RightToExit.lean) is in the [wallet-rules example](../examples/wallet-rules/). A fetched property contains the exported expression and definitions. To compare the author's Lean source with that export, review the example files first. Then run these commands from the repository root with the pinned toolchain installed.

```sh
(
  cd examples/wallet-rules &&
  ethotype build &&
  ethotype id right-to-exit
)
```

Compare the last line to the property CID above. A match identifies the same exported rule. Checking a specific runtime also requires [proof evidence](local-proofs.md).

## Run a trusted file offline

**Lean files can execute code.** Use this command only on files you trust. To explore the installed model, save the following as `Review.lean`.

```lean
import ExitModel

#print Exit.ExitWithin
#check Demo.Code.read
example : (Demo.Code.mk 1 0).size = 1 := rfl
```

Run it from the directory containing the file.

```sh
ethotype env lean Review.lean
```

Ethotype checks the model sources and toolchain pin, prepares the installed modules in a temporary directory, then runs Lean with that module path. Your default toolchain and editor configuration stay unchanged. The command ends with 0 if Lean accepts the file and with 2 if it reports an error, never with 1, which stands for FAIL. `ExitModel` imports `Bytecode`. A file that uses only `Demo.Code` can start with `import Bytecode`.

Ethotype can reuse compiled copies of its Lean modules in the user's private `~/.cache/ethotype-lean` directory. The cache key covers the installed sources and toolchain pin. Ethotype checks the file digests before reuse. This cache holds the installed modules and each [model in several parts and library that the kernel has checked](ipfs.md#checked-once-then-kept). Proofs and verdicts are checked on each run. Set `ETHOTYPE_NO_CACHE=1` to compile the modules afresh.

This command accepts one local Lean file. It supplies `Bytecode`, `ExitModel` and the [model of your project](authoring.md#bring-your-own-definitions), independently of any selected property or runtime. It does not generate `Target` or export a portable predicate. Use [`ethotype build`](authoring.md#create-and-review-a-project-offline) to check whether a property can be exported and to compute its CID.
