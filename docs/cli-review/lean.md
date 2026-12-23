# A Lean researcher's first PCC session

_Record of the preview, when the command was still called `pcc`._

I wanted to know what the advertised 48-hour exit guarantee actually quantifies over, match a local Lean term to the catalog, and write my own small condition. I used the installed CLI in a fresh directory over real terminals with the supplied preview IPFS and DNS settings. I did no publishing. I began with help and then consulted README.md, AUTHORING.md, EXIT.md, ASSUMPTIONS.md and the public wallet-rules example. Timings reflect overlapping jobs on a busy machine.

## Finding and reading the claim

I expected to find a catalog, a name to copy, and a Lean proposition I could unfold. These commands are normalized across the terminals.

```sh
pcc --help
pcc list winterlock.app
prop=winterlock.app/right-to-exit
pcc show "$prop"
pcc fetch --predicate "$prop" >predicate
wc -c predicate
head -c 1000 predicate
property=bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4
pcc fetch --definitions "$property" > model.ndjson
wc -lc model.ndjson
head -c 360 model.ndjson
grep -F 'Exit.Policy' model.ndjson | cut -c1-220 | head
```

Help was enough. Three copyable names appeared. Show printed the selected catalog and property CIDs, a loading line and then a genuinely useful one-step unfolding.

```lean
fun (code : Demo.Code) => Exit.Policy code 172800#256
fun (code : Demo.Code) =>
  Exit.ExitWithin code 172800#256 ∧ Exit.NoOutsiderWrites code ∧ Exit.PreservesTime code
```

That conjunction surprised me. The README pitch and example comment foreground the time bound, while two further obligations matter to a successful proof. EXIT.md describes owner calls and starting states in prose. I still wanted to see the actual binders, quantifier order and side conditions. Fetch delivered exactly the advertised tables, a 194-byte predicate-v1 file and 24,108 lines of lean4export NDJSON (1,298,108 bytes, Lean 4.36.0). Even grepping for Exit.Policy produced no matches. Neither file is directly suitable for #print. This is a review gap for a CLI user. EXIT.md does link to model source in the checkout.

## Checking a particular runtime

I expected PASS for the README's ImmediateExit example and tried the fixed property CID to avoid another domain lookup.

```sh
root="$HOME/proof-carrying-contracts"
time pcc check "$property" --runtime "$root/demo/runtime/ImmediateExit.hex"
echo $?
```

My first attempt passed an empty property because I lost a shell variable when starting a new shell. PCC said UNKNOWN with a useful expected-format message and returned 2. Restoring the variable produced PASS in 32.65 s, code 0, proof bafkreifvesw3t73hdm4tkrx4todjnmqi46qcujxhcv3bqa7okziqgqwb5m and a runtime digest. That replicates the CLI verdict. I did not independently verify the proof or test the adequacy of the EVM model.

## Writing my own requirement

I expected a small starter project and a way to use regular Lean commands for feedback.

```sh
mkdir author && cd author
pcc init
ls -a
cat pcc.toml SizeLimit.lean
lean SizeLimit.lean
sed -i 's/code.size < 512/0 < code.size ∧ code.size ≤ 256/' SizeLimit.lean
time pcc build
pcc id size-limit
pcc show size-limit
lean +leanprover/lean4:v4.36.0 SizeLimit.lean
printf '0x00\n' > one.hex
time pcc check size-limit --runtime one.hex
echo $?
```

Init created just the two documented files and suggested the next command. My condition of one through 256 bytes built correctly and printed in ordinary Lean notation. The build took 57.99 s with no interim output. The property CID matched pcc id (bafyreifgdkqrlo2afv3ifi37nzfv6qq7h7prwem74ngwpiyser4cxnwml4). The distinct final bare CID is the catalog per AUTHORING.md. Plain lean reported no default toolchain in this environment. Selecting the pinned version explicitly got past that but could not find Bytecode. PCC resolved it successfully. I did not test a graphical editor.

For the one-byte runtime I expected UNKNOWN absent a proof. After 65 seconds without output I interrupted the check. Ctrl-C printed a long Python traceback ending in KeyboardInterrupt. No verdict was observed. I would prefer a brief cancellation message and a progress line explaining what the checker is waiting for.

## Matching the original claim

I expected a byte-for-byte match of the property CID even with a one-entry catalog. I also tried to inspect the reviewed model via Lean's own pretty printer using a conventional path guess.

```sh
cd ..  # return to the original temporary directory
mkdir exit && cd exit
cp "$root/examples/wallet-rules/RightToExit.lean" .
printf '[properties]\nright-to-exit = "RightToExit.lean"\n' > pcc.toml
time pcc build
pcc id right-to-exit
printf 'import ExitModel\n#print Exit.Policy\n#print Exit.ExitWithin\n#print Exit.NoOutsiderWrites\n#print Exit.PreservesTime\n' > Review.lean
LEAN_PATH="$root/.lake/build/lib/lean" lean +leanprover/lean4:v4.36.0 Review.lean
```

The example produced exactly the live property CID in 68.44 s and the same displayed conjunction. The one-rule catalog naturally had its own CID. This is the strongest part of the experience. My guessed path failed with unknown module prefix ExitModel. I did not establish that no other path works.

## Ranked improvements

1. Allow targeted unfolding of model names in the checked environment. A command like `pcc show PROPERTY --print Exit.ExitWithin` would get a researcher from CID to the quantified statement without decoding an indexed table. Keep the existing short first unfolding. Document the two additional conjuncts alongside the 48-hour pitch.
2. Provide a pinned Lean environment for local authoring, e.g. `pcc env lean Review.lean`, plus an editor setup recipe. Include a short example with #print and #check, and a way to type-check a local certificate against a runtime without publishing. I saw no such command in help.
3. Put phase updates on stderr for interactive builds and checks. The silent wait was long enough for me to open another terminal and check whether files had appeared. These timings do not establish normal performance. Distinguish the catalog CID from the property CID in interactive build output while preserving scriptable stdout.
4. Add a short rebuild-and-compare exercise to the README using the wallet-rules file, the listing and pcc id. This turned a prose example into a precise check I could reproduce even with a different catalog.
