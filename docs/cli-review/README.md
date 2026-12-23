# First use of PCC

_Record of the preview, when the command was still called `pcc`._

This page records the initial review. See the [retest](retest.md) for what changed and which workflows the revised CLI passed.

**All three reviewers found a property. They needed the guides to interpret what they saw.** The next iteration should make one rule understandable, checkable and easy to keep from a terminal.

Three independent agent walkthroughs used the installed CLI in fresh directories on 21 December 2026. The tested tree was `f95be318`. Each agent started with a role, a goal, a working IPFS node and DNS resolver, and no prior conversation. The Solidity role also had an Ethereum RPC endpoint. The agents consulted the public docs and examples after trying the CLI. These are simulated first visits on one host. Installation and public publishing were outside this test. Timings are single observations during overlapping work.

| Walkthrough | What worked | Where the terminal fell short |
| --- | --- | --- |
| [Newcomer without Lean or IPFS experience](firstvisit.md) | Found all three properties, saved a short name and exported files. | Couldn't tell whether exit meant withdrawing funds or changing implementations. Had to inspect the directory to see what `add` did. |
| [Solidity developer new to Lean](solidity.md) | Checked a live Safe and got a refutation with a different expected implementation. | Mapped anonymous variables to inputs by position. FAIL named a proof but gave no reason. A timeout gave no indication of which step failed. |
| [Lean researcher](lean.md) | Rebuilt the exact published exit CID in a different catalog, reproduced a PASS and built a modified size rule. | Wanted to inspect quantifiers beneath `ExitWithin`. The downloaded tables were unsuitable for `#print`, and standalone Lean couldn't import the generated project's model. |

Two observations affect how safely someone can interpret a verdict.

- The same Safe proof supported PASS and FAIL with different expected implementations, observed at different blocks. The result line omitted the account and expected value. Include those inputs when sharing a verdict.
- The restore model recognizes two bytecode layouts. For any other layout its interpreter returns `none`, while the rule requires `some`. A proof of failure by itself would not tell a reviewer whether an administrator could act alone. This is a consequence of the [property definition](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/examples/restore/RequireBoth.lean). The walkthrough only observed a timeout on unrelated bytecode.

## Recommended order

1. **Start with the question.** Put browsing and checking first in help. For a property, show the actor, action, scope, units, required inputs and an example invocation before long IDs and literals. Label any publisher explanation separately from the checked expression. A reader should be able to say exactly what a PASS covers.
2. **Make saving deliberate.** A listing should keep giving copyable full names. Have `add` confirm the short name, pinned property CID and path to `pcc.toml`. A saved CID still requires access to the data. A user asking for a copy should get a directory with a readable statement and the data needed to inspect it. Keep raw block access for scripts. Only promise offline reuse once it works on a fresh machine.
3. **Report what happened.** Check local arguments first. During a wait, show the current step on stderr. A local check went silent for 65 seconds and Ctrl-C printed a Python traceback. Return a short cancellation message instead. On completion, distinguish a missing input, a network failure, missing evidence and a verified refutation. Only show a counterexample when evidence supplies it. Keep exact CIDs and block data available for reproduction.
4. **Support deeper review.** Give the Lean reader a way to inspect referenced definitions and open an author project in the pinned toolchain. Bring local proof testing from the checkout tools into the installed CLI. A code review found that `check` discards the locally built term and requests it again over IPFS. Use the same CID-checked local term as `show` when available. Proof discovery remains a separate step. Label property and catalog IDs consistently, including after a build.

## A concrete target for the next walkthrough

The following illustrates the proposed content of `pcc show winterlock.app/right-to-exit`. The question and scope are explanatory text. The expression below them comes from the current checker.

```text
Can the owner switch implementations within 48 hours if the vendor disappears?
Scope   Modeled controller, same address. Also requires outsider calls to leave
        state unchanged and preserves the timestamp bound if it held before the call.
```

```lean
fun (code : Demo.Code) =>
  Exit.ExitWithin code 172800#256 ∧ Exit.NoOutsiderWrites code ∧ Exit.PreservesTime code
```

Ask a new reader to explain the rule, save the reviewed version, find its files, and tell a refutation from an inconclusive check without opening a guide. Ask the Lean reviewer to locate the exact time and call assumptions. Retest against a changed catalog so a prior choice cannot silently move.

## What changed before the walkthroughs

| Earlier experience | Behavior the reviewers tested |
| --- | --- |
| A domain listing printed `right-to-exit`. Copying it into `show` or `fetch` produced a missing-file error. | Human-readable listings print the full reference. Short names still require a local choice. JSON still maps short names to CIDs. |
| Two IDs printed, followed by a long pause in `show`. | A progress line precedes the Lean rendering. For `Exit.Policy` the display includes the typed expression and one level of expansion. |
| The message “Fetched 99 bytes” sounded as if a file had appeared. | Terminal output says “No file saved” and suggests redirection. The 99 bytes still represent only two links. |

## Additional command checks

I ran these separately from the role walkthroughs in an empty directory with a working node and resolver.

| Command after `pcc` | Observation |
| --- | --- |
| `list`, `id right-to-exit`, `outdated` | All three exposed a Python missing-file error for `pcc.toml`. |
| `id winterlock.app/right-to-exit` | Reported an invalid lowercase name. The command only reads local names. |
| `list winterlock.app --json` | Clean JSON on stdout and the catalog CID on stderr. A script must supply the namespace when using each key. |
| `update winterlock.app/right-to-exit` | Took 32 seconds to report that no local entry was tracked. This can be checked before accessing the network or running Lean. |
| `check winterlock.app/right-to-exit --runtime imaginary.hex` | Missing input produced UNKNOWN on stdout with exit code 2. Passing an unsupported `--json` flag also returned 2, with a usage error on stderr. A script cannot distinguish those outcomes by exit code alone. |

A separate private catalog test switched the published deadline from 48 hours to zero. The domain reflected the change and the saved name stayed on the reviewed version until an explicit update. Keep this behavior.
