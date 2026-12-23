# A Solidity developer trying PCC for the first time

_Record of the preview, when the command was still called `pcc`._

I know Ethereum, command-line tools and IPFS. I have never written Lean. Coming in with just “pcc” and “winterlock.app,” I expected to find a rule, give it an address or Foundry artifact, and get an answer I could explain in a code review. I was unsure whether PCC would search for existing evidence or compute an answer for new bytes.

I could check a live Safe and explain the result with help from the example README. I found the commands to supply evidence. I would still need help to prove a new implementation, and for one of the published rules even a correct recompile could fall outside its model.

## What I tried

I used the installed pcc in a fresh temporary directory on a TTY, with the supplied Kubo, DNS and Ethereum RPC configuration. No setup, publishing, project writes or transactions. Commands below use these abbreviations.

```sh
docs="$HOME/proof-carrying-contracts"
rule=winterlock.app/safe-implementation
account=0x4f29aA4c299e17176b48c41D67ee97aE673d29bC
expected=0x41675C099F32341bf84BFc5382aF534df5C7461a
proof=bafkreicdkfe473xt3tx3frs6em5rgirghr736gxz64gdiyr7eesqlm2r5i
restore=winterlock.app/restore-both-keys
```

- `pcc --help` led directly to `pcc list winterlock.app`. I got three copyable names, their CIDs and catalog `bafkreifpo3nhnatix5tr2fu377wr3qdxdg7hx7xvtjnevkisxb6vo5nodu`. The JSON listing maps short names to CIDs. Neither view tells me which rules apply to my contract or what inputs to gather.
- `pcc show "$rule"` gave me a 171-byte constant twice in decimal, then `a = 1 ∧ a_2 ≠ 0 ∧ a_1 % 2 ^ 160 = a_2`. I mapped these variables by position using the Arguments line at the bottom. I got the account and independent expected value from README.md and examples/safe/README.md. I couldn't identify the proxy release from the expression alone.
- `pcc show winterlock.app/right-to-exit` usefully unfolded the three obligations, though I needed the README to interpret `172800#256`. `pcc show "$restore"` gave a long decision tree with anonymous Booleans and large integers. The example README supplied the flag names and the important restriction to two layouts.
- `pcc check --help` showed the flags. `pcc check "$rule" "$account"` returned 2 in 0.6 s with actionable `UNKNOWN Expected --input implementation=VALUE (unsigned 256-bit integer)`.
- `pcc check "$rule" "$account" --input implementation="$expected"` returned PASS (0) in 24 s, with the proof above, block 0x197205b, block hash `0xb5f2d0c5072e8522b02310eb9218c4bc8e9ad8ad09d7ddd25d56d25538acd80f` and runtime SHA-256 `a8a0fbd3cdf49e751346664e01b529a58322a814cf8df8d85deb20e63bd6415e`.
- `pcc check "$rule" "$account" --input implementation=0x1 --proof "$proof"` returned FAIL (1) in 22 s with the same proof and runtime digest at block 0x197205e. This was a fresh observation, so it wasn't a controlled replay of the same block.
- `pcc check "$restore" --runtime "$docs/demo/runtime/Backdoor.hex"` returned FAIL (1) in 25 s with a proof CID and runtime digest. The example README explained that the administrator alone can approve. The terminal gave me no witness.
- Substituting `ImmediateExit.hex` as an unrelated runtime yielded `UNKNOWN Error: timed out` (2) in 12 s. I couldn't tell which stage timed out, whether any providers responded or whether to retry. This does not establish that evidence was absent.
- `pcc publish proof --help` showed required Lean source and optional premises. `pcc --version` reported a missing command (2), so I couldn't readily record the checker version.

Some checks overlapped while I read docs. Treat timings as observations from this environment.

One more control used the unrelated ImmediateExit runtime and `--proof bafkreidcfswqj7qfp5qr7gqigrz6hxpsklvvidmflzui5t3g6pooao3jc4` from the Backdoor result. I got `UNKNOWN source=runtime no valid proof found` (2) in 23 s. I knew I had supplied the wrong evidence. The message didn't distinguish that case from an unsuccessful search.

## What I'd tell a colleague

At Ethereum block 0x197205b, using our configured RPC, the Lido example account above matched the exact Safe proxy bytes required by property `bafyreignlfvc44wskllxtprxwk2qibwmz5nmu4jpmmeeo6u7heck4cklay`. The low 160 bits of slot 0 equaled the nonzero Safe 1.4.1 singleton address we supplied. That's a statement about proxy configuration at one block. It leaves owners, modules, singleton behavior and subsequent changes unexamined. Keep the command alongside the verdict because the result line omits the account and wallet input. The reusable proof checks an evaluator for all inputs, which explains how it can support either verdict.

## Where I got stuck on my own contract

This is my understanding from AUTHORING.md, IPFS.md and the Safe, restore and StrictExit examples. I didn't build or publish evidence.

1. Choose the exact property CID. Check applicability first. For restore, the model returns `none` outside two layouts while the predicate requires `some (phone && laptop)`. I infer even a behaviorally identical build with different bytes could be refutable solely because the model doesn't recognize it. A FAIL here needs interpretation before alleging an admin bypass.
2. Use `forge inspect MyContract deployedBytecode > runtime.hex` as in StrictExit and compare to actual deployed bytes when applicable. I'd check compiler settings, metadata, linked libraries and immutables. It took a detour through an example to find the Foundry extraction command.
3. For a code-only rule write a trusted Lean file importing Target with theorem `certificate : Target.property Target.runtime` or its negation. For scalar inputs define `evaluate` and prove equivalence for all input values. The tiny restore and Safe files made this concrete. I still don't know how to inspect the generated Target in my editor or diagnose a failing tactic on a novel runtime.
4. StrictExit documents local checking via checkout-relative portable/export and portable/pcc verify. I found no equivalent in installed pcc help for checking my proof before publication. On a dedicated publisher the documented step is `pcc publish proof "$property_cid" runtime.hex --lean Proof.lean`. Then check via discovery or a proof CID.

## Ranked changes

1. **Make applicability obvious before checking.** Include a short scope note, required inputs, model limits and a copyable invocation in show. Connect variable names with sources and give byte constants in hex or by digest. Clearly distinguish explanatory text from the checked expression.
2. **Make results shareable and failures diagnosable.** Offer a structured record with property, subject, expected and observed public inputs, block, digest, proof and tool version. Include a witness when available. Mark phases during long silent waits and identify the failed step, direct-proof mismatch or provider timeout with a next action where known.
3. **Give Solidity developers a path separate from authoring a rule.** Link from help and the README to one Foundry walkthrough from exact runtime through local evidence checking to optional publication. Include a generated Target, proof skeleton and an example compiler mismatch. A verify-only command in installed pcc would remove my biggest iteration hurdle.

Keep the copyable domain names, clear three-way exit codes, exact block and proof identifiers, specific missing-input message, and short paired positive and negative examples. They let me complete a real check without learning Lean first.
