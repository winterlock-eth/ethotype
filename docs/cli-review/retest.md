# PCC CLI retest, 21 December 2026

_Record of the preview, when the command was still called `pcc`._

**Zero severe blockers across eight independent agent sessions after the initial fixes.** Two rounds covered discovery, inspection, saving, checking and authoring. Two further testers reviewed the last changes to the exit explanation and JSON output.

We repeated the [initial review](README.md) with fresh agents. Each started with a role, a goal, a scratch directory and the installed command. They could consult end-user documentation. A severe blocker meant an unachievable core task, lost data or an answer that materially misrepresented what the checker established.

## First retest

Three testers reported **zero severe blockers**. They started on PCC preview `e005dd44b3db` with Lean 4.36.0.

| Tester | What they established | What changed after feedback |
| --- | --- | --- |
| Newcomer | Explained the 48-hour implementation switch. Moved the saved rule, disabled networking, reopened it and compared three exports byte for byte. | The statement now tells readers to supply runtime bytecode and explains how proofs are found. Help distinguishes a local short name from a live domain lookup. |
| Solidity developer new to Lean | Checked the [example Safe](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/examples/safe) at Ethereum block `0x19720ae`. Proved a custom limit of fewer than 11 bytes for `0x602a60005260206000f3` and replayed the evidence. | Build progress now identifies compilation, export and independent checking. Full installations show the proof walkthrough path in help. |
| Lean reviewer | Inspected all three exit obligations, explored the installed model with `pcc env lean` and reproduced the published CID from source. | The [inspection guide](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/docs/lean-env.md#reproduce-the-property-id-from-source) links straight to the source and build commands. |

A separate review found that an empty shell variable passed to `--proof` could trigger automatic discovery. PCC now rejects that argument before lookup. A regression test covers it.

## Second retest

Three new testers started with preview `fe1d20c73f37`.

- The reader found all three rules and reopened a moved copy offline. They needed the [exit walkthrough](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/docs/exit.md) to understand the storage write, possible second call and transaction inclusion assumption. Those points are now in the CLI guide for this property.
- The integration tester obtained PASS at Ethereum block 26681543 and FAIL at 26681546 by changing the last digit of the expected implementation. They confirmed the runtime, slot and block hashes against the same RPC provider. The missing input produced UNKNOWN with exit code 2 but lacked context. The CLI now keeps the property CID and target when a resolved check encounters an error.
- The Lean author renamed a rule and recovered from an export error using the authoring guide. The template and [local walkthrough](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/docs/local-proofs.md) now explain that the filename and exported definition must agree. Their custom rule required a runtime of two to four bytes. They produced a 425-byte certificate for `0x600000`.

With networking disabled, the author exported the unpublished rule and checked it from a separate directory containing only the fetched rule, runtime files and evidence. The original bytes returned PASS (0). Both `0x600100` and `0x00` returned UNKNOWN (2) with the original certificate. One still met the size limit and one did not. The original evidence established neither conclusion for the changed bytes.

## Final checks

The final CLI was `PCC preview f0c7520cddbf`, Lean 4.36.0. Two additional cold visits focused on reading the revised explanation and consuming JSON. The reader described the limit on contract delay and the conditions for updating slot 1, reopened the rule with networking disabled and inspected `Exit.ExitWithin`. The online and offline renderings matched exactly.

The final integration tester parsed one JSON object per check of the [example Safe](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/examples/safe/README.md#check-the-live-account). The documented expectation passed at block `0x19720d8`. Changing the last digit to `b` gave a checked refutation at `0x19720dc`. Omitting the input gave UNKNOWN with a reason, target and property. The three exit codes were 0, 1 and 2.

The four README runtime examples also passed their live catalog checks. The command returned PASS for PhoneFirst and ImmediateExit and FAIL for Backdoor and VendorVeto. The proof CIDs and runtime digests matched across the last two previews.

The distribution suite passed all 90 tests. Two installer tests passed using a stand-in for Elan. Reproduce from the checkout with

```sh
python3 -B -m unittest discover -s distribution
python3 -B -m unittest integration.test_install
```

## Reproduce the offline check

From the repository root with PCC installed and the [catalog](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/docs/catalogs.md#winterlock-snapshot) available, run

```sh
repo=$PWD
work=$(mktemp -d)
pcc fetch winterlock.app/right-to-exit --out "$work/review"
cd "$work/review"
pcc id right-to-exit
```

The reviewed property was `bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4`. Compare it before continuing. These steps can run disconnected, with the pinned Lean toolchain installed.

```sh
pcc show right-to-exit > rendered.txt
cmp statement.txt rendered.txt
pcc check right-to-exit --runtime "$repo/demo/runtime/ImmediateExit.hex" \
  --proof "$repo/examples/quickstart/ImmediateExit.zlib" --json
```

The expected result is PASS. The example checkout supplies both runtime and evidence. The [saved directory](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/docs/saving.md) supplies the rule. The raw property block is 99 bytes, the expression is 194 bytes and the expanded definitions are 1,298,108 bytes.

## Remaining limits

These are simulated user sessions on a shared Linux host with a preinstalled toolchain. Some Lean operations took tens of seconds under load. The public catalog used an existing Kubo node and a DNSSEC-capable resolver. The Safe checks relied on the RPC provider's account and block data. These sessions did not test a new public release or a second physical host.

Short English guides are installed for three exact property IDs. Read the [exit example](https://github.com/johba37/proof-carrying-contracts/blob/ac037c0/docs/exit.md) for all assumptions. JSON output covers a single target and property. Early errors before resolution may have only a reason and verdict. Local proof files support a single runtime. Linked proofs use IPFS discovery.
