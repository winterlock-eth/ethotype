# Can this contract ever run foreign code as its own?

A proxy hands its calls to another contract. Whoever controls the pointer controls the
proxy's storage and balance. [This rule](OwnCodeOnly.lean) passes only for contracts
without the instructions for that, DELEGATECALL and CALLCODE. It also refuses accounts
that delegate with EIP-7702. It covers all bytecode, not a list of known contracts.

The rule needs a list of all instructions, which the installed definitions don't offer.
So it brings [its own](Opcodes.lean), and [ethotype.toml](ethotype.toml) names that file as
the `model`. The definitions are published with the rule and are part of its CID. A wallet
needs no update to check it.

```sh
cd examples/own-model
ethotype build
ethotype show own-code-only --print Opcodes.length
echo 60f400 > runtime.hex                             # PUSH1 f4, STOP. Here f4 is data.
ethotype prove own-code-only runtime.hex --lean Proof.lean
ethotype check own-code-only --runtime runtime.hex --proof runtime.pcc
```

Expect **PASS**. With `60006000600060006000600af4` in `runtime.hex`, put `¬` before
`Target.property` in the proof and expect **FAIL**.

The rule is strict. Compilers append data to the code, and the rule reads that data as
instructions too, because a jump could lead there. So FAIL does not prove that a foreign
call can happen. [This proof](Proof.lean) lets Lean compute the answer. That works for
contracts up to roughly 4,000 instructions. Larger ones need a proof in steps.
