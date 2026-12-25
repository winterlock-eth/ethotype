# Does this Safe proxy point to the implementation my wallet expects?

Try the [Lido Lend Operational Committee Safe](https://docs.lido.fi/lend/deployed-contracts/)
with the [canonical Safe 1.4.1 singleton](https://github.com/safe-global/safe-deployments/blob/5c2f9957939ee27ab55d179474c55ec4411a99d6/src/assets/v1.4.1/safe.json).
The wallet chooses the expected address independently of what it reads from the account.

## Check the live account

Run from the repository root. Ethotype discovers the proof over HTTPS by default. The catalog of the
publisher says where the proofs are, so read it once.

```sh
ethotype list winterlock.app
account=0x4f29aA4c299e17176b48c41D67ee97aE673d29bC
implementation=0x41675C099F32341bf84BFc5382aF534df5C7461a
property=bafyreignlfvc44wskllxtprxwk2qibwmz5nmu4jpmmeeo6u7heck4cklay
ethotype check "$property" "$account" --input implementation="$implementation"
```

[The property](SafeImplementation.lean) requires chain ID 1, all 171 bytes of the
released SafeProxy runtime, and a nonzero expected address equal to the low 160 bits
of slot 0. [SafeProxy reads that field before delegation](https://github.com/safe-global/safe-smart-account/blob/v1.4.1/contracts/proxies/SafeProxy.sol#L32-L42).
[The proof](Proof.lean) establishes that the check implements this rule for every
combination of inputs. A pass depends on the RPC observations and covers proxy
configuration only. It says nothing about owners, modules or singleton behavior.

## Reproduce the proof locally

With curl and jq, run from the repository root.

```sh
tmp=$(mktemp -d)
curl -fsSL 'https://unpkg.com/@safe-global/safe-contracts@1.4.1/build/artifacts/contracts/proxies/SafeProxy.sol/SafeProxy.json' \
  | jq -r '.deployedBytecode' > "$tmp/runtime.hex"
ethotype lean-export --author examples/safe/SafeImplementation.lean "$tmp/safe.expr" chainid storage:0 wallet:implementation
ethotype lean-export "$tmp/safe.expr" "$tmp/runtime.hex" examples/safe/Proof.lean "$tmp/safe.pcc"
singleton=373389394463453170563902478002223176709740906010
ethotype lean-check verify "$tmp/safe.expr" "$tmp/runtime.hex" "$tmp/safe.pcc" 1 "$singleton" "$singleton"
```

Expect `PASS` for this recorded Ethereum mainnet observation. At block 26,681,222
(`0xd0f8800517132a5f3256f53d893671fb94e4c6ec098a06609694be9b8712c8f5`),
slot 0 was `0x00000000000000000000000041675c099f32341bf84bfc5382af534df5c7461a`.
The proxy and singleton runtimes both matched the [1.4.1 release artifacts](https://www.npmjs.com/package/@safe-global/safe-contracts/v/1.4.1)
byte for byte at that block. The singleton code comparison was a separate cross-check.
