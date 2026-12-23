# Install Ethotype

With [Node.js](https://nodejs.org/) 18 or later, run

```sh
npm install -g ethotype
ethotype setup
ethotype --version
```

The npm package has no third-party npm dependencies and runs no install scripts. It brings its own Python, reduced to the modules Ethotype uses, inside the package folder. `ethotype setup` downloads the official Lean release, compares it with a checksum that is part of Ethotype, and unpacks it in `~/.elan/toolchains`, where [Elan](https://github.com/leanprover/elan) can use it too. Then it compiles the models that every check uses and adds the manual page. The toolchain is a download of about 600 MB and takes 3 GB on disk, 4 GB while unpacking. It is safe to run `setup` again, and you should after an upgrade. No other command downloads a toolchain.

For the offline reference, run `man ethotype`. For a local proof from an empty directory, run `ethotype help tutorial`.

To remove everything, run `npm uninstall -g ethotype` and delete `~/.cache/ethotype`, `~/.cache/ethotype-lean` and the toolchain in `~/.elan/toolchains`.

## Without Node.js

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) and [Elan](https://lean-lang.org/install/), then run

```sh
uv tool install git+https://github.com/winterlock-eth/ethotype
ethotype setup
```

This needs Python 3.11 or later and has no Python dependencies. With Python 3.14, Elan is not needed. `pipx install` works the same way.

## Supported systems

Linux with glibc on x64 and arm64, and macOS on Intel and Apple silicon. Lean does not run on Alpine Linux. On Windows, use WSL.

## Moving from `pcc`

| Before | Now |
|---|---|
| `pcc` | `ethotype` |
| `pcc.toml` | `ethotype.toml`. Rename the file. Saved rules keep working offline. |
| `PCC_INDEXES` and other `PCC_` settings | `ETHOTYPE_INDEXES` and so on. The old names still work. |

Property IDs, certificates, proof indexes, `.pcc` files and DNS records at `_dnslink.pcc.<domain>` are unchanged. `pcc` in published data is the name of the format.

## Online checks

Ethotype reads public catalogs, properties and certificates through HTTPS gateways by default. You can inspect a rule, save it, prove it locally and verify a certificate without installing IPFS. Ethotype checks each block against its content identifier before use.

For a domain name such as `winterlock.app`, Ethotype asks DNS which rules the domain publishes. It asks your own resolver first. Many routers and Ubuntu's default setup drop the DNSSEC signatures it needs, so it then asks 1.1.1.1 and says so. The signature is always checked on your machine, by BIND's `delv` if you have a working one and otherwise by [a small validator](../src/ethotype/dnssec.py) that is part of Ethotype. The `delv` that comes with macOS cannot check signatures. The public resolver sees which domain you looked up. To avoid that, set `ETHOTYPE_DNS_SERVER` to a DNSSEC-capable resolver you prefer. Ethotype never asks 1.1.1.1 when that is set or when you read through Kubo. You can also use a [fixed catalog](catalogs.md#winterlock-snapshot).

Set `ETH_RPC_URL` to your trusted Ethereum RPC endpoint to check a deployed address. To check code from your build, supply `--runtime runtime.hex` for rules that need no chain state.

## Publishing and private networks

You need no IPFS node to read or check anything. Ethotype uses HTTPS gateways and never touches a node on your machine unless you tell it to.

`ethotype publish` and `ethotype init --index` use your own [Kubo](https://docs.ipfs.tech/install/command-line/) node. Run `ipfs init` once, start `ipfs daemon` and set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Ethotype then reads through that node too and makes no public gateway requests. Set this before using private content.

[Gateway settings](ipfs.md#reading-through-https) · [Proof indexes and mirrors](ipfs.md#proof-indexes) · [Local proofs](local-proofs.md) · [Examples](examples.md)
