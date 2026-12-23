# Install Ethotype

On Linux, install [uv](https://docs.astral.sh/uv/getting-started/installation/) and [Elan](https://lean-lang.org/install/), then run

```sh
uv tool install git+https://github.com/winterlock-eth/ethotype
ethotype setup
ethotype --version
```

Ethotype needs Python 3.11 or later and has no Python dependencies. `pipx install` works the same way. `ethotype setup` installs the pinned Lean toolchain through Elan, compiles the models that every check uses and adds the manual page. It is safe to run again, and you should after an upgrade. No other command downloads a toolchain.

For the offline reference, run `man ethotype`. For a local proof from an empty directory, run `ethotype help tutorial`.

macOS has not been tested yet. Windows is not supported.

## Moving from `pcc`

| Before | Now |
|---|---|
| `pcc` | `ethotype` |
| `pcc.toml` | `ethotype.toml`. Rename the file. Saved rules keep working offline. |
| `PCC_INDEXES` and other `PCC_` settings | `ETHOTYPE_INDEXES` and so on. The old names still work. |

Property IDs, certificates, proof indexes, `.pcc` files and DNS records at `_dnslink.pcc.<domain>` are unchanged. `pcc` in published data is the name of the format.

## Online checks

Ethotype reads public catalogs, properties and certificates through HTTPS gateways by default. You can inspect a rule, save it, prove it locally and verify a certificate without installing IPFS. Ethotype checks each block against its content identifier before use.

Domain names such as `winterlock.app` need `delv`, from `bind9-dnsutils` on Ubuntu and Debian or `bind-utils` on Fedora. Ethotype asks your own resolver first. Many routers and Ubuntu's default setup drop the DNSSEC signatures it needs, so it then asks 1.1.1.1 and says so. The signature is always checked on your machine. The public resolver sees which domain you looked up. To avoid that, set `ETHOTYPE_DNS_SERVER` to a DNSSEC-capable resolver you prefer. Ethotype never asks 1.1.1.1 when that is set or when you read through Kubo. You can also use a [fixed catalog](catalogs.md#winterlock-snapshot).

Set `ETH_RPC_URL` to your trusted Ethereum RPC endpoint to check a deployed address. To check code from your build, supply `--runtime runtime.hex` for rules that need no chain state.

## Publishing and private networks

`ethotype publish` and `ethotype init --index` require [Kubo](https://docs.ipfs.tech/install/command-line/). Use an existing node or run `ipfs init` once and start `ipfs daemon`. To read through Kubo as well, set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Set this before using private content. Ethotype then makes no public gateway requests.

[Gateway settings](ipfs.md#reading-through-https) · [Proof indexes and mirrors](ipfs.md#proof-indexes) · [Local proofs](local-proofs.md) · [Examples](examples.md)
