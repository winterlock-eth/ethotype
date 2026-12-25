# Install Ethotype

With [Node.js](https://nodejs.org/) 18 or later, run

```sh
npm install -g ethotype
ethotype --version
```

The npm package has no third-party npm dependencies and runs no install scripts. It brings one program for your platform, inside the package folder. The first command that needs Lean downloads its official release, compares it with a checksum that is part of Ethotype, and unpacks the part that Ethotype needs in `~/.local/share/ethotype`. Then it compiles the models that every check uses and adds the manual page. This is a download of about 600 MB and takes 1.2 GB on disk, 2 GB while unpacking. To do it at a time that suits you, for example before going offline or while building an image, run `ethotype setup`.

If [Elan](https://github.com/leanprover/elan) already has this Lean version, Ethotype uses that and downloads nothing. Install it with `elan toolchain install leanprover/lean4:v4.36.0` if you want `import Lean` for your own tactics, Lake or an editor. Ethotype's own copy leaves those out. Ethotype never uses another `lean` that is on your `PATH`, because that program would produce the verdicts. To use a Lean 4.36.0 that you built yourself, for example on a system without glibc, link its folder as `~/.elan/toolchains/leanprover--lean4---v4.36.0`.

For the offline reference, run `man ethotype`. For a local proof from an empty directory, run `ethotype help tutorial`.

To remove everything, run `npm uninstall -g ethotype` and delete `~/.local/share/ethotype`, `~/.cache/ethotype` and `~/.cache/ethotype-lean`. Version 0.1.0 installed Lean in `~/.elan/toolchains`.

## Without Node.js

Build the program from source. You need [Rust](https://rustup.rs/) 1.98 or later and a C compiler.

```sh
cargo install --locked --git https://github.com/winterlock-eth/ethotype
```

This puts one file at `~/.cargo/bin/ethotype`. It needs nothing else and installs Lean at the first check, as above. To remove it, run `cargo uninstall ethotype`.

## Supported systems

Linux on x64 and arm64, and macOS on Intel and Apple silicon. On Windows, use WSL.

The program runs on every Linux distribution. Lean needs glibc, so it does not run on Alpine Linux. There you can use `ethotype list`, `ethotype id` and [`ethotype evaluate`](runtime.md), but not `ethotype check`.

## Moving from `pcc`

| Before | Now |
|---|---|
| `pcc` | `ethotype` |
| `pcc.toml` | `ethotype.toml`. Rename the file. Saved rules keep working offline. |
| `PCC_INDEXES` and other `PCC_` settings | `ETHOTYPE_INDEXES` and so on. The old names still work. |

Property IDs, certificates, proof indexes, `.pcc` files and DNS records at `_dnslink.pcc.<domain>` are unchanged. `pcc` in published data is the name of the format.

## Online checks

Ethotype reads public catalogs, properties and certificates through HTTPS gateways by default. You can inspect a rule, save it, prove it locally and verify a certificate without installing IPFS. Ethotype checks each block against its content identifier before use.

For a domain name such as `winterlock.app`, Ethotype asks DNS which rules the domain publishes. It asks your own resolver first. Many routers and Ubuntu's default setup drop the DNSSEC signatures it needs, so it then asks 1.1.1.1. The signature is always checked on your machine, by BIND's `delv` if you have a working one and otherwise by [a small validator](../src/dnssec.rs) that is part of Ethotype. The `delv` that comes with macOS cannot check signatures. The public resolver sees which domain you looked up. To avoid that, set `ETHOTYPE_DNS_SERVER` to a DNSSEC-capable resolver you prefer. Ethotype never asks 1.1.1.1 when that is set or when you read through Kubo. You can also use a [fixed catalog](catalogs.md#winterlock-snapshot).

For a deployed address or a name such as `johba37.eth`, Ethotype asks a public Ethereum mainnet service and names it in the result. It tries four operators in a fixed order and uses the first that answers. That service sees which address you check, and a wrong answer from it can lead to a wrong verdict. Set `ETH_RPC_URL` to an endpoint you trust, or to one for another chain, and Ethotype uses only that. To check code from your build, give a file with its runtime bytecode instead of an address. That works for rules that need no chain state.

## Behind a proxy

Ethotype uses the proxy in `HTTPS_PROXY`, `HTTP_PROXY` or `ALL_PROXY`, in capital or small letters. `NO_PROXY` lists the hosts to reach directly. For an Ethereum node on your own machine, set `NO_PROXY=localhost,127.0.0.1`. DNS queries do not go through the proxy.

Ethotype trusts the certificate authorities that Mozilla trusts, not those of your system. If your network has its own authority, set `SSL_CERT_FILE` to a PEM file with its certificate.

## Checked models and libraries

Ethotype [keeps each model in several parts and each library that the kernel has checked](ipfs.md#checked-once-then-kept) in `~/.cache/ethotype-lean`, beside the compiled Lean files of the checker, which take 6 MB. Later checks then take seconds and not a minute. A kept model or library takes about two thirds of the size of its text. For the proof of a real wallet contract that is 5 MB for the model and 62 MB for the library.

Nothing removes these files. Every model and library that you check adds its own, and a version of Ethotype with other Lean files starts a new folder there and leaves the old one. Delete `~/.cache/ethotype-lean` when you want the space back. That is safe at any time: the next check compiles and checks again what it needs. To keep nothing there at all, set `ETHOTYPE_NO_CACHE=1`.

## Temporary files

Lean gets the files for each check in a private folder below `TMPDIR`, normally `/tmp`. Ethotype refuses a place where other users could replace them, such as a folder with mode 777. Empty volumes in Kubernetes are mounted like that. Then set `TMPDIR` to a folder of your own.

## Publishing and private networks

You need no IPFS node to read or check anything. Ethotype uses HTTPS gateways and never touches a node on your machine unless you tell it to.

`ethotype publish` and `ethotype init --index` use your own [Kubo](https://docs.ipfs.tech/install/command-line/) node. Run `ipfs init` once, start `ipfs daemon` and set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Ethotype then reads through that node too and makes no public gateway requests. Set this before using private content.

[Gateway settings](ipfs.md#reading-through-https) · [Proof indexes and mirrors](ipfs.md#proof-indexes) · [Local proofs](local-proofs.md) · [Examples](examples.md)
