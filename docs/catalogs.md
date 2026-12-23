# Publish a property catalog

A catalog gives each property a short name. Two organizations can use the same property CID and share the same proofs.

```mermaid
flowchart LR
    A["example.org"] -->|DNSLink| C["Catalog"]
    B["wallet.eth"] -->|ENS contenthash| D["Wallet catalog"]
    C -->|exit-48h| E["48-hour exit property"]
    D -->|account-exit| E
    C -->|immediate| F["Immediate exit property"]
```

## Winterlock snapshot

Run `ethotype list winterlock.app` to see the current catalog. To check the [three published properties](../src/ethotype/winterlock.toml) at a fixed version, use this value of `catalog` in place of `winterlock.app`.

```sh
catalog=bafkreifpo3nhnatix5tr2fu377wr3qdxdg7hx7xvtjnevkisxb6vo5nodu
ethotype list "$catalog"
```

With Kubo running and `IPFS_PATH` set, this command reproduces the snapshot and prints the DNSLink record.

```sh
ethotype publish catalog src/ethotype/winterlock.toml --domain winterlock.app
```

The remaining examples use placeholder domains. Try the [private integration test](#run-it-locally) without owning a domain.

To define a property from a local Lean file, start with [Authoring](authoring.md). The example below assembles an existing property into a catalog.

## Publish from a shared node

Use an existing Kubo daemon or run `ipfs init` once and start `ipfs daemon`. Set `IPFS_PATH` to its repository, for example `export IPFS_PATH="$HOME/.ipfs"`. Without it, Ethotype does not use the node. Publishing properties and catalogs needs no IPNS key.

From the project root, choose a fresh filename for the catalog. These commands publish to the configured IPFS network.

```sh
(cd examples/wallet-rules && ethotype build)
exit48=$(cd examples/wallet-rules && ethotype publish property right-to-exit)
printf '[properties]\naccount-exit = "%s"\n' "$exit48" > wallet.toml
snapshot=$(ethotype publish catalog wallet.toml --domain example.org)
ethotype list "$snapshot"
```

The command pins the catalog, its properties and their shared definitions. It prints the snapshot CID on stdout and the exact record to set on stderr. Only the domain owner can install that record.

| Domain | Run with | Record to set |
|---|---|---|
| DNS | `--domain example.org` | [DNSLink TXT](https://docs.ipfs.tech/concepts/dnslink/) at `_dnslink.pcc.example.org.` with value `dnslink=/ipfs/<snapshot>` |
| ENS | `--domain wallet.eth` | [ERC-1577 contenthash](https://eips.ethereum.org/EIPS/eip-1577) on `pcc.wallet.eth` pointing to `ipfs://<snapshot>` |

The records point directly to the IPFS catalog. No web server is required. Keep a node serving the blocks. Publish a new snapshot and update the record whenever the catalog changes.

## Use a short name

Use the full name printed by `ethotype list winterlock.app` from any directory. To [save the property](saving.md) for offline inspection, run `ethotype fetch winterlock.app/right-to-exit`. This creates a new directory. Inside it, use `ethotype show right-to-exit`.

To use a short name, save the property CID in the current directory’s `ethotype.toml`. This keeps the same rule even if the publisher changes the catalog.

```sh
ethotype add winterlock.app/right-to-exit
ethotype show right-to-exit
ethotype fetch right-to-exit --out saved-exit
```

## Inspect and adopt

Use a domain that has installed a record. Ethotype reads the catalog over HTTPS by default.

```sh
ethotype list example.org
ethotype show example.org/account-exit
ethotype fetch --definitions example.org/account-exit > exit.ndjson
```

Review the time limit, property CID and [definitions](ipfs.md#retrieve-the-mathematical-definitions). Save the reviewed CID in `ethotype.toml` in your current directory. The optional `--expect` check stops the edit if the publisher has switched the rule since you inspected it.

```sh
ethotype add example.org/account-exit --expect "$exit48"
ethotype list
ethotype show account-exit
ethotype outdated
```

Updates require the new property CID you reviewed. Run `ethotype update example.org/account-exit --expect "$reviewed_cid"`. A removed listing leaves the saved choice intact. Commit the file with the wallet. Saving a CID fixes the choice of rule. Availability still depends on IPFS.

## Use the same proof across catalogs

```sh
# Developer, create a proof index once and share its public name
index=$(ethotype init --index)
echo "$index"
export ETHOTYPE_PUBLISH_INDEX="$index"
ethotype publish proof example.org/account-exit runtime.hex --lean Proof.lean

# Wallet, using ETH_RPC_URL for deployed bytecode
export ETHOTYPE_INDEXES="$index"
ethotype check account-exit "$address"              # one saved property
ethotype check --local "$address"                   # all saved properties
ethotype check --catalog "$snapshot" "$address"     # one fixed catalog
ethotype check example.org/account-exit "$address"  # current property at the domain
ethotype check example.org "$address"               # all current entries
```

A whole-catalog check reads deployed code once and uses the same block hash for every storage read. Supply the [wallet inputs](authoring.md#add-deployment-or-wallet-inputs) needed by any rule using repeated `--input NAME=VALUE` flags. It treats all entries as required and checks repeated CIDs once. Exit status is 1 if any property is refuted, 2 if any result remains unknown and none is refuted, or 0 if all pass. For a catalog offering alternative rules, select the desired entry directly. Use `<snapshot>/account-exit` to select from a particular catalog revision.

## Format and trust

- A catalog is a raw IPFS block containing a nonempty JSON object mapping names to DAG-CBOR property CIDs. Its canonical encoding must fit in 32 KiB. Names start with a lowercase ASCII letter, use lowercase letters, digits and single internal hyphens, and have at most 63 characters. Sort keys in ASCII order and omit whitespace. Use `ethotype list example.org --json` for scripting or `ethotype fetch --raw "$snapshot" > catalog.json` for the exact bytes.
- The local file for saved choices uses Python 3.11+ TOML and allows 256 KiB including comments and tracking metadata. Use a separate directory for an author project. Each value in `[properties]` is a CID string or a tracked entry like `account-exit = { cid = "<CID>", source = "example.org" }`. Only the names and CIDs are published. Publication and adoption currently support the installed [Lean bytecode model](assumptions.md).
- DNS uses BIND [delv](https://bind9.readthedocs.io/en/latest/manpages.html#delv-dns-lookup-and-validation-utility), or [a built-in validator](../src/ethotype/dnssec.py) where delv is missing or gives no verified answer, as on macOS, with one direct TXT DNSLink. The built-in validator follows signatures from the root keys. It supports RSA with SHA-256 or SHA-512 and ECDSA with P-256 or P-384, and refuses wildcards and everything else. It cannot prove that a domain is unsigned, so browsing unsigned records needs delv. Unsigned records are available for `list`, `show` and `fetch` with a warning. Checking, publishing proofs by name and tracking require DNSSEC. If the system resolver gives no verifiable answer, Ethotype asks 1.1.1.1 once and validates that answer locally too. Set `ETHOTYPE_DNS_SERVER` to use only a resolver of your choice. If nothing validates, resolution stops.
- ENS uses Foundry `cast` and the [Universal Resolver](https://docs.ens.domains/resolvers/universal/) through a trusted Ethereum mainnet `ENS_RPC_URL`, defaulting to `ETH_RPC_URL`. This client handles onchain responses for lowercase ASCII names. It does not follow offchain gateway requests.
- A domain can change the catalog. For wallet releases use reviewed local pins or a known snapshot. A name alone gives no proof of compliance. The verifier still checks the exact property and runtime using Lean.

## Run it locally

Use the [IPFS demo prerequisites](ipfs.md#run-the-whole-exchange-locally) and Python 3.11+. The private flow uses fixture DNS responses, three real isolated Kubo nodes, Anvil and Lean. The unit tests use controlled ENS responses and the actual Foundry ABI codec.

```sh
tools/test catalog
python3 -EsBu tests/integration/catalog_flow.py
```
