"""One set of command descriptions, examples and options for Ethotype and ethotype(1)."""
import argparse
from pathlib import Path
import sys
import textwrap

from .content import suggestion

USAGE_ERROR = 64
PURPOSE = "Publish security properties and check smart contract bytecode with Lean."
PROPERTY = "DOMAIN/NAME, CATALOG_CID/NAME, a property CID or a local name"
EXITS = "PASS 0 means proved. FAIL 1 means refuted. UNKNOWN 2 means no verdict. Usage errors exit 64."
PUBLISHER = "Publishing uses your own IPFS node. Start it and set IPFS_PATH to its repository."
TUTORIAL = """Try a local proof offline

Start in a new directory with the pinned Lean toolchain installed.
The starter asks whether the runtime is shorter than 512 bytes.
Here the entire runtime is one EVM STOP instruction.

  mkdir first-proof
  cd first-proof
  ethotype init
  cat SizeLimit.lean
  ethotype build
  ethotype show size-limit
  echo 0x00 > runtime.hex
  ethotype prove size-limit runtime.hex --init Proof.lean
  cat Proof.lean
  ethotype prove size-limit runtime.hex --lean Proof.lean
  ethotype check size-limit --runtime runtime.hex --proof runtime.pcc

Review Lean files before compiling them. Lean can run code.
Expect CHECKED for the certificate and PASS for the runtime.
The files stay in this directory. Nothing is published.

To share the rule and evidence on IPFS, see ethotype help publish."""


# Python 3.14 would colour the help. Keep it the same everywhere.
PLAIN = {"color": False} if sys.version_info >= (3, 14) else {}


class Formatter(argparse.RawDescriptionHelpFormatter):
    def __init__(self, prog):
        super().__init__(prog, width=70, max_help_position=23, **PLAIN)


class Parser(argparse.ArgumentParser):
    def __init__(self, **kwargs):
        super().__init__(allow_abbrev=False, formatter_class=Formatter, **(kwargs | PLAIN))

    def error(self, message):
        self.print_usage(sys.stderr)
        self.exit(USAGE_ERROR, f"{self.prog}: {message}\nTry {self.prog} --help\n")


def introduction(topics):
    lines = ["Ethotype  ·  Proof-carrying contracts", PURPOSE, "",
             "Usage  ethotype COMMAND [OPTIONS]",
             "New here? Run ethotype setup once, then ethotype help tutorial.", ""]
    for name, parser in topics.items():
        if " " not in name:
            lines.append(f"  {name:<10} {parser.summary}")
    lines += ["", "Try ethotype help COMMAND for examples or man ethotype for details."]
    return "\n".join(lines)


def make_parser():
    root = Parser(prog="ethotype", usage="ethotype COMMAND [OPTIONS]")
    commands = root.add_subparsers(prog="ethotype", dest="cmd", required=True)
    topics = {}

    def add(name, summary, description, examples, *, usage=None, parent=commands):
        if usage:
            usage = "\n       ".join("ethotype " + name + " " + form for form in usage)
        parser = parent.add_parser(name.split()[-1], help=summary, usage=usage,
                                   description=textwrap.fill(description, 69),
                                   epilog="Examples\n" + textwrap.indent(examples, "  "))
        parser.summary = summary
        topics[name] = parser
        return parser

    add("setup", "Install Lean and the manual page",
        "Run once after installing Ethotype. Download the pinned Lean toolchain (about 600 MB), compile the "
        "models used by every check and add the manual page. Safe to run again.",
        "ethotype setup")

    listing = add("list", "Find catalogs, fetched copies and local names",
                  "Outside a project, browse bundled and last-seen names offline. "
                  "Inside a project or fetched directory, list local names. "
                  "Supply a domain or catalog CID to read it via HTTPS, or through your own IPFS node if IPFS_PATH is set. "
                  "A listing alone does not download the rules.",
                  "ethotype list\nethotype list --all --json\nethotype list winterlock.app",
                  usage=["[DOMAIN_OR_CID | --all] [--json]"])
    scope = listing.add_mutually_exclusive_group()
    scope.add_argument("catalog", nargs="?", metavar="DOMAIN_OR_CID", help="Refresh one catalog online")
    scope.add_argument("--all", action="store_true", help="Show the offline overview anywhere")
    listing.add_argument("--json", action="store_true", help="Print the selected view as JSON")

    show = add("show", "Read a rule and its Lean definition",
               "Check and print the Lean expression, public inputs and property CID. "
               "Domain names use the network. A built or fetched short name works offline. "
               "A domain or catalog CID alone lists its rules.",
               "ethotype show winterlock.app/right-to-exit\n"
               "ethotype show winterlock.app/right-to-exit --print Exit.ExitWithin")
    show.add_argument("property", metavar="PROPERTY", help=PROPERTY)
    show.add_argument("--print", dest="definition", metavar="NAME", help="Unfold a named model definition")

    identify = add("id", "Print a property content identifier (CID)",
                   "Print the property CID on stdout. A domain lookup reads the current catalog. "
                   "Inside a project, use a short name to identify the local version.",
                   "ethotype id winterlock.app/right-to-exit\nethotype id right-to-exit")
    identify.add_argument("name", metavar="PROPERTY", help=PROPERTY)

    fetch = add("fetch", "Save a rule for offline use",
                "Create a new directory with statement.txt, ethotype.toml and checked rule data. "
                "Bytecode and proofs are separate. A raw block CID or an export flag selects "
                "one block instead. Redirect stdout to save its bytes.",
                "ethotype fetch winterlock.app/right-to-exit\ncd right-to-exit\n"
                "ethotype show right-to-exit\nethotype fetch --raw right-to-exit > rule.cbor")
    fetch.add_argument("property", metavar="PROPERTY", help=PROPERTY + ", or a raw block CID")
    kind = fetch.add_mutually_exclusive_group()
    kind.add_argument("--out", type=Path, metavar="DIR", help="Destination directory (default is the name or CID)")
    kind.add_argument("--raw", action="store_true", help="Exact block bytes")
    kind.add_argument("--definitions", action="store_true", help="Model definitions as NDJSON")
    kind.add_argument("--predicate", action="store_true", help="Portable expression table")

    check = add("check", "Verify a property against contract bytecode",
                "Check a deployment on Ethereum mainnet or supply runtime hex. Set ETH_RPC_URL to use your own "
                "RPC endpoint or another chain. Proofs are found through the catalog. Set ETHOTYPE_INDEXES to "
                "search your own list of index CIDs or IPNS names first. "
                "Use a built or fetched rule with local files to "
                "check offline. State-dependent rules require a deployment. " + EXITS,
                "ethotype check size-limit --runtime runtime.hex --proof runtime.pcc\n"
                "ethotype check winterlock.app/right-to-exit --runtime wallet.hex --json\n"
                "rule=winterlock.app/safe-implementation\n"
                'ethotype check "$rule" "$address" --input implementation="$expected"',
                usage=["PROPERTY ADDRESS [OPTIONS] [--json]",
                       "PROPERTY --runtime FILE [OPTIONS] [--json]",
                       "PROPERTY ADDRESS --also ADDRESS [OPTIONS]",
                       "CATALOG TARGET [--input NAME=VALUE]..."])
    targets = check.add_mutually_exclusive_group()
    targets.add_argument("--local", action="store_true", help="Check all rules in ethotype.toml")
    targets.add_argument("--catalog", metavar="CID", help="Check every rule in a fixed catalog")
    check.add_argument("inputs", nargs="*", help=argparse.SUPPRESS)
    check.description += ("\n\nPROPERTY is DOMAIN/NAME, CATALOG_CID/NAME, a CID or a local name."
                          "\nTARGET is a 0x address or --runtime FILE. OPTIONS are --input and"
                          "\n--proof. CATALOG is DOMAIN, --local or --catalog CID.")
    check.add_argument("--runtime", type=Path, metavar="FILE", help="Deployed runtime hex, 1 to 24576 bytes")
    check.add_argument("--proof", metavar="CID_OR_FILE", help="One property only. Use a proof CID or local .pcc file")
    check.add_argument("--json", action="store_true", help="Write one JSON verdict to stdout for one property and one target")
    check.add_argument("--input", action="append", default=[], metavar="NAME=VALUE",
                       help="Public input in decimal or 0x hex. Repeat for distinct names")
    check.add_argument("--also", action="append", default=[], metavar="ADDRESS",
                       help="Repeat for matching deployments, up to 100 addresses in total")

    prep = add("prepare", "Verify a proof once and save a runtime predicate",
               "Check a standalone scalar proof with Lean. Supports decide over equality, "
               "inequality, AND and OR on inputs and zero. Write a new JSON file and print "
               "its CID. Keep this CID in trusted wallet configuration for ethotype evaluate.",
               "ethotype prepare sole-signer account.hex --proof account.pcc --out guard.json")
    prep.add_argument("property", metavar="PROPERTY", help=PROPERTY)
    prep.add_argument("runtime", type=Path, metavar="RUNTIME", help="File containing deployed runtime hex")
    prep.add_argument("--proof", metavar="CID_OR_FILE", help="Proof CID or file. Default searches proof indexes")
    prep.add_argument("--out", type=Path, required=True, metavar="FILE", help="New predicate file")

    evaluate = add("evaluate", "Run a pinned predicate offline without Lean",
                   "Supply the CID from your own ethotype prepare run or trusted build. Never take "
                   "the CID from an untrusted file provider. Supply each named input yourself. "
                   "This command assumes you authenticated the observations. " + EXITS,
                   'ethotype evaluate rule.json code.hex --expect "$pin" --input storage:0=42',
                   usage=["FILE RUNTIME --expect CID --input SOURCE=VALUE ..."])
    evaluate.add_argument("file", type=Path, metavar="FILE", help="Prepared JSON predicate")
    evaluate.add_argument("runtime", type=Path, metavar="RUNTIME", help="File containing deployed runtime hex")
    evaluate.add_argument("--expect", required=True, metavar="CID", help="Trusted prepared predicate CID")
    evaluate.add_argument("--input", action="append", required=True, metavar="SOURCE=VALUE",
                          help="Repeat for each input in the file, using decimal or hex")

    init = add("init", "Create a local project or a proof index",
               "In a new directory, create ethotype.toml and SizeLimit.lean. Edit the rule, then run ethotype build. "
               "With --index instead, generate a secondary key on your own IPFS node, set in IPFS_PATH, and publish "
               "an empty IPNS index. Save its name for future updates and share it with readers.",
               'ethotype init\nindex=$(ethotype init --index)\nexport ETHOTYPE_PUBLISH_INDEX="$index"\nexport ETHOTYPE_INDEXES="$index"')
    init.add_argument("--index", action="store_true", help="Create a new IPNS proof index")

    add("build", "Compile local rules and compute their CIDs",
        "Read ethotype.toml and compile its trusted Lean sources offline. Each exported definition "
        "must match its filename. Write .ethotype-build.json and print the catalog CID. "
        "Nothing is published. Only compile code you trust.",
        "ethotype init\nethotype build\nethotype list\nethotype id size-limit")

    prove = add("prove", "Create and check a local proof or refutation",
                "Use a published, built or fetched rule and runtime hex. Review the starter before "
                "compiling it. Lean can run code. CHECKED means the certificate is valid. "
                "Run ethotype check to get the verdict. Nothing is published. See ethotype help tutorial.",
                "ethotype prove size-limit runtime.hex --init Proof.lean\n"
                "ethotype prove size-limit runtime.hex --lean Proof.lean\n"
                "ethotype check size-limit --runtime runtime.hex --proof runtime.pcc",
                usage=["PROPERTY RUNTIME --init FILE.lean", "PROPERTY RUNTIME --lean FILE.lean [--out FILE]"])
    prove.add_argument("property", metavar="PROPERTY", help=PROPERTY)
    prove.add_argument("runtime", type=Path, metavar="RUNTIME", help="File containing deployed runtime hex")
    action = prove.add_mutually_exclusive_group(required=True)
    action.add_argument("--init", type=Path, metavar="FILE.lean", help="Create a proof template")
    action.add_argument("--lean", type=Path, metavar="FILE.lean", help="Compile a trusted proof or refutation")
    prove.add_argument("--out", type=Path, metavar="FILE", help="New proof file (default replaces the runtime extension with .pcc)")

    env = add("env", "Run Lean with the models",
              "Run one trusted local Lean file offline with the pinned toolchain and "
              "Bytecode, ExitModel and the model of this project available. Lean code can have side effects.",
              "ethotype env lean SizeLimit.lean")
    env.add_argument("tool", choices=["lean"])
    env.add_argument("source", metavar="FILE.lean", help="Trusted local source")

    adoption = add("add", "Pin a catalog choice in ethotype.toml",
                   "Resolve DOMAIN/NAME online, check the rule and save its CID and update source. "
                   "Only the reference is saved. Use ethotype fetch for an offline copy.",
                   "ethotype add winterlock.app/right-to-exit\nethotype show right-to-exit")
    add("outdated", "Compare saved choices with current catalogs",
        "Read tracked domains online and print changes or removals. An empty result means "
        "no tracked choice changed. Leaves ethotype.toml unchanged.",
        "ethotype list\nethotype outdated")
    update = add("update", "Adopt a reviewed property CID",
                 "Review the new rule and its CID first. Replace a tracked choice in ethotype.toml "
                 "only if the domain still publishes that CID. Removed rules stay pinned.",
                 "ethotype outdated\nethotype show winterlock.app/right-to-exit\n"
                 "# Set reviewed_cid to the property CID you just reviewed.\n"
                 'ethotype update winterlock.app/right-to-exit --expect "$reviewed_cid"')
    for parser in (adoption, update):
        parser.add_argument("property", metavar="DOMAIN/NAME", help="Published property name")
        parser.add_argument("--expect", metavar="CID", required=parser is update,
                            help="Require the reviewed property CID")

    pub = add("publish", "Publish a project, rule, catalog or proof to IPFS",
              "With no subcommand, pin all rules and definitions from the current build "
              "and publish the catalog. Its CID goes to stdout. Published data may be "
              "publicly retrievable. " + PUBLISHER,
              "ethotype publish --domain example.org\nethotype help publish proof",
              usage=["[--expect CID] [--domain DOMAIN]", "property NAME",
                     "catalog [FILE] [--domain DOMAIN]", "proof PROPERTY RUNTIME --lean FILE.lean [--using ...]"])
    pub.add_argument("--domain", help="Print a DNS or ENS record on stderr. No domain changes are made")
    pub.add_argument("--expect", metavar="CID", help="Require a reviewed project catalog CID")
    kinds = pub.add_subparsers(prog="ethotype publish", dest="kind", title="Publish one item")
    single = add("publish property", "Pin one built rule",
                 "Pin a built property and its definitions on IPFS and print its CID. "
                 "Run ethotype build first. " + PUBLISHER, "ethotype publish property size-limit", parent=kinds)
    single.add_argument("name", metavar="NAME", help="Local name in the built project")
    cat = add("publish catalog", "Pin a catalog of property CIDs",
              "Read a TOML catalog of existing CIDs, fetch and check the rules, pin the "
              "catalog and rules on IPFS and print the catalog CID. " + PUBLISHER,
              "ethotype publish catalog choices.toml --domain example.org", parent=kinds)
    cat.add_argument("file", type=Path, nargs="?", default=Path("ethotype.toml"), metavar="FILE",
                     help="Catalog TOML (default ethotype.toml)")
    cat.add_argument("--domain", dest="catalog_domain", metavar="DOMAIN", help="Print the DNS or ENS record on stderr without setting it")
    proof = add("publish proof", "Compile and index proof evidence",
                "First publish the rule. Compile trusted Lean source again, check the certificate, pin the proof on IPFS "
                "and print the proof CID. Add the snapshot CID from stderr to indexes in your catalog file, "
                "or share it via ETHOTYPE_INDEXES. "
                "To accumulate proofs under a stable name, set ETHOTYPE_PUBLISH_INDEX to the name "
                "from ethotype init --index. For a local certificate use ethotype prove. " + PUBLISHER,
                "ethotype publish proof size-limit runtime.hex --lean Proof.lean", parent=kinds)
    proof.add_argument("property", metavar="PROPERTY", help=PROPERTY)
    proof.add_argument("runtime", type=Path, metavar="RUNTIME", help="File containing deployed runtime hex")
    proof.add_argument("--lean", metavar="FILE.lean", type=Path, required=True, help="Trusted Lean source")
    proof.add_argument("--using", nargs="+", metavar="INDEX:PROPERTY", help="Premises in theorem order. "
                       "0 selects the target and 1 to 8 select declared code inputs")
    return root, topics


def parse(argv, version):
    root, topics = make_parser()
    if argv == ["--version"]:
        print(version())
        return None, None
    if not argv or argv in (["-h"], ["--help"], ["help"], ["help", "-h"], ["help", "--help"]):
        print(introduction(topics))
        return None, None
    if argv[0] == "help":
        name = " ".join(argv[1:])
        if name == "tutorial":
            print(TUTORIAL)
        elif name in topics:
            topics[name].print_help()
        else:
            root.error(f"Unknown help topic {name}.{suggestion(name, ('tutorial', *topics))} Run ethotype help to list commands.")
        return None, None
    if not argv[0].startswith("-") and argv[0] not in topics:
        root.error(f"Unknown command {argv[0]}.{suggestion(argv[0], [name for name in topics if ' ' not in name])}")
    args = root.parse_args(argv)
    return args, topics[args.cmd]
