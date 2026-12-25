//! One set of command descriptions, examples and options for Ethotype and ethotype(1).
use crate::{
    content::suggestion,
    display,
    error::{Error, Kind, Result},
    say,
};
use std::iter;

pub const USAGE_ERROR: i32 = 64;
pub const PURPOSE: &str = "Publish security properties and check smart contract bytecode with Lean.";
/// The help uses 70 columns, and at most 23 of them for names.
const WIDTH: usize = 70;
const COLUMN: usize = 23;

macro_rules! property {
    () => {
        "DOMAIN/NAME, CATALOG_CID/NAME, a property CID or a local name"
    };
}
macro_rules! exits {
    () => {
        "PASS 0 means proved. FAIL 1 means refuted. UNKNOWN 2 means no verdict. Usage errors exit 64."
    };
}
macro_rules! publisher {
    () => {
        "Publishing uses your own IPFS node. Start it and set IPFS_PATH to its repository."
    };
}

pub const TUTORIAL: &str = "Write a rule and prove it

This works offline once Lean is installed. Nothing is published.
The starter rule asks whether a contract is shorter than 512 bytes.
Here the whole contract is one STOP instruction.

  mkdir first-proof
  cd first-proof
  ethotype init
  echo 0x00 > stop.hex
  ethotype prove size-limit stop.hex
  ethotype check size-limit stop.hex

Expect CHECKED for the proof and PASS for the contract.

prove compiles the rule in SizeLimit.lean and creates a first proof,
SizeLimit.proof.lean. That one lets Lean compute the answer. Rules that
need more get a better proof from you. Edit the file and run prove again.

Lean can run code while it compiles. Use only files that you trust.

To share the rule and evidence on IPFS, see ethotype help publish.";

#[derive(Clone, Copy, PartialEq)]
enum Takes {
    Nothing,
    One,
    /// One value each time. All of them count.
    Each,
    /// All values up to the next option.
    Several,
}

/// An option like --out or a positional argument like PROPERTY.
#[derive(Clone, Copy)]
struct Arg {
    name: &'static str,
    /// What the help shows for the value.
    value: &'static str,
    help: &'static str,
    takes: Takes,
    required: bool,
    /// Only one of these can be used at a time.
    exclusive: bool,
    hidden: bool,
}

const fn option(name: &'static str, value: &'static str, help: &'static str) -> Arg {
    Arg { name, value, help, takes: Takes::One, required: false, exclusive: false, hidden: false }
}

const fn flag(name: &'static str, help: &'static str) -> Arg {
    Arg { takes: Takes::Nothing, ..option(name, "", help) }
}

const fn place(name: &'static str, help: &'static str) -> Arg {
    option(name, name, help).required()
}

impl Arg {
    const fn required(self) -> Self {
        Self { required: true, ..self }
    }

    const fn exclusive(self) -> Self {
        Self { exclusive: true, ..self }
    }

    const fn optional(self) -> Self {
        Self { required: false, ..self }
    }

    const fn hidden(self) -> Self {
        Self { hidden: true, ..self }
    }

    const fn takes(self, takes: Takes) -> Self {
        Self { takes, ..self }
    }

    fn positional(&self) -> bool {
        !self.name.starts_with('-')
    }

    /// How the list of options shows it.
    fn header(&self) -> String {
        match (self.positional(), self.takes) {
            (true, _) => self.value.into(),
            (_, Takes::Nothing) => self.name.into(),
            (_, Takes::Several) => format!("{0} {1} [{1} ...]", self.name, self.value),
            _ => format!("{} {}", self.name, self.value),
        }
    }
}

pub struct Command {
    /// Without ethotype, for example publish proof.
    pub name: &'static str,
    pub summary: &'static str,
    /// Everything after ethotype and the name, one entry per form.
    usage: &'static [&'static str],
    about: &'static str,
    /// A second paragraph with its own line breaks.
    more: &'static str,
    args: &'static [Arg],
    examples: &'static str,
    /// What a usage error calls the name of a nested command, if there are any.
    nested: &'static str,
}

/// ethotype itself. The introduction replaces its help page in almost all cases.
static ROOT: Command = Command {
    name: "",
    summary: "",
    usage: &["COMMAND [OPTIONS]"],
    about: "",
    more: "",
    args: &[],
    examples: "",
    nested: "cmd",
};

const PROPERTY: Arg = place("PROPERTY", property!());
const RUNTIME: Arg = place("RUNTIME", "File with deployed runtime hex");
const TRACKED: Arg = place("DOMAIN/NAME", "Published property name");
const REVIEWED: Arg = option("--expect", "CID", "Require the reviewed property CID");

pub static COMMANDS: [Command; 19] = [
    Command {
        name: "setup",
        summary: "Install Lean now instead of at the first check",
        usage: &["[-h]"],
        about: "The first command that needs Lean does this by itself. Download the pinned Lean toolchain (about \
                600 MB), compile the models used by every check and add the manual page. Safe to run again.",
        examples: "ethotype setup",
        ..EMPTY
    },
    Command {
        name: "list",
        summary: "Find catalogs, fetched copies and local names",
        usage: &["[DOMAIN_OR_CID | --all] [--json]"],
        about: "Outside a project, browse the catalogs that you have read and your fetched copies offline. \
                Inside a project or fetched directory, list local names. \
                Supply a domain or catalog CID to read it via HTTPS, or through your own IPFS node if IPFS_PATH is \
                set. A listing alone does not download the rules.",
        args: &[
            place("DOMAIN_OR_CID", "Refresh one catalog online").optional().exclusive(),
            flag("--all", "Show the offline overview anywhere").exclusive(),
            flag("--json", "Print the selected view as JSON"),
        ],
        examples: "ethotype list\nethotype list --all --json\nethotype list winterlock.app",
        ..EMPTY
    },
    Command {
        name: "show",
        summary: "Read a rule and its Lean definition",
        usage: &["[-h] [--print NAME] PROPERTY"],
        about: "Check and print the Lean expression, public inputs and property CID. \
                Domain names use the network. A built or fetched short name works offline. \
                A domain or catalog CID alone lists its rules.",
        args: &[PROPERTY, option("--print", "NAME", "Unfold a named model definition")],
        examples: "ethotype show winterlock.app/right-to-exit\n\
                   ethotype show winterlock.app/right-to-exit --print Exit.ExitWithin",
        ..EMPTY
    },
    Command {
        name: "id",
        summary: "Print a property content identifier (CID)",
        usage: &["[-h] PROPERTY"],
        about: "Print the property CID on stdout. A domain lookup reads the current catalog. \
                Inside a project, use a short name to identify the local version.",
        args: &[PROPERTY],
        examples: "ethotype id winterlock.app/right-to-exit\nethotype id right-to-exit",
        ..EMPTY
    },
    Command {
        name: "fetch",
        summary: "Save a rule for offline use",
        usage: &["[-h]
                      [--out DIR | --raw | --definitions | --predicate]
                      PROPERTY"],
        about: "Create a new directory with statement.txt, ethotype.toml and checked rule data. \
                Bytecode and proofs are separate. A raw block CID or an export flag selects \
                one block instead. Redirect stdout to save its bytes.",
        args: &[
            place("PROPERTY", concat!(property!(), ", or a raw block CID")),
            option("--out", "DIR", "Destination directory (default is the name or CID)").exclusive(),
            flag("--raw", "Exact block bytes").exclusive(),
            flag("--definitions", "Model definitions as NDJSON").exclusive(),
            flag("--predicate", "Portable expression table").exclusive(),
        ],
        examples: "ethotype fetch winterlock.app/right-to-exit\ncd right-to-exit\n\
                   ethotype show right-to-exit\nethotype fetch --raw right-to-exit > rule.cbor",
        ..EMPTY
    },
    Command {
        name: "check",
        summary: "Verify a property against contract bytecode",
        usage: &[
            "PROPERTY TARGET [OPTIONS] [--json]",
            "PROPERTY ADDRESS --also ADDRESS [OPTIONS]",
            "CATALOG TARGET [--input NAME=VALUE]...",
        ],
        about: concat!(
            "Check a contract on Ethereum mainnet or a file with its runtime bytecode. Proofs in this directory \
             are tried first, then those that the catalog's proof indexes list. Set ETHOTYPE_INDEXES to \
             search your own list of index CIDs or IPNS names before them. A rule given as a CID alone has \
             no catalog. Then Ethotype looks in the indexes of the catalogs that you have read. Set \
             ETH_RPC_URL to use your own RPC endpoint or another chain. Rules that read storage need an address. ",
            exits!()
        ),
        more: "PROPERTY is DOMAIN/NAME, CATALOG_CID/NAME, a CID or a local name.\n\
               TARGET is an address or a runtime file. OPTIONS are --input and\n\
               --proof. CATALOG is DOMAIN, --local or --catalog CID.",
        args: &[
            place("inputs", "").optional().takes(Takes::Several).hidden(),
            flag("--local", "Check all rules in ethotype.toml").exclusive(),
            option("--catalog", "CID", "Check every rule in a fixed catalog").exclusive(),
            option("--runtime", "FILE", "").hidden(), // The way to name a file in 0.1.0.
            option("--proof", "CID_OR_FILE", "Use only this proof, for one property"),
            flag("--json", "Write one JSON verdict to stdout for one property and one target"),
            option("--input", "NAME=VALUE", "Public input in decimal or 0x hex. Repeat for distinct names")
                .takes(Takes::Each),
            option("--also", "ADDRESS", "Repeat for matching deployments, up to 100 addresses in total")
                .takes(Takes::Each),
        ],
        examples: "ethotype check size-limit runtime.hex\n\
                   ethotype check winterlock.app/right-to-exit wallet.hex --json\n\
                   rule=winterlock.app/safe-implementation\n\
                   ethotype check \"$rule\" \"$address\" --input implementation=\"$expected\"",
        ..EMPTY
    },
    Command {
        name: "prepare",
        summary: "Verify a proof once and save a runtime predicate",
        usage: &["[-h] [--proof CID_OR_FILE] --out FILE
                        PROPERTY RUNTIME"],
        about: "Check a standalone scalar proof with Lean. Supports decide over equality, \
                inequality, AND and OR on inputs and zero. Write a new JSON file and print \
                its CID. Keep this CID in trusted wallet configuration for ethotype evaluate.",
        args: &[
            PROPERTY,
            RUNTIME,
            option("--proof", "CID_OR_FILE", "Proof CID or file. Default searches proof indexes"),
            option("--out", "FILE", "New predicate file").required(),
        ],
        examples: "ethotype prepare sole-signer account.hex --proof account.pcc --out guard.json",
        ..EMPTY
    },
    Command {
        name: "evaluate",
        summary: "Run a pinned predicate offline without Lean",
        usage: &["FILE RUNTIME --expect CID --input SOURCE=VALUE ..."],
        about: concat!(
            "Supply the CID from your own ethotype prepare run or trusted build. Never take \
             the CID from an untrusted file provider. Supply each named input yourself. \
             This command assumes you authenticated the observations. ",
            exits!()
        ),
        args: &[
            place("FILE", "Prepared JSON predicate"),
            RUNTIME,
            option("--expect", "CID", "Trusted prepared predicate CID").required(),
            option("--input", "SOURCE=VALUE", "Repeat for each input in the file, using decimal or hex")
                .takes(Takes::Each)
                .required(),
        ],
        examples: "ethotype evaluate rule.json code.hex --expect \"$pin\" --input storage:0=42",
        ..EMPTY
    },
    Command {
        name: "init",
        summary: "Create a local project or a proof index",
        usage: &["[-h] [--index]"],
        about: "In a new directory, create ethotype.toml and SizeLimit.lean. Edit the rule, then run ethotype prove. \
                With --index instead, generate a secondary key on your own IPFS node, set in IPFS_PATH, and publish \
                an empty IPNS index. Save its name for future updates and share it with readers.",
        args: &[flag("--index", "Create a new IPNS proof index")],
        examples: "ethotype init\nindex=$(ethotype init --index)\nexport ETHOTYPE_PUBLISH_INDEX=\"$index\"\n\
                   export ETHOTYPE_INDEXES=\"$index\"",
        ..EMPTY
    },
    Command {
        name: "build",
        summary: "Compile local rules and compute their CIDs",
        usage: &["[-h]"],
        about: "Read ethotype.toml and compile its trusted Lean sources offline. Each exported definition \
                must match its filename. Write .ethotype-build.json and print the catalog CID. Other commands \
                do this by themselves if a rule changed. Run it to review the rules before you publish them. \
                Nothing is published. Only compile code you trust.",
        examples: "ethotype init\nethotype build\nethotype list\nethotype id size-limit",
        ..EMPTY
    },
    Command {
        name: "prove",
        summary: "Prove or refute a rule for your contract",
        usage: &["PROPERTY RUNTIME [--lean FILE.lean] [--out FILE]"],
        about: "Compile a Lean proof and keep it in this directory, where ethotype check finds it. \
                For the rule size-limit the proof is SizeLimit.proof.lean. If there is none, create one that lets \
                Lean compute the answer. Edit it if a rule needs more. CHECKED means the proof is valid, also if \
                it refutes the rule. Nothing is published. Lean can run code. Use only files that you trust.",
        args: &[
            PROPERTY,
            RUNTIME,
            option("--lean", "FILE.lean", "Compile this proof instead"),
            option("--out", "FILE", "New proof file (default RUNTIME.NAME.pcc here)"),
        ],
        examples: "ethotype prove size-limit runtime.hex\n\
                   ethotype check size-limit runtime.hex\n\
                   ethotype prove winterlock.app/right-to-exit wallet.hex --lean Exit.lean",
        ..EMPTY
    },
    Command {
        name: "env",
        summary: "Run Lean with the models",
        usage: &["[-h] {lean} FILE.lean"],
        about: "Run one trusted local Lean file offline with the pinned toolchain and \
                Bytecode, ExitModel and the model of this project available. Lean code can have side effects.",
        args: &[Arg { value: "{lean}", ..place("tool", "") }, place("FILE.lean", "Trusted local source")],
        examples: "ethotype env lean SizeLimit.lean",
        ..EMPTY
    },
    Command {
        name: "add",
        summary: "Pin a catalog choice in ethotype.toml",
        usage: &["[-h] [--expect CID] DOMAIN/NAME"],
        about: "Resolve DOMAIN/NAME online, check the rule and save its CID and update source. \
                Only the reference is saved. Use ethotype fetch for an offline copy.",
        args: &[TRACKED, REVIEWED],
        examples: "ethotype add winterlock.app/right-to-exit\nethotype show right-to-exit",
        ..EMPTY
    },
    Command {
        name: "outdated",
        summary: "Compare saved choices with current catalogs",
        usage: &["[-h]"],
        about: "Read tracked domains online and print changes or removals. An empty result means \
                no tracked choice changed. Leaves ethotype.toml unchanged.",
        examples: "ethotype list\nethotype outdated",
        ..EMPTY
    },
    Command {
        name: "update",
        summary: "Adopt a reviewed property CID",
        usage: &["[-h] --expect CID DOMAIN/NAME"],
        about: "Review the new rule and its CID first. Replace a tracked choice in ethotype.toml \
                only if the domain still publishes that CID. Removed rules stay pinned.",
        args: &[TRACKED, REVIEWED.required()],
        examples: "ethotype outdated\nethotype show winterlock.app/right-to-exit\n\
                   # Set reviewed_cid to the property CID you just reviewed.\n\
                   ethotype update winterlock.app/right-to-exit --expect \"$reviewed_cid\"",
        ..EMPTY
    },
    Command {
        name: "publish",
        summary: "Publish a project, rule, catalog or proof to IPFS",
        usage: &[
            "[--expect CID] [--domain DOMAIN]",
            "property NAME",
            "catalog [FILE] [--domain DOMAIN]",
            "proof PROPERTY RUNTIME --lean FILE.lean [--using ...]",
        ],
        about: concat!(
            "With no subcommand, pin all rules and definitions from the current build \
             and publish the catalog. Its CID goes to stdout. Published data may be \
             publicly retrievable. ",
            publisher!()
        ),
        args: &[
            option("--domain", "DOMAIN", "Print a DNS or ENS record on stderr. No domain changes are made"),
            option("--expect", "CID", "Require a reviewed project catalog CID"),
        ],
        examples: "ethotype publish --domain example.org\nethotype help publish proof",
        nested: "kind",
        ..EMPTY
    },
    Command {
        name: "publish property",
        summary: "Pin one built rule",
        usage: &["[-h] NAME"],
        about: concat!(
            "Pin a built property and its definitions on IPFS and print its CID. Run ethotype build first. ",
            publisher!()
        ),
        args: &[place("NAME", "Local name in the built project")],
        examples: "ethotype publish property size-limit",
        ..EMPTY
    },
    Command {
        name: "publish catalog",
        summary: "Pin a catalog of property CIDs",
        usage: &["[-h] [--domain DOMAIN] [FILE]"],
        about: concat!(
            "Read a TOML catalog of existing CIDs, fetch and check the rules, pin the \
             catalog and rules on IPFS and print the catalog CID. ",
            publisher!()
        ),
        args: &[
            place("FILE", "Catalog TOML (default ethotype.toml)").optional(),
            option("--domain", "DOMAIN", "Print the DNS or ENS record on stderr without setting it"),
        ],
        examples: "ethotype publish catalog choices.toml --domain example.org",
        ..EMPTY
    },
    Command {
        name: "publish proof",
        summary: "Compile and index proof evidence",
        usage: &["[-h] --lean FILE.lean
                              [--using INDEX:PROPERTY [INDEX:PROPERTY ...]]
                              PROPERTY RUNTIME"],
        about: concat!(
            "First publish the rule. Compile trusted Lean source again, check the certificate, pin the proof on IPFS \
             and print the proof CID. Add the snapshot CID from stderr to indexes in your catalog file, \
             or share it via ETHOTYPE_INDEXES. \
             To accumulate proofs under a stable name, set ETHOTYPE_PUBLISH_INDEX to the name \
             from ethotype init --index. For a local certificate use ethotype prove. ",
            publisher!()
        ),
        args: &[
            PROPERTY,
            RUNTIME,
            option("--lean", "FILE.lean", "Trusted Lean source").required(),
            option(
                "--using",
                "INDEX:PROPERTY",
                "Premises in theorem order. 0 selects the target and 1 to 8 select declared code inputs",
            )
            .takes(Takes::Several),
        ],
        examples: "ethotype publish proof size-limit runtime.hex --lean Proof.lean",
        ..EMPTY
    },
];

/// The empty fields of most commands.
const EMPTY: Command =
    Command { name: "", summary: "", usage: &[], about: "", more: "", args: &[], examples: "", nested: "" };

/// Checked arguments. Options keep their dashes in the names.
pub struct Args {
    pub command: &'static Command,
    values: Vec<(&'static str, String)>,
    /// Options in front of a nested command.
    pub outer: Vec<(&'static str, String)>,
}

impl Args {
    pub fn all(&self, name: &str) -> Vec<String> {
        self.values.iter().filter(|(known, _)| *known == name).map(|(_, value)| value.clone()).collect()
    }

    pub fn get(&self, name: &str) -> Option<&str> {
        self.values.iter().find(|(known, _)| *known == name).map(|(_, value)| value.as_str())
    }

    pub fn has(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    /// The value of an argument that the parser requires.
    pub fn need(&self, name: &str) -> Result<&str> {
        self.get(name).ok_or_else(|| self.command.error(&format!("the following arguments are required: {name}")))
    }
}

impl Command {
    /// ethotype and the name.
    fn program(&self) -> String {
        format!("ethotype {}", self.name).trim_end().into()
    }

    fn usage(&self) -> String {
        let forms: Vec<_> = self.usage.iter().map(|form| format!("{} {form}", self.program())).collect();
        format!("usage: {}", forms.join("\n       "))
    }

    /// Wrong usage of this command. Nothing was checked, so this is no verdict.
    pub fn error(&self, text: &str) -> Error {
        let program = self.program();
        Error::new(Kind::Usage, format!("{}\n{program}: {text}\nTry {program} --help", self.usage()))
    }

    /// The nested commands with their short names.
    fn children(&'static self) -> impl Iterator<Item = (&'static str, &'static Command)> {
        COMMANDS.iter().filter_map(|command| match command.name.split_once(' ') {
            Some((parent, name)) => (parent == self.name).then_some((name, command)),
            None => self.name.is_empty().then_some((command.name, command)),
        })
    }

    /// ethotype help COMMAND
    pub fn page(&'static self) -> String {
        let shown = |positional| self.args.iter().filter(move |arg| !arg.hidden && arg.positional() == positional);
        let names: Vec<_> = self.children().map(|(name, _)| name).collect();
        let choices = if names.is_empty() { String::new() } else { format!("{{{}}}", names.join(",")) };
        let headers = shown(true).chain(shown(false)).map(Arg::header);
        let longest = headers.chain(["-h, --help".into(), choices.clone()]).map(|header| header.len()).max();
        let column = COLUMN.min(longest.unwrap_or(0) + 4);
        let list = |args: &mut dyn Iterator<Item = &Arg>| -> String {
            args.map(|arg| item(2, &arg.header(), arg.help, column)).collect()
        };
        let nested = iter::once(item(2, &choices, "", column))
            .chain(self.children().map(|(name, command)| item(4, name, command.summary, column)))
            .collect::<String>();
        let help = item(2, "-h, --help", "show this help message and exit", column);
        let mut sections = vec![self.usage(), wrap(self.about, WIDTH - 1).join("\n"), self.more.into()];
        let mut section = |title: &str, body: String| {
            if !body.is_empty() {
                sections.push(format!("{title}\n{}", body.trim_end()));
            }
        };
        section("positional arguments:", if self.name.is_empty() { nested.clone() } else { list(&mut shown(true)) });
        section("options:", help + &list(&mut shown(false)));
        if !self.name.is_empty() && !names.is_empty() {
            section("Publish one item:", nested);
        }
        section("Examples", self.examples.lines().map(|line| format!("  {line}\n")).collect());
        sections.retain(|section| !section.is_empty());
        sections.join("\n\n") + "\n"
    }

    fn option(&self, text: &str) -> Option<(&Arg, Option<String>)> {
        let (name, given) = match text.split_once('=') {
            Some((name, value)) => (name, Some(value.into())),
            None => (text, None),
        };
        self.args.iter().find(|arg| !arg.positional() && arg.name == name).map(|arg| (arg, given))
    }

    /// Whether this cannot be a value.
    fn dashed(&self, text: &str) -> bool {
        text == "--" || text.starts_with("-h") || self.option(text).is_some() || unknown_option(text)
    }

    /// Read what follows the name of this command. None if the user asked for help. extra receives what nobody expects.
    fn read(&'static self, argv: &[String], extra: &mut Vec<String>) -> Result<Option<Args>> {
        let mut found = Args { command: self, values: vec![], outer: vec![] };
        let mut places = self.args.iter().filter(|arg| arg.positional()).peekable();
        let mut rest = argv;
        let mut options = true; // Until a -- ends them.
        while let [text, tail @ ..] = rest {
            rest = tail;
            if options && text == "--" {
                // In front of a nested command it is no separator. Never publish because of a stray one.
                match (self.nested, rest) {
                    ("", _) => options = false,
                    (_, []) => extra.push(text.clone()),
                    _ => return Err(self.unexpected(self.nested, text, self.children().map(|(name, _)| name))),
                }
            } else if options && (text.starts_with("-h") || text.split('=').next() == Some("--help")) {
                if let Some((_, given)) = text.split_once('=').filter(|(name, _)| ["-h", "--help"].contains(name)) {
                    return Err(self.error(&format!("argument -h/--help: ignored explicit argument '{given}'")));
                }
                crate::sys::out(&self.page())?;
                return Ok(None);
            } else if let Some((arg, given)) = self.option(text).filter(|_| options) {
                let following = rest.iter().take_while(|text| !self.dashed(text)).count();
                let count = match (arg.takes, &given) {
                    (Takes::Nothing, Some(given)) => {
                        return Err(self.error(&format!("argument {}: ignored explicit argument '{given}'", arg.name)));
                    }
                    (Takes::Nothing, None) | (_, Some(_)) => 0,
                    (Takes::Several, None) => following,
                    (_, None) => following.min(1),
                };
                if arg.takes != Takes::Nothing && given.is_none() && count == 0 {
                    let count = if arg.takes == Takes::Several { "at least one argument" } else { "one argument" };
                    return Err(self.error(&format!("argument {}: expected {count}", arg.name)));
                }
                let (taken, tail) = rest.split_at(count);
                rest = tail;
                let values = match given {
                    Some(given) => vec![given],
                    None if count == 0 => vec![String::new()],
                    None => taken.to_vec(),
                };
                if arg.takes != Takes::Each {
                    found.values.retain(|(name, _)| *name != arg.name); // The last one counts.
                }
                self.add(&mut found, arg, values)?;
            } else if options && unknown_option(text) {
                extra.push(text.clone());
            } else if !self.nested.is_empty() {
                let Some((_, command)) = self.children().find(|(name, _)| name == text) else {
                    return Err(self.unexpected(self.nested, text, self.children().map(|(name, _)| name)));
                };
                let inner = command.read(rest, extra)?;
                return Ok(inner.map(|mut args| {
                    args.outer.append(&mut found.values);
                    args
                }));
            } else if let Some(arg) = places.next_if(|arg| arg.takes != Takes::Several).or(places.peek().copied()) {
                let choice = arg.value.trim_matches(['{', '}']);
                if arg.value != choice && text != choice {
                    return Err(self.unexpected(arg.name, text, [choice].into_iter()));
                }
                self.add(&mut found, arg, vec![text.clone()])?;
            } else {
                extra.push(text.clone());
            }
        }
        let missing = self.args.iter().filter(|arg| arg.required && !found.has(arg.name)).map(|arg| arg.name);
        let missing: Vec<_> = missing.chain((self.name.is_empty()).then_some(self.nested)).collect();
        if !missing.is_empty() {
            return Err(self.error(&format!("the following arguments are required: {}", missing.join(", "))));
        }
        Ok(Some(found))
    }

    fn unexpected(&self, name: &str, text: &str, known: impl Iterator<Item = &'static str>) -> Error {
        let known: Vec<_> = known.map(|name| format!("'{name}'")).collect();
        self.error(&format!("argument {name}: invalid choice: '{text}' (choose from {})", known.join(", ")))
    }

    fn add(&self, found: &mut Args, arg: &Arg, values: Vec<String>) -> Result {
        let other = self.args.iter().find(|other| other.exclusive && other.name != arg.name && found.has(other.name));
        if let Some(other) = other.filter(|_| arg.exclusive) {
            return Err(self.error(&format!("argument {}: not allowed with argument {}", arg.name, other.name)));
        }
        found.values.extend(values.into_iter().map(|value| (arg.name, value)));
        Ok(())
    }
}

/// Negative numbers and texts with a space are values, everything else with a dash looks like an option.
fn unknown_option(text: &str) -> bool {
    let digits = |part: &str| part.bytes().all(|c| c.is_ascii_digit());
    let number = |rest: &str| match rest.split_once('.') {
        Some((whole, part)) => digits(whole) && !part.is_empty() && digits(part),
        None => digits(rest),
    };
    text.strip_prefix('-').is_some_and(|rest| !rest.is_empty() && !rest.contains(' ') && !number(rest))
}

/// Break lines like Python's textwrap, also after a hyphen between two letters on each side.
fn wrap(text: &str, width: usize) -> Vec<String> {
    let mut lines: Vec<String> = vec![];
    for word in text.split_whitespace() {
        let letters = |part: &[u8]| part.len() == 2 && part.iter().all(u8::is_ascii_alphabetic);
        let bytes = word.as_bytes();
        let breaks = (2..bytes.len().saturating_sub(2))
            .filter(|&i| bytes[i] == b'-' && letters(&bytes[i - 2..i]) && letters(&bytes[i + 1..i + 3]))
            .map(|i| i + 1);
        let mut start = 0;
        for end in breaks.chain([word.len()]) {
            let space = if start == 0 { " " } else { "" };
            match lines.last_mut() {
                Some(line) if line.len() + space.len() + end - start <= width => {
                    line.push_str(space);
                    line.push_str(&word[start..end]);
                }
                _ => lines.push(word[start..end].into()),
            }
            start = end;
        }
    }
    lines
}

/// One entry in a list of arguments. A long name gets its own line.
fn item(indent: usize, header: &str, help: &str, column: usize) -> String {
    let head = format!("{:indent$}{header}", "");
    let gap = format!("\n{:column$}", "");
    let lines = wrap(help, WIDTH - column).join(&gap);
    match head.len() + 2 {
        _ if help.is_empty() => format!("{head}\n"),
        width if width <= column => format!("{head:column$}{lines}\n"),
        _ => format!("{head}{gap}{lines}\n"),
    }
}

/// The command with this full name. Only for names in the table.
pub fn find(name: &str) -> &'static Command {
    COMMANDS.iter().find(|command| command.name == name).unwrap_or(&ROOT)
}

pub fn introduction() -> String {
    let commands: String =
        ROOT.children().map(|(name, command)| format!("  {name:<10} {}\n", command.summary)).collect();
    format!(
        "Ethotype  ·  Proof-carrying contracts\n{PURPOSE}\n\nUsage  ethotype COMMAND [OPTIONS]\n\
         New here? Try ethotype list winterlock.app or ethotype help tutorial.\n\n{commands}\n\
         Try ethotype help COMMAND for examples or man ethotype for details."
    )
}

/// The arguments of a command to run. None if this already answered, for example with help.
pub fn parse(argv: &[String]) -> Result<Option<Args>> {
    let words: Vec<&str> = argv.iter().map(String::as_str).collect();
    match words[..] {
        ["--version"] => say!("{}", display::version()),
        [] | ["-h" | "--help" | "help"] | ["help", "-h" | "--help"] => say!("{}", introduction()),
        ["help", "tutorial"] => say!("{TUTORIAL}"),
        ["help", ref topic @ ..] => {
            let name = topic.join(" ");
            let Some(command) = COMMANDS.iter().find(|command| command.name == name) else {
                let topics = iter::once("tutorial").chain(COMMANDS.iter().map(|command| command.name));
                let hint = suggestion(&name, topics);
                return Err(
                    ROOT.error(&format!("Unknown help topic {name}.{hint} Run ethotype help to list commands."))
                );
            };
            crate::sys::out(&command.page())?;
        }
        [name, ..] if !name.starts_with('-') && !ROOT.children().any(|(known, _)| known == name) => {
            let hint = suggestion(name, ROOT.children().map(|(known, _)| known));
            return Err(ROOT.error(&format!("Unknown command {name}.{hint}")));
        }
        _ => {
            let mut extra = vec![];
            let args = ROOT.read(argv, &mut extra)?;
            if args.is_some() && !extra.is_empty() {
                return Err(ROOT.error(&format!("unrecognized arguments: {}", extra.join(" "))));
            }
            return Ok(args);
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(args: &[&str]) -> Result<Option<Args>> {
        parse(&args.iter().map(|arg| arg.to_string()).collect::<Vec<_>>())
    }

    /// The words of an example, without a redirection.
    fn words(line: &str) -> Vec<String> {
        let (mut words, mut quote, mut open) = (Vec::<String>::new(), None, false);
        for c in line.chars() {
            if c == ' ' && quote.is_none() {
                open = false;
                continue;
            }
            if !open {
                words.push(String::new());
                open = true;
            }
            match quote {
                Some(end) if end == c => quote = None,
                None if c == '"' || c == '\'' => quote = Some(c),
                _ => words.last_mut().unwrap().push(c),
            }
        }
        words.into_iter().take_while(|word| word != ">").collect()
    }

    #[test]
    fn help_is_consistent() {
        let (page, intro) = (crate::manual::render(), introduction());
        assert!(intro.lines().count() <= 24 && intro.contains("ethotype help tutorial"));
        for command in &COMMANDS {
            let help = command.page();
            assert!(page.contains(&format!(".SS \"ethotype {}\"", command.name)));
            let parent = if command.name.contains(' ') { find("publish").page() } else { intro.clone() };
            assert!(parent.contains(command.summary), "{}", command.name);
            assert!(help.lines().all(|line| line.chars().count() <= 80), "{help}");
            assert!(!command.about.is_empty() && help.contains("\nExamples\n"), "{help}");
        }
        assert!(TUTORIAL.lines().all(|line| line.chars().count() <= 80));
    }

    #[test]
    fn examples_can_be_run() {
        let mut count = 0;
        for command in &COMMANDS {
            let help = command.page();
            let (_, examples) = help.split_once("\nExamples\n").unwrap();
            for line in examples.lines().filter_map(|line| line.trim().strip_prefix("ethotype ")) {
                let words = words(line);
                if words[0] == "help" {
                    let topic = words[1..].join(" ");
                    assert!(COMMANDS.iter().any(|known| known.name == topic), "{line}");
                } else {
                    let args = parse(&words).unwrap_or_else(|err| panic!("{line}\n{err}"));
                    assert!(args.is_some(), "{line}");
                }
                count += 1;
            }
        }
        assert!(count > 30, "{count}");
    }

    #[test]
    fn options_have_no_fixed_place() {
        for args in [
            &["check", "rule", "x.hex", "--proof=p", "--json"][..],
            &["check", "--json", "--proof", "p", "rule", "x.hex"],
            &["check", "rule", "--proof", "p", "x.hex", "--json"],
            &["check", "--json", "--proof=p", "--", "rule", "x.hex"],
        ] {
            let args = read(args).unwrap().unwrap();
            assert_eq!((args.command.name, args.all("inputs")), ("check", vec!["rule".into(), "x.hex".into()]));
            assert_eq!((args.get("--proof"), args.has("--json"), args.has("--local")), (Some("p"), true, false));
        }
        let args = read(&["evaluate", "a", "b", "--expect=c=d", "--input", "x=1", "--input=y=2"]).unwrap().unwrap();
        assert_eq!((args.get("--expect"), args.all("--input")), (Some("c=d"), vec!["x=1".into(), "y=2".into()]));
        let args = read(&["publish", "--domain", "a.b", "property", "x"]).unwrap().unwrap();
        assert_eq!((args.command.name, args.outer.len(), args.get("--domain")), ("publish property", 1, None));
        assert_eq!(read(&["id", "--", "--json"]).unwrap().unwrap().get("PROPERTY"), Some("--json"));
    }

    #[test]
    fn wrong_usage() {
        for (args, text) in [
            (&["chek", "x", "y"][..], "Unknown command chek. Did you mean check?\n"),
            (&["frobnicate"], "Unknown command frobnicate.\n"),
            (&["help", "init", "--local"], "Unknown help topic init --local."),
            (&["check", "--js"], "unrecognized arguments: --js\n"),
            (&["list", "x", "y"], "unrecognized arguments: y\n"),
            (&["list", "x", "--all"], "not allowed with"),
            (&["show"], "the following arguments are required: PROPERTY\n"),
            (&["check", "a", "b", "--proof"], "argument --proof: expected one argument\n"),
            (&["check", "a", "b", "--json=1"], "argument --json: ignored explicit argument '1'\n"),
            (&["--unknown"], "the following arguments are required: cmd\n"),
            (&[""], "Unknown command ."),
            (&["publish", "--"], "unrecognized arguments: --\n"),
            (&["publish", "--domain", "a.b", "--", "catalog"], "invalid choice: '--'"),
        ] {
            let err = read(args).err().unwrap_or_else(|| panic!("{args:?}"));
            assert_eq!(err.kind, Kind::Usage);
            assert!(err.text.starts_with("usage: ethotype") && err.text.contains(text), "{args:?}\n{err}");
            assert!(err.text.ends_with(" --help"), "{err}");
        }
    }
}
