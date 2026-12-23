# First visit to Winterlock with pcc

_Record of the preview, when the command was still called `pcc`._

I expected to list the rules, read what one promises in everyday language and save the exact rule I had just read. I was comfortable with redirection and had no working knowledge of Lean or IPFS. I used the installed `pcc` in an interactive Bash terminal in a fresh directory with a working IPFS node and DNS resolver. I didn't test installation, DNS defaults or an offline restart.

## First try

* `pcc --help` put authoring first. The Inspect section was easy to spot, and the line about copying a name from the listing settled how to spell a property. I skipped init.
* `pcc list winterlock.app` quickly printed a catalog ID and three full names, each with another long ID. I found restore-both-keys, right-to-exit and safe-implementation. I chose right-to-exit because I wanted to know what I could leave. I didn't yet know whether this concerned withdrawing funds or changing wallets.
* `pcc show winterlock.app/right-to-exit` displayed the catalog and property IDs, then “Loading the property and rendering Lean…” and a noticeable wait. The result included `Exit.Policy code 172800#256` and an expansion into ExitWithin, NoOutsiderWrites and PreservesTime. I could guess there was a time limit. I couldn't tell the units, what #256 meant, who could exit, what they could do or why the two other conditions mattered. I also saw the property ID twice and a Definitions ID. I didn't know which ID would give me a complete copy.
* `time pcc add winterlock.app/right-to-exit` printed the two IDs up front. It took 21.909 seconds overall in this environment. I typed my next commands while it was still busy. The last line was just the short name and ID. I had to check what was saved.
* `ls -la`, `cat pcc.toml`, `pcc list` and `pcc id right-to-exit` confirmed a new 128-byte file with a name, source domain and fixed property ID. It worked in an empty directory. I had a bookmark but still wanted a copy I could read tomorrow.

## Where the guides helped

While waiting for add I consulted the public README, CATALOGS.md, EXIT.md and related documentation. The README's right-to-exit section made the rule click. In this example, can the owner switch the implementation within 48 hours even if the vendor disappears? EXIT.md explains that the address stays the same and a vendor veto can prevent this switch indefinitely. The number is 172,800 seconds encoded in a 256-bit word. This is a rule about the modeled controller. I didn't check any deployed contract.

CATALOGS.md explained the difference between saving a short name and downloading the linked parts. I used the saved name so that all downloads addressed the same version, `bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4`.

* `pcc fetch right-to-exit` clearly reported 99 bytes, “No file saved” and how to redirect. `pcc fetch right-to-exit > exit.cbor` followed by `wc -c exit.cbor` confirmed 99 bytes. Only the guide made it clear that this was a descriptor.
* `pcc fetch --predicate right-to-exit > exit.expr` and `pcc fetch --definitions right-to-exit > definitions.ndjson` succeeded. `wc -c exit.expr definitions.ndjson` reported 194 and 1,298,108 bytes respectively. I saved these as inspection copies. I didn't establish that pcc could import them or run from them offline.
* `time pcc show right-to-exit > exit.txt`, `cat exit.txt` and `wc -c exit.txt` gave me a 354-byte readable record of the Lean expression, expansion and two IDs. Progress stayed in the terminal. Even with the saved name, this took 35.135 seconds on this machine. Timings reflect a single run in a shared environment.

## Suggestions in order of value

1. Give readers a way to get from the expression to the intended promise. For this example, a clearly attributed explanation or link to the matching guide beside the expression would have answered my biggest question. Include the actor, action, 48-hour limit and missing vendor. Keep the formal expression visible. A short description in the listing would help me choose a rule.
2. Say exactly what I kept. On successful add, confirm the path and that the name refers to a fixed version. On interactive fetch of a property, call the 99 bytes a descriptor and point to the predicate and definitions commands. Include the simple `pcc show right-to-exit > exit.txt` option in the guide for people who want to reread it.
3. Give feedback during the wait for add, especially after printing the IDs. Say what is still in progress. For long renders, a short status update after several seconds would help me decide whether to wait.

## Keep

The full names in the listing paste straight into show and add. The local name worked everywhere I tried it and didn't require project setup. The interactive fetch message gave a concrete next step and prevented binary output in my terminal. The README's question and the controller examples in EXIT.md did the best job of explaining why anyone would want this rule.
