#!/usr/bin/env node
"use strict";
// Start the program from the package for this platform.
// Exit status 1 means FAIL, a proved negative verdict. Any problem here must exit with 2.
const UNKNOWN = 2;

function stop(message) {
  process.stderr.write(`ERROR ${message}\n`);
  process.exit(UNKNOWN);
}
process.on("uncaughtException", (err) => stop(err.message));

const { spawn } = require("node:child_process");
const path = require("node:path");

const target = `${process.platform}-${process.arch}`;
const supported = Object.keys(require("../package.json").optionalDependencies);

function program() {
  if (!supported.includes(`ethotype-${target}`)) {
    const names = supported.map((name) => name.replace("ethotype-", "")).join(", ");
    stop(`Ethotype does not support ${target} yet. Supported: ${names}. On Windows, use WSL.`);
  }
  try {
    return path.join(path.dirname(require.resolve(`ethotype-${target}/package.json`)), "bin", "ethotype");
  } catch {
    return stop("The program for this platform is missing. Reinstall with npm install -g ethotype, " +
                "without --omit=optional.");
  }
}

// Listen before starting the child, so that a signal can never leave it running alone.
let child;
// The terminal already sends Ctrl-C to the child. Pass it on only if the child did not get it.
process.on("SIGINT", () => setTimeout(() => child.kill("SIGINT"), 1000).unref());
for (const signal of ["SIGTERM", "SIGHUP"]) process.on(signal, () => child.kill(signal));

const failed = (err) => stop(`Could not start Ethotype (${err.message}). Reinstall it with npm install -g ethotype.`);
try {
  child = spawn(program(), process.argv.slice(2),
                { stdio: ["inherit", "inherit", "inherit", "pipe"], env: { ...process.env, ETHOTYPE_STATUS_FD: "3" } });
} catch (err) {
  failed(err); // macOS reports a damaged program here, Linux below.
}
let reported = "";
child.stdio[3].on("data", (data) => { reported += data; });
child.stdio[3].on("error", () => {});
child.on("error", failed);
child.on("close", (code, signal) => {
  // A damaged program can also exit with 0 or 1. Those are verdicts only if Ethotype says so itself.
  if (!signal && reported !== String(code)) {
    stop("Ethotype ended unexpectedly. Reinstall it with npm install -g ethotype.");
  }
  if (!signal) process.exit(code);
  process.removeAllListeners(signal);
  process.kill(process.pid, signal);
  setTimeout(() => process.exit(UNKNOWN), 1000);
});
