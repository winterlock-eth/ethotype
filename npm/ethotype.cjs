#!/usr/bin/env node
"use strict";
// Start the Python command with the runtime from the package for this platform.
// Exit status 1 means FAIL, a proved negative verdict. Any problem here must exit with 2.
const UNKNOWN = 2;

function stop(message) {
  process.stderr.write(`ERROR ${message}\n`);
  process.exit(UNKNOWN);
}
process.on("uncaughtException", (err) => stop(err.message));

const { spawn } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const tls = require("node:tls");

const target = `${process.platform}-${process.arch}`;
const supported = Object.keys(require("../package.json").optionalDependencies);

function runtime() {
  if (!supported.includes(`ethotype-${target}`)) {
    const names = supported.map((name) => name.replace("ethotype-", "")).join(", ");
    stop(`Ethotype does not support ${target} yet. Supported: ${names}. On Windows, use WSL.`);
  }
  try {
    return path.dirname(require.resolve(`ethotype-${target}/package.json`));
  } catch {
    if (process.platform === "linux" && !process.report.getReport().header.glibcVersionRuntime) {
      stop("Ethotype needs a Linux system with glibc, such as Debian, Ubuntu or Fedora. " +
           "Lean does not run on Alpine.");
    }
    return stop("The runtime for this platform is missing. Reinstall with npm install -g ethotype, " +
                "without --omit=optional.");
  }
}

function certificates(env) {
  // The bundled Python looks in /etc/ssl only. Other systems, and small containers, need a hint.
  if (env.SSL_CERT_FILE || env.SSL_CERT_DIR) return {};
  const standard = ["/etc/ssl/certs/ca-certificates.crt", "/etc/ssl/cert.pem"];
  if (standard.some((file) => fs.existsSync(file))) return {};
  const other = ["/etc/pki/tls/certs/ca-bundle.crt", "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",
                 "/etc/ssl/ca-bundle.pem"].find((file) => fs.existsSync(file));
  if (other) return { SSL_CERT_FILE: other };
  // No system certificates at all. Use the ones npm itself just used to download this package.
  if (!path.isAbsolute(os.homedir())) return {};
  const folder = path.join(os.homedir(), ".cache", "ethotype");
  const file = path.join(folder, `node-${process.versions.node}-roots.pem`);
  try {
    if (!fs.existsSync(file)) {
      fs.mkdirSync(folder, { recursive: true, mode: 0o700 });
      const staged = `${file}.${process.pid}`;
      fs.writeFileSync(staged, tls.rootCertificates.join("\n") + "\n", { mode: 0o600 });
      fs.renameSync(staged, file);
    }
    return { SSL_CERT_FILE: file };
  } catch {
    return {};  // Offline commands still work. A download will report the certificate problem.
  }
}

const root = runtime();
const env = { ...process.env, ...certificates(process.env), ETHOTYPE_STATUS_FD: "3" };
const main = path.join(__dirname, "..", "lib", "ethotype", "__main__.py");
// Listen before starting the child, so that a signal can never leave it running alone.
let child;
// The terminal already sends Ctrl-C to the child. Pass it on only if the child did not get it.
process.on("SIGINT", () => setTimeout(() => child.kill("SIGINT"), 1000).unref());
for (const signal of ["SIGTERM", "SIGHUP"]) process.on(signal, () => child.kill(signal));

const failed = (err) => stop(`Could not start Ethotype (${err.message}). Reinstall it with npm install -g ethotype.`);
try {
  child = spawn(path.join(root, "python", "bin", "python3.14"), ["-IB", main, ...process.argv.slice(2)],
                { stdio: ["inherit", "inherit", "inherit", "pipe"], env });
} catch (err) {
  failed(err); // macOS reports a damaged program here, Linux below.
}
let reported = "";
child.stdio[3].on("data", (data) => { reported += data; });
child.stdio[3].on("error", () => {});
child.on("error", failed);
child.on("close", (code, signal) => {
  // A damaged runtime can also exit with 0 or 1. Those are verdicts only if Ethotype says so itself.
  if (!signal && reported !== String(code) && [0, 1, 126, 127].includes(code)) {
    stop("Ethotype ended unexpectedly. Reinstall it with npm install -g ethotype.");
  }
  if (!signal) process.exit(code);
  process.removeAllListeners(signal);
  process.kill(process.pid, signal);
  setTimeout(() => process.exit(UNKNOWN), 1000);
});
