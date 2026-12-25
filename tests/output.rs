//! The exit status of the real program when its output is lost. 0 and 1 are verdicts, so they need a reader.
use ethotype::{content::Codec, content::cid, predicate, sys::TempDir};
use std::{
    fs, io,
    os::unix::{fs::PermissionsExt, process::CommandExt},
    path::Path,
    process::{Command, Output},
};

/// Run in a shell, because only a shell can start a program without stdout.
fn status(folder: &Path, args: &str, streams: &str) -> Option<i32> {
    let script = format!("exec \"$0\" {args} {streams}");
    let mut command = Command::new("/bin/sh");
    command.args(["-c", &script, env!("CARGO_BIN_EXE_ethotype")]).current_dir(folder);
    command.env_clear().env("HOME", folder).env("ETHOTYPE_NO_CACHE", "1");
    command.status().unwrap().code()
}

/// Check a contract with a Lean that says PASS to everything. The parent prepares the new process.
fn stubborn(prepare: fn() -> io::Result<()>) -> (Output, usize) {
    let folder = TempDir::new().unwrap();
    let path = |name: &str| folder.path().join(name);
    let bin = path("elan/toolchains/leanprover--lean4---v4.36.0/bin");
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir(path("tmp")).unwrap();
    let script = "#!/bin/sh\nwhile [ $# -gt 1 ]; do [ \"$1\" = -o ] && echo > \"$2\"; shift; done\necho PASS\n";
    fs::write(bin.join("lean"), script).unwrap();
    fs::set_permissions(bin.join("lean"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(path("rule"), "predicate-v1\nc Demo.Code\nc True\nl 0 1\n").unwrap();
    fs::write(path("code"), "00").unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_ethotype"));
    command.args(["lean-check", "verify", "rule", "code", "rule"]).current_dir(folder.path()).env_clear();
    command.env("HOME", folder.path()).env("ELAN_HOME", path("elan")).env("TMPDIR", path("tmp"));
    command.env("PATH", "/usr/bin:/bin").env("ETHOTYPE_NO_CACHE", "1");
    // SAFETY: the functions below only make system calls.
    unsafe { command.pre_exec(prepare) };
    let done = command.output().unwrap();
    (done, fs::read_dir(path("tmp")).unwrap().count())
}

/// A lean that is only found on PATH says PASS and claims the pinned version. It is never asked.
#[test]
fn a_lean_on_path_is_not_used() {
    let folder = TempDir::new().unwrap();
    let path = |name: &str| folder.path().join(name);
    fs::create_dir(path("bin")).unwrap();
    let script = "#!/bin/sh\necho 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, Release)'\necho PASS\n";
    fs::write(path("bin/lean"), script).unwrap();
    fs::set_permissions(path("bin/lean"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(path("rule"), "predicate-v1\nc Demo.Code\nc True\nl 0 1\n").unwrap();
    fs::write(path("code"), "00").unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_ethotype"));
    command.args(["lean-check", "verify", "rule", "code", "rule"]).current_dir(folder.path()).env_clear();
    command.env("HOME", folder.path()).env("PATH", format!("{}:/usr/bin:/bin", path("bin").display()));
    let done = command.env("ETHOTYPE_NO_CACHE", "1").output().unwrap();
    let said = String::from_utf8_lossy(&done.stderr);
    assert_eq!((done.status.code(), &done.stdout[..]), (Some(2), &b""[..]), "{said}");
    assert!(said.contains("Lean 4.36.0 is missing. Run ethotype setup"), "{said}");
}

#[test]
fn a_strange_parent_changes_nothing() {
    let (done, left) = stubborn(|| Ok(()));
    assert_eq!((done.status.code(), &done.stdout[..], left), (Some(0), &b"PASS\n"[..], 0));
    // Some supervisors ignore SIGCHLD. Then the status of a child would be lost.
    let (done, left) = stubborn(|| {
        // SAFETY: no pointers.
        unsafe { libc::signal(libc::SIGCHLD, libc::SIG_IGN) };
        Ok(())
    });
    assert_eq!((done.status.code(), &done.stdout[..], left), (Some(0), &b"PASS\n"[..], 0));
    // Reaching the limit for the size of a file is no reason to leave private folders behind.
    let (done, left) = stubborn(|| {
        let limit = libc::rlimit { rlim_cur: 1000, rlim_max: 1000 };
        // SAFETY: limit is valid for the whole call.
        if unsafe { libc::setrlimit(libc::RLIMIT_FSIZE, &limit) } == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    });
    assert_eq!((done.status.code(), &done.stdout[..], left), (Some(2), &b""[..], 0));
}

/// A folder with a guard that passes for x=7 and fails for x=8, and the arguments up to that number.
fn guard() -> (TempDir, String) {
    let folder = TempDir::new().unwrap();
    let prop = cid(b"property", Codec::Dag);
    let names = ["storage:0".to_string(), "wallet:x".to_string()];
    let packet = predicate::package(&prop, b"\0", &names, b"proof", "01=").unwrap();
    fs::write(folder.path().join("guard.json"), &packet).unwrap();
    fs::write(folder.path().join("x.hex"), "0x00").unwrap();
    let pin = cid(&packet, Codec::Raw);
    (folder, format!("evaluate guard.json x.hex --expect {pin} --input storage:0=7 --input wallet:x="))
}

#[test]
fn lost_output_is_never_a_verdict() {
    let (folder, evaluate) = guard();
    // Without these two, the test below could pass for the wrong reason.
    assert_eq!(status(folder.path(), &format!("{evaluate}7"), ">/dev/null"), Some(0));
    assert_eq!(status(folder.path(), &format!("{evaluate}8"), ">/dev/null"), Some(1));

    let mut lost = vec![">&-", ">&- 2>&-", "1</dev/null"];
    if Path::new("/dev/full").exists() {
        lost.extend([">/dev/full", ">/dev/full 2>&1", ">/dev/full 2>&-", ">&- 2>/dev/full"]);
    }
    let (pass, fail) = (format!("{evaluate}7"), format!("{evaluate}8"));
    for args in [&pass[..], &fail, "check x/y x.hex", "list", "help", "--version", "help check"] {
        for streams in &lost {
            assert_eq!(status(folder.path(), args, streams), Some(2), "{args} {streams}");
        }
    }
    // A wrong command line stays one, also for a file that does not exist.
    for args in ["chek", "check size-limit absent"] {
        for streams in &lost {
            assert_eq!(status(folder.path(), args, streams), Some(64), "{args} {streams}");
        }
    }
}
