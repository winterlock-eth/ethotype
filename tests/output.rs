//! The exit status of the real program when its output is lost. 0 and 1 are verdicts, so they need a reader.
use ethotype::{content::Codec, content::cid, predicate, sys::TempDir};
use std::{fs, path::Path, process::Command};

/// Run in a shell, because only a shell can start a program without stdout.
fn status(folder: &Path, args: &str, streams: &str) -> Option<i32> {
    let script = format!("exec \"$0\" {args} {streams}");
    let mut command = Command::new("/bin/sh");
    command.args(["-c", &script, env!("CARGO_BIN_EXE_ethotype")]).current_dir(folder);
    command.env_clear().env("HOME", folder).env("ETHOTYPE_NO_CACHE", "1");
    command.status().unwrap().code()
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

    let mut lost = vec![">&-", ">&- 2>&-"];
    if Path::new("/dev/full").exists() {
        lost.extend([">/dev/full", ">/dev/full 2>&1", ">/dev/full 2>&-", ">&- 2>/dev/full"]);
    }
    let (pass, fail) = (format!("{evaluate}7"), format!("{evaluate}8"));
    for args in
        [&pass[..], &fail, "check x/y x.hex", "check size-limit absent", "list", "help", "--version", "help check"]
    {
        for streams in &lost {
            assert_eq!(status(folder.path(), args, streams), Some(2), "{args} {streams}");
        }
    }
    for streams in &lost {
        assert_eq!(status(folder.path(), "chek", streams), Some(64), "{streams}");
    }
}
