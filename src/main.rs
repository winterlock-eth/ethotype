//! Status 0 can mean PASS and 1 means FAIL, so everything unexpected must end with 2.
use ethotype::{cli, sys};
use std::panic::catch_unwind;

fn main() {
    // One line instead of Rust's own report. The text of a panic can contain anything, so it stays inside the line.
    std::panic::set_hook(Box::new(|info| {
        let place = info.location().map_or(String::new(), |place| format!(" ({}:{})", place.file(), place.line()));
        let text = info.payload_as_str().unwrap_or("no details").escape_debug().to_string();
        sys::progress(&format!("ERROR This is a bug in Ethotype. Please report it.{place} {text}"));
    }));
    // The npm launcher believes 0 or 1 only if it also hears it from here.
    let reports = std::env::var("ETHOTYPE_STATUS_FD").as_deref() == Ok("3");
    // SAFETY: no other thread exists yet. Children must not report a status themselves.
    unsafe { std::env::remove_var("ETHOTYPE_STATUS_FD") };
    if reports {
        sys::protect_report();
    }
    let report = move |status: i32| {
        if reports {
            sys::report(status)
        }
    };
    let status = catch_unwind(|| {
        sys::handle_signals(report);
        let args: Result<Vec<String>, _> = std::env::args_os().skip(1).map(|arg| arg.into_string()).collect();
        match args {
            Ok(args) => cli::run(&args),
            // A changed name could mean another file.
            Err(arg) => {
                sys::progress(&format!("ERROR The argument {arg:?} is no valid UTF-8."));
                2
            }
        }
    })
    .unwrap_or(2);
    report(status);
    std::process::exit(status);
}
