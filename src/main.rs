//! Status 0 can mean PASS and 1 means FAIL, so everything unexpected must end with 2.
use ethotype::{cli, sys};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn main() {
    let args: Vec<String> = std::env::args_os().skip(1).map(|arg| arg.to_string_lossy().into_owned()).collect();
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
    sys::handle_signals(report);
    let status = catch_unwind(AssertUnwindSafe(|| cli::run(&args))).unwrap_or_else(|_| {
        sys::progress("ERROR This is a bug in Ethotype. Please report it.");
        2
    });
    report(status);
    std::process::exit(status);
}
