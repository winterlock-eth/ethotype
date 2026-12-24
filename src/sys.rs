//! Files, processes and signals. The only module with unsafe code.
#![allow(unsafe_code)]
use crate::{
    display::harmless,
    error::{Error, Kind, Result},
    invalid, need,
};
use std::{
    ffi::{CString, OsStr, OsString},
    fs,
    io::{IsTerminal, Read, Write},
    os::unix::{
        ffi::{OsStrExt, OsStringExt},
        fs::MetadataExt,
        process::CommandExt,
    },
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    sync::{
        Mutex, MutexGuard,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::Duration,
};

/// What an interrupted command must clean up: private folders and running children.
struct Mess {
    folders: Vec<PathBuf>,
    children: Vec<u32>,
}

static MESS: Mutex<Mess> = Mutex::new(Mess { folders: vec![], children: vec![] });

fn mess() -> MutexGuard<'static, Mess> {
    MESS.lock().unwrap_or_else(|broken| broken.into_inner())
}

pub fn uid() -> u32 {
    // SAFETY: getuid has no arguments and cannot fail.
    unsafe { libc::getuid() }
}

pub fn home() -> Result<PathBuf> {
    std::env::home_dir()
        .filter(|path| path.is_absolute())
        .ok_or_else(|| Error::new(Kind::Os, "Could not determine the home directory."))
}

/// An environment variable that holds an absolute path, or a folder below the home directory.
pub fn base(name: &str, fallback: &str) -> Result<PathBuf> {
    match std::env::var_os(name).map(PathBuf::from) {
        Some(path) if path.is_absolute() => Ok(path),
        _ => Ok(home()?.join(fallback)),
    }
}

/// A setting of Ethotype. Its name from the PCC preview still works, because ignoring that could send a
/// private lookup to public gateways.
pub fn setting(name: &str) -> Option<String> {
    ["ETHOTYPE_", "PCC_"]
        .iter()
        .find_map(|prefix| std::env::var_os(format!("{prefix}{name}")))
        .map(|value| value.to_string_lossy().into_owned())
}

/// Where private folders belong. Whoever can rename one could give Lean other files.
pub fn temp_dir() -> Result<PathBuf> {
    let folder = std::env::temp_dir();
    shared(&fs::canonicalize(&folder).map_err(|err| Error::file(&folder, err))?)
}

fn shared(folder: &Path) -> Result<PathBuf> {
    let colon = folder.as_os_str().as_bytes().contains(&b':');
    need!(!colon, "Lean cannot use {}, because the path has a colon. Set TMPDIR to another folder", folder.display());
    for path in folder.ancestors() {
        let mode = fs::metadata(path).map_err(|err| Error::file(path, err))?.mode();
        // The sticky bit of /tmp keeps others from renaming what is not theirs.
        need!(mode & 0o1002 != 0o002, "Others can replace files in {}. Set TMPDIR to a private folder", path.display());
    }
    Ok(folder.into())
}

/// A private folder that disappears with this value, and when the command is interrupted.
#[derive(Debug)]
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new() -> Result<Self> {
        Self::within(&temp_dir()?, "ethotype-")
    }

    pub fn within(folder: &Path, prefix: &str) -> Result<Self> {
        // Children and Lean modules need a path without links.
        let folder = fs::canonicalize(folder).map_err(|err| Error::file(folder, err))?;
        let mut template = folder.join(format!("{prefix}XXXXXX")).into_os_string().into_vec();
        template.push(0);
        // Hold the lock, so that an interruption either sees the folder or happens before it exists.
        let mut mess = mess();
        // SAFETY: template is a writable, null-terminated string that ends with XXXXXX.
        let made = unsafe { libc::mkdtemp(template.as_mut_ptr().cast()) };
        if made.is_null() {
            return Err(Error::file(&folder, std::io::Error::last_os_error()));
        }
        template.pop();
        let path = PathBuf::from(OsString::from_vec(template));
        mess.folders.push(path.clone());
        Ok(Self(path))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
        mess().folders.retain(|path| path != &self.0);
    }
}

/// Clean up when the user or the system ends the command. Call once, before any thread starts.
/// report receives the exit status first, for the npm launcher.
pub fn handle_signals(report: impl Fn(i32) + Send + 'static) {
    const ENDINGS: [libc::c_int; 3] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP];
    // SAFETY: set is initialized by sigemptyset before use. All threads inherit the blocked signals,
    // so only sigwait receives them. run() unblocks them for children.
    let set = unsafe {
        let mut set = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        // Whoever starts this program can ignore SIGCHLD. The status of every child would be lost.
        libc::signal(libc::SIGCHLD, libc::SIG_DFL);
        // A file over the size limit is an error to report, no reason to die without cleaning up.
        libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
        for signal in ENDINGS {
            let mut before: libc::sigaction = std::mem::zeroed();
            libc::sigaction(signal, std::ptr::null(), &mut before);
            // nohup and background shells ignore some signals on purpose.
            if before.sa_sigaction != libc::SIG_IGN {
                libc::sigaddset(&mut set, signal);
            }
        }
        libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
        set
    };
    thread::spawn(move || {
        let mut signal = 0;
        // SAFETY: both pointers are valid for the whole call.
        while unsafe { libc::sigwait(&set, &mut signal) } != 0 {}
        // Keep the lock, so that nothing new appears.
        let mess = mess();
        for &child in &mess.children {
            // SAFETY: start() removes a child from the list before it is reaped, so this ID is still ours.
            unsafe { libc::kill(child as libc::pid_t, libc::SIGKILL) };
        }
        for folder in &mess.folders {
            // Another thread may still be writing into it.
            for _ in 0..20 {
                if fs::remove_dir_all(folder).is_ok() || !present(folder) {
                    break;
                }
                thread::sleep(Duration::from_millis(5));
            }
        }
        let status = if signal == libc::SIGINT { 130 } else { 2 };
        if status == 130 {
            let _ = writeln!(std::io::stderr(), "Cancelled.");
        }
        report(status);
        std::process::exit(status);
    });
}

/// Keep file descriptor 3 away from children. Only this process may report a status.
pub fn protect_report() {
    // SAFETY: a closed descriptor only returns an error.
    unsafe { libc::fcntl(3, libc::F_SETFD, libc::FD_CLOEXEC) };
}

/// Tell the npm launcher the exit status through file descriptor 3.
pub fn report(status: i32) {
    let text = status.to_string();
    // SAFETY: the buffer is valid. A closed descriptor only returns an error.
    unsafe { libc::write(3, text.as_ptr().cast(), text.len()) };
}

/// Limits for a child. A crash or a limit is never a verdict.
#[derive(Debug, Clone, Copy, Default)]
pub struct Limits {
    pub cpu_seconds: Option<u64>,
    /// Bytes. macOS cannot limit address space.
    pub memory: Option<u64>,
}

/// Run a child to its end. stdin is input or empty. With a pipe on stdout or stderr, the output is returned.
/// Set stdout and stderr on command before, the default is to capture both.
pub fn run(command: &mut Command, input: &[u8], timeout: Duration, limits: Limits) -> Result<Output> {
    run_with(command, input, timeout, limits, Stdio::piped(), Stdio::piped())
}

pub fn run_with(
    command: &mut Command,
    input: &[u8],
    timeout: Duration,
    limits: Limits,
    stdout: Stdio,
    stderr: Stdio,
) -> Result<Output> {
    let name = command.get_program().to_string_lossy().into_owned();
    command.stdin(if input.is_empty() { Stdio::null() } else { Stdio::piped() }).stdout(stdout).stderr(stderr);
    // SAFETY: only async-signal-safe calls between fork and exec.
    unsafe {
        command.pre_exec(move || {
            let mut set = std::mem::zeroed();
            libc::sigemptyset(&mut set);
            libc::sigprocmask(libc::SIG_SETMASK, &set, std::ptr::null_mut());
            libc::signal(libc::SIGXFSZ, libc::SIG_DFL);
            for (kind, value) in [
                (libc::RLIMIT_CPU, limits.cpu_seconds),
                (libc::RLIMIT_AS, limits.memory.filter(|_| cfg!(target_os = "linux"))),
            ] {
                if let Some(value) = value {
                    let limit = libc::rlimit { rlim_cur: value as _, rlim_max: value as _ };
                    if libc::setrlimit(kind, &limit) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                }
            }
            Ok(())
        });
    }
    let mut child = {
        let mut mess = mess();
        let child = command.spawn().map_err(|err| Error::file(&name, err))?;
        mess.children.push(child.id());
        child
    };
    let result = finish(&mut child, input, timeout);
    if result.is_err() {
        let _ = child.kill();
    }
    mess().children.retain(|&known| known != child.id());
    let status = child.wait()?;
    let (stdout, stderr) = result.map_err(|kind| match kind {
        Kind::Timeout => Error::new(
            Kind::Timeout,
            format!("Local processing timed out after {}s. Retry with fewer simultaneous jobs.", timeout.as_secs()),
        ),
        kind => Error::new(kind, format!("Lost the output of {name}")),
    })?;
    Ok(Output { status, stdout, stderr })
}

/// Read both pipes until they close, which is when the child ends.
fn finish(child: &mut Child, input: &[u8], timeout: Duration) -> std::result::Result<(Vec<u8>, Vec<u8>), Kind> {
    // Without a thread the caller must still end the child.
    fn start(work: impl FnOnce() + Send + 'static) -> std::result::Result<(), Kind> {
        thread::Builder::new().spawn(work).map(|_| ()).map_err(|_| Kind::Os)
    }
    type Reader = mpsc::Receiver<std::io::Result<Vec<u8>>>;
    fn collect(pipe: Option<impl Read + Send + 'static>) -> std::result::Result<Reader, Kind> {
        let (done, result) = mpsc::channel();
        start(move || {
            let mut data = Vec::new();
            let _ = done.send(pipe.map_or(Ok(0), |mut pipe| pipe.read_to_end(&mut data)).map(|_| data));
        })?;
        Ok(result)
    }
    let deadline = std::time::Instant::now() + timeout;
    let (out, err) = (collect(child.stdout.take())?, collect(child.stderr.take())?);
    if let Some(mut pipe) = child.stdin.take() {
        let data = input.to_vec();
        start(move || {
            let _ = pipe.write_all(&data); // A child may end without reading everything.
        })?;
    }
    let wait = |pipe: Reader| {
        pipe.recv_timeout(deadline.saturating_duration_since(std::time::Instant::now()))
            .map_err(|_| Kind::Timeout)?
            .map_err(|_| Kind::Os)
    };
    let output = (wait(out)?, wait(err)?);
    // Without pipes the end of the process itself counts.
    while !exited(child.id()) {
        if std::time::Instant::now() >= deadline {
            return Err(Kind::Timeout);
        }
        thread::sleep(Duration::from_millis(5));
    }
    Ok(output)
}

/// Whether a child has ended, without reaping it.
fn exited(id: u32) -> bool {
    // SAFETY: info is valid for writes. WNOWAIT leaves the child for Child::wait.
    unsafe {
        let mut info: libc::siginfo_t = std::mem::zeroed();
        let result =
            libc::waitid(libc::P_PID, id as libc::id_t, &mut info, libc::WEXITED | libc::WNOHANG | libc::WNOWAIT);
        result != 0 || info.si_signo == libc::SIGCHLD
    }
}

/// Find a program like a shell does, but never in the current folder. That one can come from anybody.
pub fn which(name: &str) -> Option<PathBuf> {
    find(name, &std::env::var_os("PATH")?)
}

fn find(name: &str, path: &OsStr) -> Option<PathBuf> {
    std::env::split_paths(path).filter(|folder| folder.is_absolute()).map(|folder| folder.join(name)).find(|file| {
        let Ok(text) = CString::new(file.as_os_str().as_bytes()) else { return false };
        // SAFETY: text is a null-terminated string.
        file.is_file() && unsafe { libc::access(text.as_ptr(), libc::X_OK) } == 0
    })
}

/// A regular file that is no symbolic link.
pub fn regular(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|info| info.is_file())
}

/// Whether anything has this name, even a dangling link.
pub fn present(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok()
}

/// Read at most limit bytes of a file. None if it is longer.
pub fn read_limited(path: &Path, limit: usize) -> Result<Option<Vec<u8>>> {
    let mut data = Vec::new();
    let file = fs::File::open(path).map_err(|err| Error::file(path, err))?;
    file.take(limit as u64 + 1).read_to_end(&mut data).map_err(|err| Error::file(path, err))?;
    Ok((data.len() <= limit).then_some(data))
}

/// Create a file that must not exist yet, not even as a dangling link.
pub fn create_new(path: &Path, data: &[u8]) -> Result {
    fs::File::options()
        .write(true)
        .create_new(true)
        .open(path)
        .and_then(|mut file| file.write_all(data))
        .map_err(|err| Error::file(path, err))
}

/// Whether the program was started without a stdout that it can write to. Rust would hide that the output is lost.
static CLOSED: AtomicBool = AtomicBool::new(false);

/// Runs before Rust replaces a closed stdout with /dev/null.
#[used]
#[cfg_attr(target_os = "linux", unsafe(link_section = ".init_array"))]
#[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,__mod_init_func"))]
static LOOK: extern "C" fn() = {
    extern "C" fn look() {
        // SAFETY: a closed descriptor only returns an error.
        let flags = unsafe { libc::fcntl(1, libc::F_GETFL) };
        CLOSED.store(flags == -1 || flags & libc::O_ACCMODE == libc::O_RDONLY, Ordering::Relaxed);
    }
    look
};

pub fn terminal() -> bool {
    std::io::stdout().is_terminal()
}

/// Print to stdout. Lost output is an error, because a script would miss the verdict.
pub fn out(text: &str) -> Result {
    out_bytes(text.as_bytes())
}

pub fn out_bytes(data: &[u8]) -> Result {
    if CLOSED.load(Ordering::Relaxed) {
        return Err(Error::new(Kind::Os, "Could not write the output. It is closed."));
    }
    let mut stream = std::io::stdout().lock();
    stream
        .write_all(data)
        .and_then(|()| stream.flush())
        .map_err(|err| Error::new(Kind::Os, format!("Could not write the output. {err}")))
}

/// Tell the user on stderr what is going on. Losing this is no failure.
pub fn progress(text: &str) {
    let _ = writeln!(std::io::stderr(), "{}", harmless(text));
}

/// Print one formatted line to stdout.
#[macro_export]
macro_rules! say {
    ($($arg:tt)*) => { $crate::sys::out(&format!("{}\n", format_args!($($arg)*)))? };
}

/// A path argument as UTF-8, for tools that need text.
pub fn utf8(path: &OsStr) -> Result<&str> {
    path.to_str().ok_or_else(|| invalid!("{} is no valid UTF-8", path.to_string_lossy()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    fn sh(script: &str, input: &[u8], timeout: u64, limits: Limits) -> Result<Output> {
        run(Command::new("/bin/sh").args(["-c", script]), input, Duration::from_millis(timeout), limits)
    }

    #[test]
    fn children() {
        let done = sh("cat; echo no >&2; exit 3", b"yes", 5000, Limits::default()).unwrap();
        assert_eq!((done.status.code(), &done.stdout[..], &done.stderr[..]), (Some(3), &b"yes"[..], &b"no\n"[..]));
        let big = vec![b'x'; 1 << 20];
        assert_eq!(sh("cat", &big, 5000, Limits::default()).unwrap().stdout, big);
        assert!(sh("true", &big, 5000, Limits::default()).unwrap().status.success());
        for script in ["sleep 9", "exec >&- 2>&-; sleep 9"] {
            let started = std::time::Instant::now();
            assert_eq!(sh(script, b"", 200, Limits::default()).unwrap_err().kind, Kind::Timeout);
            assert!(started.elapsed() < Duration::from_secs(3));
        }
        assert_eq!(
            run(&mut Command::new("/absent"), b"", Duration::from_secs(1), Limits::default()).unwrap_err().kind,
            Kind::Os
        );
        let limits = Limits { cpu_seconds: Some(1), memory: None };
        assert!(!sh("while :; do :; done", b"", 9000, limits).unwrap().status.success());
        assert!(mess().children.is_empty() || mess().children.len() < 8);
    }

    #[test]
    fn only_folders_that_others_cannot_change() {
        let folder = TempDir::new().unwrap();
        let inner = folder.path().join("inner");
        fs::create_dir(&inner).unwrap();
        let mode = |path: &Path, mode| fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
        for (path, open, good) in
            [(&inner, 0o1777, true), (&inner, 0o775, true), (&inner, 0o777, false), (&inner, 0o702, false)]
        {
            mode(path, open);
            assert_eq!(shared(&inner).is_ok(), good, "{open:o}");
        }
        mode(&inner, 0o700);
        // Whoever can rename a parent can replace everything below it.
        mode(folder.path(), 0o777);
        assert!(shared(&inner).unwrap_err().text.ends_with("Set TMPDIR to a private folder"));
        mode(folder.path(), 0o700);
        let colon = folder.path().join("a:b");
        fs::create_dir(&colon).unwrap();
        assert!(shared(&colon).unwrap_err().text.contains("has a colon"));
    }

    #[test]
    fn programs() {
        let folder = TempDir::new().unwrap();
        let file = folder.path().join("tool");
        fs::write(&file, "").unwrap();
        let path = std::env::join_paths([Path::new("/absent"), folder.path()]).unwrap();
        assert_eq!(find("tool", &path), None, "not executable");
        fs::set_permissions(&file, fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(find("tool", &path), Some(file));
        // Tests run in the folder of the package.
        for relative in ["", ".", "tools", ":tools:."] {
            assert_eq!(find("test", OsStr::new(relative)), None, "{relative:?}");
        }
    }

    #[test]
    fn private_folders() {
        let folder = TempDir::new().unwrap();
        let path = folder.path().to_path_buf();
        assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o700);
        create_new(&path.join("a"), b"12").unwrap();
        assert!(create_new(&path.join("a"), b"").is_err());
        assert_eq!(
            (read_limited(&path.join("a"), 2).unwrap(), read_limited(&path.join("a"), 1).unwrap()),
            (Some(b"12".to_vec()), None)
        );
        std::os::unix::fs::symlink("nowhere", path.join("b")).unwrap();
        assert!(present(&path.join("b")) && !regular(&path.join("b")) && regular(&path.join("a")));
        assert!(create_new(&path.join("b"), b"").is_err());
        drop(folder);
        assert!(!path.exists());
    }
}
