//! Find the pinned Lean. The first command that needs it installs it.
//!
//! A complete toolchain from Elan is used where it exists. Otherwise Ethotype unpacks the part of the
//! official release that Ethotype needs into its own folder. Elan's folder is shared with other Lean
//! projects, which would miss the rest.
use crate::{
    content::hex,
    error::{Error, Kind, Result},
    http, invalid,
    lean::{Limit, Log, modules},
    lean_source, manual, need, say,
    sys::{self, Limits, TempDir, progress},
};
use ring::digest::{Context, SHA256};
use std::{
    collections::HashSet,
    env, fs,
    io::{self, BufReader, Read, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt, symlink},
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
    sync::OnceLock,
    time::Duration,
};

const VERSION: &str = "4.36.0";
const RELEASE: &str = "https://github.com/leanprover/lean4/releases/download/v4.36.0/";
/// SHA-256 of the official archives, the same on github.com and releases.lean-lang.org.
const ARCHIVES: [(&str, &str, &str, &str); 4] = [
    (
        "linux",
        "x86_64",
        "lean-4.36.0-linux.tar.zst",
        "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
    ),
    (
        "linux",
        "aarch64",
        "lean-4.36.0-linux_aarch64.tar.zst",
        "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726",
    ),
    (
        "macos",
        "x86_64",
        "lean-4.36.0-darwin.tar.zst",
        "476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce",
    ),
    (
        "macos",
        "aarch64",
        "lean-4.36.0-darwin_aarch64.tar.zst",
        "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd",
    ),
];

/// The name of the toolchain for Elan, leanprover/lean4:v4.36.0.
fn pin() -> String {
    String::from_utf8_lossy(lean_source!("lean-toolchain")).trim().to_string()
}

fn elan_home() -> Result<PathBuf> {
    match env::var_os("ELAN_HOME").filter(|path| !path.is_empty()) {
        Some(path) => Ok(std::path::absolute(path)?),
        None => Ok(sys::home()?.join(".elan")),
    }
}

fn own() -> Result<PathBuf> {
    Ok(sys::base("XDG_DATA_HOME", ".local/share")?.join("ethotype").join(format!("lean-{VERSION}")))
}

/// Folders that can hold the pinned lean.
fn places() -> Result<[PathBuf; 2]> {
    let name = pin().replace('/', "--").replace(':', "---");
    Ok([elan_home()?.join("toolchains").join(name).join("bin"), own()?.join("bin")])
}

fn pinned() -> Result<Option<PathBuf>> {
    Ok(places()?.into_iter().find(|folder| folder.join("lean").exists()))
}

/// A lean on PATH counts only if it is exactly the pinned version. Elan's proxy would download the toolchain now.
fn other() -> Option<PathBuf> {
    static FOUND: OnceLock<Option<PathBuf>> = OnceLock::new();
    FOUND.get_or_init(|| sys::which("lean").filter(|lean| sys::which("elan").is_none() && exact(lean))).clone()
}

fn exact(lean: &Path) -> bool {
    let limit = Duration::from_secs(60);
    sys::run(Command::new(lean).arg("--version"), b"", limit, Limits::default())
        .is_ok_and(|done| String::from_utf8_lossy(&done.stdout).contains(&format!("version {VERSION},")))
}

fn installed() -> Result<bool> {
    Ok(pinned()?.is_some() || other().is_some())
}

/// A program of the pinned Lean, by its full path. Another lean on PATH must never produce a verdict.
pub fn command(name: &str) -> Result<Command> {
    let program = match pinned()? {
        Some(folder) => folder.join(name),
        None => {
            let lean = other().ok_or_else(|| invalid!("Lean {VERSION} is missing. Run ethotype setup"))?;
            if name == "lean" { lean } else { fs::canonicalize(lean)?.with_file_name(name) }
        }
    };
    let mut command = Command::new(program);
    environment(&mut command)?;
    Ok(command)
}

/// Lean starts itself again to find its library. So the pinned one also comes first on PATH.
fn environment(command: &mut Command) -> Result {
    let mut path = places()?.to_vec();
    let known = env::var_os("PATH").unwrap_or_else(|| "/bin:/usr/bin".into());
    path.extend(env::split_paths(&known));
    path.extend([elan_home()?.join("bin"), sys::home()?.join(".foundry/bin")]);
    let path = env::join_paths(path).map_err(|_| invalid!("A folder for Lean has a colon in its name"))?;
    // Lean asks Linux for huge pages. Once memory is fragmented, the kernel spends
    // seconds of every start looking for them.
    command.env("PATH", path).env("ELAN_TOOLCHAIN", pin()).env("MIMALLOC_ALLOW_THP", "0");
    Ok(())
}

/// Make sure that Lean is there. Installs it if needed.
pub fn require() -> Result {
    sys::temp_dir()?; // Lean gets its files there. A check would hide the reason.
    if !installed()? {
        prepare()?;
    }
    modules::private_cache(); // Says why if it can't be used. Most commands hide the output of Lean.
    Ok(())
}

/// ethotype setup
pub fn setup() -> Result {
    prepare()?;
    say!("Ethotype is ready. Try ethotype help tutorial.");
    Ok(())
}

/// This program runs on every Linux, but the official Lean needs the loader of glibc.
fn has_glibc() -> bool {
    let loader = match env::consts::ARCH {
        "aarch64" => "/lib/ld-linux-aarch64.so.1",
        _ => "/lib64/ld-linux-x86-64.so.2",
    };
    env::consts::OS != "linux" || Path::new(loader).exists()
}

fn prepare() -> Result {
    let show = |command: &mut Command| -> Result {
        let time = Duration::from_secs(u32::MAX.into());
        let done = sys::run_with(command, b"", time, Limits::default(), io::stderr().into(), Stdio::inherit())?;
        need!(done.status.success(), "{} ended with {}", command.get_program().to_string_lossy(), done.status);
        Ok(())
    };
    if pinned()?.is_none() {
        let archive = ARCHIVES.iter().find(|(os, arch, ..)| (*os, *arch) == (env::consts::OS, env::consts::ARCH));
        let elan = sys::which("elan");
        if archive.is_none() && elan.is_none() {
            return Err(invalid!(
                "Install Elan, the Lean version manager, from https://lean-lang.org/install/ \
                 and run this command again."
            ));
        }
        need!(
            archive.is_none() || has_glibc(),
            "Lean needs a Linux system with glibc, such as Debian, Ubuntu or Fedora. It does not run on Alpine."
        );
        let size = match archive {
            Some(_) => "takes 1.2 GB on disk, 2 GB while unpacking",
            None => "takes 3 GB on disk, 4 GB while unpacking",
        };
        progress(&format!(
            "Ethotype checks proofs with Lean {VERSION}. Installing it once. This downloads about 600 MB and {size}."
        ));
        if let Some((_, _, name, digest)) = archive {
            let url = format!("{RELEASE}{name}");
            install(&own()?, &url, digest, |sink| http::download(&url, sink, &mut tenths()))?;
        } else if let Some(elan) = elan {
            show(Command::new(elan).args(["run", "--install", &pin(), "lean", "--version"]))?;
        }
    }
    show(command("lean")?.arg("--version"))?;
    modules::stage(TempDir::new()?.path(), &mut Log::Live, Limit::none())?;
    progress(&manual::install()?);
    Ok(())
}

/// Show each tenth of a download.
fn tenths() -> impl FnMut(u64, Option<u64>) {
    let mut shown = 0;
    move |done, total| {
        let Some(total) = total.filter(|&total| total > 0) else { return };
        let now = done * 10 / total;
        if now > shown {
            shown = now;
            progress(&format!("{}% of {} MB", shown * 10, total / 1_000_000));
        }
    }
}

/// A file and the digest of everything written to it.
struct Hashed {
    file: fs::File,
    digest: Context,
}

impl Write for Hashed {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let count = self.file.write(data)?;
        self.digest.update(&data[..count]);
        Ok(count)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

/// Unpack the official release only after its checksum matches.
fn install(dest: &Path, url: &str, digest: &str, download: impl FnOnce(&mut dyn Write) -> Result) -> Result {
    let parent = dest.parent().ok_or_else(|| invalid!("Expected a folder for Lean"))?;
    fs::DirBuilder::new().recursive(true).mode(0o755).create(parent).map_err(|err| Error::file(parent, err))?;
    // Closing the terminal must not leave gigabytes behind.
    let work = TempDir::within(parent, ".setup-")?;
    let archive = work.path().join("archive");
    let mut sink = Hashed { file: fs::File::create_new(&archive)?, digest: Context::new(&SHA256) };
    download(&mut sink)?;
    need!(
        hex(sink.digest.finish().as_ref()) == digest,
        "The download from {url} does not match its published checksum. Nothing was installed."
    );
    progress("The checksum matches. Unpacking…");
    let root = work.path().join("lean");
    fs::create_dir(&root)?;
    unpack(fs::File::open(&archive)?, &root)?;
    let folders = fs::read_dir(&root)?.collect::<io::Result<Vec<_>>>()?;
    let [folder] = &folders[..] else { return Err(invalid!("Expected one folder in the Lean release")) };
    fs::rename(folder.path(), dest).or_else(|err| {
        // Another setup may have finished first.
        if dest.join("bin/lean").exists() { Ok(()) } else { Err(Error::file(dest, err)) }
    })
}

/// Write the needed files of a .tar.zst below root. Nothing can leave that folder, whatever the archive says.
fn unpack(archive: impl Read, root: &Path) -> Result {
    let broken = |err: &dyn std::fmt::Display| Error::new(Kind::Os, format!("Could not unpack Lean. {err}"));
    let stream = ruzstd::decoding::StreamingDecoder::new(BufReader::with_capacity(1 << 20, archive))
        .map_err(|err| broken(&err))?;
    for entry in tar::Archive::new(stream).entries().map_err(|err| broken(&err))? {
        let mut entry = entry.map_err(|err| broken(&err))?;
        let name = entry.path().map_err(|err| broken(&err))?.into_owned();
        let kind = entry.header().entry_type();
        if !kind.is_dir() && !needed(&name) {
            continue;
        }
        let refused = || invalid!("The Lean release has an unexpected entry {}", name.display());
        if !name.components().all(|part| matches!(part, Component::Normal(_))) {
            return Err(refused());
        }
        let path = root.join(&name);
        let folder = if kind.is_dir() { &path } else { path.parent().ok_or_else(refused)? };
        fs::create_dir_all(folder).map_err(|err| Error::file(folder, err))?;
        // Never go through a link.
        if fs::canonicalize(folder)? != folder {
            return Err(refused());
        }
        if kind.is_file() {
            let mode = if entry.header().mode().unwrap_or(0) & 0o100 == 0 { 0o644 } else { 0o755 };
            let mut file = fs::File::options()
                .write(true)
                .create_new(true)
                .mode(mode)
                .open(&path)
                .map_err(|err| Error::file(&path, err))?;
            let count = io::copy(&mut entry, &mut file).map_err(|err| Error::file(&path, err))?;
            need!(count == entry.size(), "The Lean release is cut off at {}", name.display());
        } else if kind.is_symlink() {
            let target = entry.link_name().map_err(|err| broken(&err))?.ok_or_else(refused)?;
            if !inside(&name, &target) {
                return Err(refused());
            }
            symlink(&target, &path).map_err(|err| Error::file(&path, err))?;
        } else if !kind.is_dir() {
            return Err(refused());
        }
    }
    Ok(())
}

/// Whether a link stays in the folder of the release. Going up is only allowed at the start, where every folder
/// is a real one.
fn inside(link: &Path, target: &Path) -> bool {
    let mut parts = target.components().peekable();
    let mut up = 0;
    while parts.next_if_eq(&Component::ParentDir).is_some() {
        up += 1;
    }
    up + 2 <= link.components().count() && parts.all(|part| matches!(part, Component::Normal(_)))
}

/// Whether Ethotype uses this file of the official archive. That is about 1.2 of 3.1 GB.
///
/// Left out are the C compiler, Lake, files for editors and static linking, and the parts of the Lean
/// library that only metaprograms import.
fn needed(path: &Path) -> bool {
    static MODULES: OnceLock<HashSet<&str>> = OnceLock::new();
    let modules = MODULES.get_or_init(|| {
        std::str::from_utf8(lean_source!("needed.txt")).unwrap_or_default().split_whitespace().collect()
    });
    // Without the name of the release.
    let Some(parts) = path.iter().skip(1).map(|part| part.to_str()).collect::<Option<Vec<&str>>>() else {
        return false;
    };
    let (folders, name) = match parts[..] {
        ["LICENSE" | "LICENSES", ..] | ["bin", "lean" | "leanexport" | "cadical"] => return true,
        ["lib", ref folders @ .., name] => (folders, name),
        _ => return false,
    };
    let (base, suffix) = name.split_once('.').unwrap_or((name, ""));
    if base.starts_with("lib") {
        let shared = name.contains(".so") || suffix.ends_with("dylib");
        let unused = ["libLLVM", "libclang", "libLake"].iter().any(|prefix| base.starts_with(prefix));
        return shared && matches!(folders, [] | ["lean"]) && !unused;
    }
    let ["lean", folders @ ..] = folders else { return false };
    if !["olean", "olean.server", "olean.private", "ir", "ir.sig"].contains(&suffix) {
        return false;
    }
    let module = [folders, &[base]].concat();
    matches!(module[0], "Init" | "Std") || modules.contains(module.join(".").as_str())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::content::sha256;
    use ruzstd::encoding::{CompressionLevel, compress_to_vec};
    use std::os::unix::fs::PermissionsExt;
    use tar::{Builder, EntryType, Header};

    const UNUSED: [&str; 9] = [
        "bin/lake",
        "bin/clang",
        "lib/libLLVM.so.23.1",
        "lib/lean/libLean.a",
        "lib/lean/Init/Core.ilean",
        "lib/lean/Lake/Main.olean",
        "lib/lean/Lean/Server/Watchdog.olean",
        "lib/glibc/libc.so",
        "src/lean/Init.lean",
    ];

    /// An archive with these entries: kind, name, link target or content.
    fn archive(entries: &[(EntryType, &str, &str)]) -> Vec<u8> {
        let mut tar = Builder::new(vec![]);
        for (kind, name, data) in entries {
            let mut header = Header::new_gnu();
            header.set_entry_type(*kind);
            header.set_mode(if name.contains("/bin/") { 0o775 } else { 0o664 });
            // The safe setters refuse the names that an attacker would use.
            let old = header.as_old_mut();
            old.name[..name.len()].copy_from_slice(name.as_bytes());
            let content = if kind.is_file() {
                data.as_bytes()
            } else {
                old.linkname[..data.len()].copy_from_slice(data.as_bytes());
                b""
            };
            header.set_size(content.len() as u64);
            header.set_cksum();
            tar.append(&header, content).unwrap();
        }
        compress_to_vec(&tar.into_inner().unwrap()[..], CompressionLevel::Fastest)
    }

    fn release() -> Vec<u8> {
        let mut names = vec!["bin/lean", "lib/lean/Init/Core.olean", "lib/lean/Lean/Environment.olean.private"];
        names.extend(["lib/lean/libleanshared.so", "LICENSE"]);
        names.extend(UNUSED);
        let names: Vec<String> = names.iter().map(|name| format!("lean-x/{name}")).collect();
        let mut entries: Vec<_> = names.iter().map(|name| (EntryType::Regular, name.as_str(), "data")).collect();
        entries.insert(0, (EntryType::Directory, "lean-x/lib/", ""));
        entries.push((EntryType::Symlink, "lean-x/lib/libc++.so", "libc++.so.1"));
        archive(&entries)
    }

    fn files(folder: &Path) -> Vec<String> {
        let mut found = vec![];
        for item in fs::read_dir(folder).unwrap() {
            let path = item.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            if path.is_dir() && !path.is_symlink() {
                found.extend(files(&path).iter().map(|inner| format!("{name}/{inner}")));
            } else {
                found.push(name);
            }
        }
        found.sort();
        found
    }

    #[test]
    fn installs_the_checked_release() {
        let home = TempDir::new().unwrap();
        let dest = home.path().join("share/ethotype/lean-x");
        let parent = dest.parent().unwrap();
        let data = release();
        let digest = hex(&sha256(&data));
        let run = |digest: &str, data: &[u8]| install(&dest, "URL", digest, |sink| Ok(sink.write_all(data)?));
        let empty = || assert_eq!(fs::read_dir(parent).unwrap().count(), 0);

        let err = run(&"0".repeat(64), &data).unwrap_err();
        assert_eq!(err.text, "The download from URL does not match its published checksum. Nothing was installed.");
        empty();
        assert!(run(&digest, &data[..data.len() - 1]).unwrap_err().text.contains("checksum"));
        assert!(install(&dest, "URL", &digest, |_| Err(invalid!("404"))).unwrap_err().text.contains("404"));
        empty();
        for _ in 0..2 {
            // The second one finds that another setup was faster.
            run(&digest, &data).unwrap();
            assert_eq!(files(parent).len(), 6);
        }
        let found = files(&dest);
        let core = ["lib/lean/Init/Core.olean", "lib/lean/Lean/Environment.olean.private", "lib/lean/libleanshared.so"];
        assert_eq!(found, [&["LICENSE", "bin/lean"][..], &core, &["lib/libc++.so"]].concat());
        assert_eq!(fs::metadata(dest.join("bin/lean")).unwrap().permissions().mode() & 0o111, 0o111 & !umask());
        assert_eq!(fs::metadata(dest.join("LICENSE")).unwrap().permissions().mode() & 0o133, 0);
        assert_eq!(fs::read_link(dest.join("lib/libc++.so")).unwrap(), Path::new("libc++.so.1"));
        // A broken installation is not replaced silently.
        fs::remove_file(dest.join("bin/lean")).unwrap();
        assert!(run(&digest, &data).is_err());
    }

    fn umask() -> u32 {
        let folder = TempDir::new().unwrap();
        let path = folder.path().join("a");
        fs::File::options().write(true).create_new(true).mode(0o777).open(&path).unwrap();
        0o777 & !fs::metadata(path).unwrap().permissions().mode()
    }

    #[test]
    fn nothing_leaves_the_folder() {
        const FILE: EntryType = EntryType::Regular;
        const LINK: EntryType = EntryType::Symlink;
        const FOLDER: EntryType = EntryType::Directory;
        for entries in [
            &[(FILE, "../bin/lean", "")][..],
            &[(FILE, "/bin/lean", "")],
            &[(FILE, "x/lib/lean/Init/../../../../a.olean", "")],
            &[(FILE, "x/LICENSES/../../a", "")],
            &[(FOLDER, "../out", "")],
            &[(FOLDER, "/out", "")],
            &[(LINK, "x/lib/liba.so", "/etc/passwd")],
            &[(LINK, "x/lib/liba.so", "../../out")],
            &[(LINK, "x/lib/liba.so", "../lib/../../out")],
            &[(LINK, "x/lib/liba.so", "")],
            &[(EntryType::Link, "x/lib/liba.so", "x/LICENSE")],
            &[(EntryType::Fifo, "x/bin/lean", "")],
            &[(EntryType::Char, "x/bin/lean", "")],
            // Never write through a link, not even inside.
            &[(LINK, "x/LICENSES", "lib"), (FILE, "x/LICENSES/a", "")],
            &[(LINK, "x/LICENSES", "lib"), (FOLDER, "x/lib", ""), (FOLDER, "x/LICENSES/a", "")],
            &[(LINK, "x/bin/lean", "leanexport"), (FILE, "x/bin/lean", "")],
            &[(FILE, "x/bin/lean", "a"), (FILE, "x/bin/lean", "b")],
        ] {
            let folder = TempDir::new().unwrap();
            let root = folder.path().join("root");
            fs::create_dir(&root).unwrap();
            assert!(unpack(&archive(entries)[..], &root).is_err(), "{entries:?}");
            assert_eq!(fs::read_dir(folder.path()).unwrap().count(), 1, "{entries:?}");
        }
        // These are no files of a release at all.
        for name in ["/x/bin/lean", "x/../../bin/lean", "x/../bin/lean"] {
            let folder = TempDir::new().unwrap();
            unpack(&archive(&[(FILE, name, "")])[..], folder.path()).unwrap();
            assert_eq!(fs::read_dir(folder.path()).unwrap().count(), 0, "{name}");
        }
        let folder = TempDir::new().unwrap();
        for bad in [&b""[..], b"garbage", &release()[..200]] {
            assert!(unpack(bad, folder.path()).is_err());
        }
        assert!(inside(Path::new("x/lib/a"), Path::new("../bin/b")));
        assert!(!inside(Path::new("x/a"), Path::new("..")) && !inside(Path::new("x/lib/a"), Path::new("b/..")));
    }

    #[test]
    fn which_files_are_needed() {
        let good = "LICENSE LICENSES bin/lean bin/leanexport bin/cadical lib/libc++.so.1 lib/lean/libleanshared_1.dylib \
                    lib/lean/Init.olean lib/lean/Init/Core.ir lib/lean/Std/Data.olean.server lib/lean/Lean/CoreM.ir.sig";
        for name in good.split_whitespace() {
            assert!(needed(&Path::new("x").join(name)), "{name}");
        }
        let bad = "README bin bin/x/lean lib lib/lean include/lean/lean.h lib/lean/Lean.olean lib/lean/Initial.olean \
                   lib/Init.olean lib/lean/Init.c lib/lean/libInit.a lib/lean/x/liby.so lib/libclang-cpp.so lib/libLake.so";
        for name in UNUSED.into_iter().chain(bad.split_whitespace()) {
            assert!(!needed(&Path::new("x").join(name)), "{name}");
        }
        assert!(!needed(Path::new("")) && !needed(Path::new("bin")));
    }

    #[test]
    fn only_the_exact_version_counts() {
        assert_eq!(pin(), format!("leanprover/lean4:v{VERSION}"));
        assert!(RELEASE.contains(VERSION) && ARCHIVES.iter().all(|(_, _, name, _)| name.contains(VERSION)));
        let folder = TempDir::new().unwrap();
        let lean = folder.path().join("lean");
        for (script, want) in [
            ("echo 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, Release)'", true),
            ("echo 'Lean (version 4.22.0, x)'", false),
            ("echo 'Lean (version 4.36.0-rc1, x)'", false),
            ("echo PASS", false),
            ("exit 1", false),
        ] {
            fs::write(&lean, format!("#!/bin/sh\n{script}\n")).unwrap();
            fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();
            assert_eq!(exact(&lean), want, "{script}");
        }
        assert!(!exact(&folder.path().join("absent")));
    }

    #[test]
    fn progress_in_tenths() {
        // No total, no progress. Otherwise at most ten lines.
        let mut show = tenths();
        show(5, None);
        show(5, Some(0));
        (0..=1000).for_each(|done| show(done, Some(1000)));
    }
}
