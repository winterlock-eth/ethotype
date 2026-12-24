//! Private files under the user's cache directory. Losing them only costs time.
use crate::{
    content::{Codec, valid},
    error::{Error, Result},
    sys,
};
use std::{
    fs,
    io::Read,
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};

const MAX_BLOCKS: u64 = 64 << 20;

/// None if caching is off or someone else could change the folder.
pub fn directory(name: &str) -> Option<PathBuf> {
    if sys::setting("NO_CACHE").as_deref() == Some("1") {
        return None;
    }
    private(sys::base("XDG_CACHE_HOME", ".cache").ok()?.join("ethotype").join(name))
}

fn private(root: PathBuf) -> Option<PathBuf> {
    let parent = root.parent()?;
    if root.is_symlink() || parent.is_symlink() {
        return None;
    }
    // Who controls the parent can replace the folder at any time. A private group may write to it.
    let safe = |path: &Path, others| {
        fs::metadata(path).map_or(true, |info| info.uid() == sys::uid() && info.mode() & others == 0)
    };
    (safe(parent, 0o002) && safe(&root, 0o077)).then_some(root)
}

/// One atomic file per item. Concurrent commands never see a partial one.
pub fn write(root: &Path, filename: &str, data: &[u8]) -> Result {
    // ~/.cache must not be open to others either, or the module cache of Lean refuses to keep anything in it.
    let mut folders: Vec<_> = root.ancestors().take(3).collect();
    folders.reverse();
    for folder in folders {
        make(folder).map_err(|err| Error::file(folder, err))?;
    }
    let work = sys::TempDir::within(root, "tmp")?;
    let staged = work.path().join("record");
    fs::write(&staged, data)?;
    Ok(fs::rename(staged, root.join(filename))?)
}

/// A folder for the user only, unless it exists. Its parents get the usual mode.
pub fn make(folder: &Path) -> std::io::Result<()> {
    if let Some(parent) = folder.parent() {
        fs::create_dir_all(parent)?;
    }
    match fs::DirBuilder::new().mode(0o700).create(folder) {
        Err(_) if folder.is_dir() => Ok(()),
        result => result,
    }
}

/// Unverified bytes. The caller must check them against the CID.
pub fn load_block(key: &str, limit: usize) -> Option<Vec<u8>> {
    load(&directory("blocks")?.join(key), limit)
}

fn load(path: &Path, limit: usize) -> Option<Vec<u8>> {
    // Never follow a link or wait on a pipe.
    let file = fs::File::options().read(true).custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK).open(path).ok()?;
    let info = file.metadata().ok()?;
    if !info.is_file() || info.len() > limit as u64 {
        return None;
    }
    let mut data = Vec::new();
    file.take(limit as u64).read_to_end(&mut data).ok()?;
    Some(data)
}

pub fn save_block(key: &str, data: &[u8]) {
    if let Some(root) = directory("blocks") {
        // A full or read-only disk must not break a check.
        let _ = write(&root, key, data).and_then(|()| Ok(trim(&root, MAX_BLOCKS)?));
    }
}

/// Drop the oldest blocks once the folder is over its limit.
fn trim(root: &Path, limit: u64) -> std::io::Result<()> {
    let mut files = Vec::new();
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        let info = entry.metadata()?; // Of a link itself.
        // Never delete anything else, wherever this path leads by now.
        let block = entry.file_name().to_str().is_some_and(|name| valid(name, Codec::Raw) || valid(name, Codec::Dag));
        if block && info.is_file() {
            files.push((info.modified()?, info.len(), entry.path()));
        }
    }
    files.sort();
    let mut total: u64 = files.iter().map(|(_, size, _)| size).sum();
    for (_, size, path) in files {
        if total <= limit {
            break;
        }
        let _ = fs::remove_file(path); // Another command may have been faster.
        total -= size;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::cid, sys::TempDir};
    use std::{
        fs::Permissions,
        os::unix::fs::{PermissionsExt, symlink},
        process::Command,
        time::{Duration, SystemTime},
    };

    fn mode(path: &Path) -> u32 {
        fs::metadata(path).unwrap().mode() & 0o777
    }

    #[test]
    fn only_private_folders() {
        let home = TempDir::new().unwrap();
        let root = home.path().join("cache/ethotype/blocks");
        assert_eq!(private(root.clone()), Some(root.clone()));
        write(&root, "a", b"1").unwrap();
        write(&root, "a", b"2").unwrap();
        assert_eq!(fs::read(root.join("a")).unwrap(), b"2");
        assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
        assert!(root.ancestors().take(3).all(|folder| mode(folder) == 0o700));
        assert_eq!(private(root.clone()), Some(root.clone()));
        for open in [0o755, 0o770, 0o701] {
            fs::set_permissions(&root, Permissions::from_mode(open)).unwrap();
            assert_eq!(private(root.clone()), None, "{open:o}");
        }
        fs::set_permissions(&root, Permissions::from_mode(0o700)).unwrap();
        let parent = root.parent().unwrap();
        for (open, good) in [(0o777, false), (0o1777, false), (0o775, true), (0o755, true)] {
            fs::set_permissions(parent, Permissions::from_mode(open)).unwrap();
            assert_eq!(private(root.clone()).is_some(), good, "{open:o}");
        }
        assert!(sys::uid() == 0 || private("/usr/ethotype".into()).is_none());
        for (link, folder) in [("one", "two"), ("two", "blocks")] {
            fs::create_dir_all(home.path().join(link)).unwrap();
            symlink(&root, home.path().join(link).join(folder)).unwrap();
        }
        assert_eq!(private(home.path().join("one/two")), None);
        assert_eq!(private(home.path().join("one/two/blocks")), None);
    }

    #[test]
    fn hostile_files() {
        let home = TempDir::new().unwrap();
        let file = |name: &str| home.path().join(name);
        fs::write(file("block"), b"1234").unwrap();
        assert_eq!(load(&file("block"), 4).unwrap(), b"1234");
        assert_eq!(load(&file("block"), 3), None);
        symlink(file("block"), file("link")).unwrap();
        assert!(Command::new("mkfifo").arg(file("pipe")).status().unwrap().success());
        for bad in ["link", "pipe", "absent", ""] {
            assert_eq!(load(&file(bad), 4), None, "{bad}");
        }
    }

    #[test]
    fn oldest_blocks_go_first() {
        let home = TempDir::new().unwrap();
        let blocks = [b"a", b"b", b"c"].map(|data| cid(data, Codec::Raw));
        for (age, name) in ["letter.txt", &blocks[0], &blocks[1], &blocks[2]].iter().enumerate() {
            write(home.path(), name, &[0; 100]).unwrap();
            let time = SystemTime::UNIX_EPOCH + Duration::from_secs(age as u64);
            fs::File::options().write(true).open(home.path().join(name)).unwrap().set_modified(time).unwrap();
        }
        let left = || blocks.each_ref().map(|name| home.path().join(name).exists());
        trim(home.path(), 300).unwrap();
        assert_eq!(left(), [true, true, true]);
        trim(home.path(), 250).unwrap();
        assert_eq!(left(), [false, true, true]);
        trim(home.path(), 0).unwrap();
        assert_eq!(left(), [false; 3]);
        assert!(home.path().join("letter.txt").exists());
    }
}
