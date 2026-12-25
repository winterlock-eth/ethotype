//! The Lean definitions behind a rule. The CID of a rule covers them, so they are part of its meaning.
//!
//! A rule links its model, and the blocks behind that link say which model it is. Two models are also compiled
//! with the installation. The program brings their blocks along, and a rule that links the same blocks is
//! checked with the compiled module. The checker treats all models alike. The installed ones only save time.
use crate::{
    content::{Codec, cid, valid},
    error::Result,
    inputs, invalid, ipfs, lean_source, need, toolchain,
};
use flate2::{Compress, Compression, Decompress, FlushCompress, FlushDecompress, Status};
use std::{
    ffi::OsString,
    ops::Deref,
    path::{Path, PathBuf},
    sync::{Arc, LazyLock},
};

pub const MAX_EXPR: usize = 1 << 18;
pub const MAX_DEFINITIONS: usize = 1 << 24;
/// The blocks of a model, in decompression order.
pub const NAMES: [&[&str]; 2] = [&["model"], &["model", "tail"]];

/// What the second encoding allows, and what a check of a rule on such a model may use. These numbers are here
/// and nowhere else. Lean gets them as arguments.
pub const MAX_PARTS: usize = 16;
/// All parts together, unpacked.
pub const MAX_LARGE: usize = 96 << 20;
pub const LARGE_CPU_SECONDS: u64 = 120;
pub const LARGE_MEMORY_MB: u64 = 4096;
/// What the kernel may spend on loading the model. The rule and the proof get what they get on every model.
pub const LARGE_KERNEL: u64 = 20_000_000;
/// The Lean whose modules Init and Std a model of the second encoding rests on. Its list of links names it.
pub const LEAN: &str = toolchain::VERSION;
/// How much text a part takes before it is compressed. A model is cut with the first of these sizes that gives
/// at most sixteen parts. So the text alone says where its parts end, and every reader can check that.
const STEPS: [usize; 6] = [1 << 20, 2 << 20, 3 << 20, 4 << 20, 5 << 20, 6 << 20];
/// The files of the parts in a saved copy.
pub const PARTS: [&str; MAX_PARTS] = [
    "part-00", "part-01", "part-02", "part-03", "part-04", "part-05", "part-06", "part-07", "part-08", "part-09",
    "part-10", "part-11", "part-12", "part-13", "part-14", "part-15",
];

/// A proof-v3 names a library, which can rest on further ones. So many at most are loaded on the model of a rule.
/// Each one has the limits of a model in several parts for its parts and its text, MAX_PARTS and MAX_LARGE.
pub const MAX_LIBRARIES: usize = 4;
/// What the kernel may spend on loading one library. The rule and the proof get what they get on every model.
/// The limits of such a check are about three times what the first real library needs, the proofs about a wallet
/// contract on a model of the EVM: 38,621,304 steps of the kernel, 48 seconds and 2.7 GB.
pub const LIBRARY_KERNEL: u64 = 120_000_000;
/// What a check of a proof-v3 may use in all: the model, its libraries, the rule and the proof.
pub const LIBRARY_CPU_SECONDS: u64 = 150;
pub const LIBRARY_MEMORY_MB: u64 = 8192;
/// The time that such a check may take, which is what every other check may take. Three times what the first
/// library needs would be the seconds of processor time above, and a busy machine would turn a proof into UNKNOWN.
pub const LIBRARY_SECONDS: u64 = 240;

/// How the blocks of a model are listed and what they leave out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Encoding {
    /// pcc-ndjson-zlib-v0. One or two blocks that repeat everything they use, also of Lean's own library.
    V0,
    /// pcc-ndjson-zlib-v1. Up to sixteen parts that leave out what Init and Std of one Lean declare.
    V1,
}

/// The export of a model as a file for Lean.
#[derive(Debug, Clone, Copy)]
pub struct Export<'a> {
    pub path: &'a Path,
    pub encoding: Encoding,
}

/// The text of a library as a file for Lean, with the CID that a proof names it by.
#[derive(Debug, Clone, Copy)]
pub struct Shelf<'a> {
    pub cid: &'a str,
    pub path: &'a Path,
}

impl Shelf<'_> {
    /// What tells the Lean programs to load it on the model or the library before it.
    pub fn args(&self) -> Vec<OsString> {
        let (size, kernel) = (MAX_LARGE.to_string(), LIBRARY_KERNEL.to_string());
        vec!["--library".into(), self.cid.into(), self.path.into(), size.into(), kernel.into()]
    }
}

impl Export<'_> {
    /// What tells the Lean programs to load it.
    pub fn args(&self) -> Vec<OsString> {
        match self.encoding {
            Encoding::V0 => vec!["--model".into(), self.path.into()],
            Encoding::V1 => {
                let (size, kernel) = (MAX_LARGE.to_string(), LARGE_KERNEL.to_string());
                vec!["--large".into(), self.path.into(), size.into(), kernel.into()]
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub name: &'static str,
    pub cid: String,
    /// Exact uncompressed length.
    pub size: usize,
}

#[derive(Debug, Clone)]
pub struct Model {
    /// The Lean module of an installed model, otherwise empty.
    pub module: &'static str,
    pub encoding: Encoding,
    /// In decompression order.
    pub parts: Vec<Part>,
    /// The compressed blocks themselves.
    pub blocks: Vec<Vec<u8>>,
}

impl PartialEq for Model {
    fn eq(&self, other: &Self) -> bool {
        self.module == other.module && self.encoding == other.encoding && self.parts == other.parts
    }
}

impl Eq for Model {}

impl Model {
    /// The export of the model.
    pub fn definitions(&self) -> Result<Vec<u8>> {
        let limit = match self.encoding {
            Encoding::V0 => MAX_DEFINITIONS,
            Encoding::V1 => MAX_LARGE,
        };
        self.blocks.iter().map(|block| unpack(block, limit)).collect::<Result<Vec<_>>>().map(|all| all.concat())
    }

    /// The model in these compressed blocks. Its CIDs and sizes follow from the bytes.
    fn of(blocks: Vec<Vec<u8>>) -> Result<Self> {
        let names = NAMES
            .iter()
            .find(|names| names.len() == blocks.len())
            .ok_or_else(|| invalid!("Expected one or two blocks of Lean definitions"))?;
        let parts = names
            .iter()
            .zip(&blocks)
            .map(|(name, block)| {
                Ok(Part { name, cid: cid(block, Codec::Raw), size: unpack(block, MAX_DEFINITIONS)?.len() })
            })
            .collect::<Result<Vec<_>>>()?;
        need!(parts.iter().map(|part| part.size).sum::<usize>() <= MAX_DEFINITIONS, "Oversized Lean definitions");
        Ok(Self { module: "", encoding: Encoding::V0, parts, blocks })
    }

    /// The model in these parts of the second encoding.
    fn large(blocks: Vec<Vec<u8>>) -> Result<Self> {
        Ok(Self { module: "", encoding: Encoding::V1, parts: listed(&blocks)?, blocks })
    }
}

/// The parts in these blocks of the second encoding, for a model or a library. They must end where `layout` ends
/// them, so that nobody can list the same text in other pieces.
fn listed(blocks: &[Vec<u8>]) -> Result<Vec<Part>> {
    need!((1..=MAX_PARTS).contains(&blocks.len()), "Expected 1 to {MAX_PARTS} parts of Lean definitions");
    let (mut text, mut parts) = (vec![], vec![]);
    for (name, block) in PARTS.iter().zip(blocks) {
        need!(block.len() <= ipfs::MAX_BLOCK, "Invalid or oversized Lean definitions");
        let part = unpack(block, MAX_LARGE - text.len())?;
        parts.push(Part { name, cid: cid(block, Codec::Raw), size: part.len() });
        text.extend(part);
    }
    let ruled = layout(&text)?.iter().map(|part| part.len()).eq(parts.iter().map(|part| part.size));
    need!(ruled, "These Lean definitions are not cut into their parts where the encoding cuts them");
    Ok(parts)
}

/// A library: what proofs need and rules do not, such as theorems. It is more text of the kind that a model in
/// several parts has, in parts that are cut and limited in the same way, and it rests on such a model or on
/// another library. A proof-v3 names a library by the CID of its list of links. A rule never does, so no
/// library is part of what a rule means.
#[derive(Debug, Clone)]
pub struct Library {
    /// The CID of what it rests on: a model in several parts, or the library below.
    base: String,
    parts: Vec<Part>,
    blocks: Vec<Vec<u8>>,
}

impl PartialEq for Library {
    fn eq(&self, other: &Self) -> bool {
        self.base == other.base && self.parts == other.parts
    }
}

impl Eq for Library {}

impl Library {
    /// The library in these parts, on the model or library with this CID. The CIDs and sizes follow from the bytes.
    pub fn new(base: &str, blocks: Vec<Vec<u8>>) -> Result<Self> {
        need!(valid(base, Codec::Dag), "A library rests on a model or a library, which a DAG-CBOR CID names");
        Ok(Self { base: base.into(), parts: listed(&blocks)?, blocks })
    }

    pub fn base(&self) -> &str {
        &self.base
    }

    /// In decompression order.
    pub fn parts(&self) -> &[Part] {
        &self.parts
    }

    /// The compressed blocks themselves.
    pub fn blocks(&self) -> &[Vec<u8>] {
        &self.blocks
    }

    /// The text that Lean loads.
    pub fn text(&self) -> Result<Vec<u8>> {
        self.blocks.iter().map(|block| unpack(block, MAX_LARGE)).collect::<Result<Vec<_>>>().map(|all| all.concat())
    }
}

/// A library of a proof as the checker gets it: under the CID of its list of links.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layer {
    pub cid: String,
    pub library: Arc<Library>,
}

/// Whole lines of at most step bytes in each part. A longer line is a part of its own.
fn split(text: &[u8], step: usize) -> Vec<&[u8]> {
    let (mut parts, mut start, mut end) = (vec![], 0, 0);
    for line in text.split_inclusive(|&c| c == b'\n') {
        if end > start && end - start + line.len() > step {
            parts.push(&text[start..end]);
            start = end;
        }
        end += line.len();
    }
    parts.push(&text[start..end]);
    parts
}

/// The parts of the export of a model in the second encoding, before they are compressed.
fn layout(text: &[u8]) -> Result<Vec<&[u8]>> {
    let whole = text.ends_with(b"\n") && text.len() <= MAX_LARGE;
    need!(whole, "Expected at most 96 MiB of Lean definitions in whole lines");
    let found = STEPS.iter().map(|&step| split(text, step)).find(|parts| parts.len() <= MAX_PARTS);
    found.ok_or_else(|| invalid!("These Lean definitions need more than {MAX_PARTS} parts"))
}

/// Cut the export of a model into the blocks of the second encoding, in order.
pub fn cut(text: &[u8]) -> Result<Vec<Vec<u8>>> {
    let blocks: Vec<_> = layout(text)?.iter().map(|part| deflate(part, 9)).collect();
    let fit = blocks.iter().all(|block| block.len() <= ipfs::MAX_BLOCK);
    need!(fit, "A part of these Lean definitions exceeds 1 MiB after compression");
    Ok(blocks)
}

/// The two models that are compiled with the installation: the module and the blocks with the same definitions.
/// The program has the blocks so that nobody needs to fetch them. They are found by the CIDs of their bytes, like
/// the blocks of every other model, and never by a name.
static INSTALLED: LazyLock<[Arc<Model>; 2]> = LazyLock::new(|| {
    let bytecode: &[&[u8]] = &[lean_source!("bytecode/model.zlib")];
    let exit: &[&[u8]] = &[lean_source!("exit/model.zlib"), lean_source!("exit/tail.zlib")];
    [("Bytecode", bytecode), ("ExitModel", exit)].map(|(module, blocks)| {
        let blocks = blocks.iter().map(|block| block.to_vec()).collect();
        let model = Model::of(blocks).expect("the blocks of an installed model");
        Arc::new(Model { module, ..model })
    })
});

pub fn installed() -> &'static [Arc<Model>; 2] {
    &INSTALLED
}

pub fn bytecode() -> &'static Model {
    &installed()[0]
}

pub fn exit() -> &'static Model {
    &installed()[1]
}

/// A predicate table, together with the model that it links.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    data: Vec<u8>,
    model: Arc<Model>,
}

impl Rule {
    /// A table as its author wrote it, before it links anything. It gets one of the installed models: ExitModel
    /// if it names a constant in Exit, otherwise Bytecode. The rules that exist were built like this, so build
    /// keeps their CIDs with it. A rule that is read follows its link instead, see `pin`.
    pub fn plain(data: impl Into<Vec<u8>>) -> Self {
        let data = data.into();
        // Only constant and projection rows can name declarations.
        let exits = data.split(|&c| c == b'\n').any(|row| row.starts_with(b"c Exit.") || row.starts_with(b"j Exit."));
        Self { model: installed()[usize::from(exits)].clone(), data }
    }

    /// The rule's own model, if it is not an installed one.
    pub fn own(&self) -> Option<&Model> {
        Some(&*self.model).filter(|model| model.module.is_empty())
    }
}

impl Deref for Rule {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.data
    }
}

/// Exactly one complete zlib stream with 1 to limit bytes.
pub fn inflate(block: &[u8], limit: usize) -> Option<Vec<u8>> {
    let mut stream = Decompress::new(true);
    let mut out = Vec::new();
    let mut chunk = vec![0; 1 << 16];
    loop {
        let (read, written) = (stream.total_in() as usize, stream.total_out() as usize);
        let status = stream.decompress(&block[read..], &mut chunk, FlushDecompress::None).ok()?;
        out.extend(&chunk[..stream.total_out() as usize - written]);
        if out.len() > limit {
            return None;
        }
        match status {
            Status::StreamEnd => return (stream.total_in() as usize == block.len() && !out.is_empty()).then_some(out),
            // No progress means that the input is cut off.
            _ if stream.total_in() as usize == read && stream.total_out() as usize == written => return None,
            _ => {}
        }
    }
}

/// The same bytes as zlib.compress(data, level) in Python. CIDs depend on them.
pub fn deflate(data: &[u8], level: u32) -> Vec<u8> {
    let mut stream = Compress::new(Compression::new(level), true);
    let mut out = Vec::with_capacity(data.len() / 2 + 64);
    loop {
        let read = stream.total_in() as usize;
        let status =
            stream.compress_vec(&data[read..], &mut out, FlushCompress::Finish).expect("deflate accepts every input");
        if status == Status::StreamEnd {
            return out;
        }
        out.reserve(out.capacity().max(64));
    }
}

pub fn unpack(block: &[u8], limit: usize) -> Result<Vec<u8>> {
    inflate(block, limit).ok_or_else(|| invalid!("Invalid or oversized Lean definitions"))
}

/// Bind a predicate table to the model in these compressed blocks. The CIDs follow from the blocks.
pub fn pin(data: impl Into<Vec<u8>>, blocks: Vec<Vec<u8>>) -> Result<Rule> {
    let keys: Vec<String> = blocks.iter().map(|block| cid(block, Codec::Raw)).collect();
    // The blocks of an installed model. Its compiled module has the same definitions.
    let known = installed().iter().find(|model| model.parts.iter().map(|part| &part.cid).eq(&keys));
    let model = match known {
        Some(model) => model.clone(),
        None => Arc::new(Model::of(blocks)?),
    };
    Ok(Rule { data: data.into(), model })
}

/// Bind a predicate table to the model in these parts of the second encoding, which rests on our Lean.
pub fn pin_large(data: impl Into<Vec<u8>>, blocks: Vec<Vec<u8>>) -> Result<Rule> {
    Ok(Rule { data: data.into(), model: Arc::new(Model::large(blocks)?) })
}

/// Write the rule's own model for the checker. None for an installed one.
pub fn stage(rule: &Rule, work: &Path) -> Result<Option<(PathBuf, Encoding)>> {
    let Some(model) = rule.own() else { return Ok(None) };
    let path = work.join("definitions.ndjson");
    std::fs::write(&path, model.definitions()?).map_err(|err| crate::error::Error::file(&path, err))?;
    Ok(Some((path, model.encoding)))
}

/// The model that a valid rule links. Nothing in the table chooses it. A rule that needs a declaration which its
/// model lacks fails kernel checking, with no retry in a larger environment.
pub fn select(rule: &Rule) -> Result<&Model> {
    need!(rule.len() <= MAX_EXPR, "Invalid portable Lean predicate");
    inputs::names(rule)?;
    Ok(&rule.model)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_decompression() {
        let data = b"definitions\n".repeat(100);
        let block = deflate(&data, 9);
        assert_eq!(inflate(&block, data.len()).as_deref(), Some(&data[..]));
        assert_eq!(inflate(&block, data.len() - 1), None);
        // 64 MiB of zeros in 64 KiB. Stop at the limit instead of unpacking everything.
        let bomb = deflate(&vec![0; 64 << 20], 9);
        assert!(bomb.len() < 1 << 17 && inflate(&bomb, 1 << 20).is_none());
        // One complete stream and nothing else.
        for bad in [&block[..block.len() - 1], &block[..2], b"", &data, &[&block[..], b"x"].concat(), &block.repeat(2)]
        {
            assert_eq!(inflate(bad, 1 << 20), None);
        }
        assert_eq!(inflate(&deflate(b"", 9), 10), None);
    }

    #[test]
    fn the_cid_of_a_model_covers_its_blocks() {
        let own = |blocks: &[&[u8]]| pin(*b"rule", blocks.iter().map(|data| deflate(data, 9)).collect());
        let (one, other) = (own(&[b"a\n"]).unwrap(), own(&[b"b\n"]).unwrap());
        assert_eq!(one.own().unwrap().definitions().unwrap(), b"a\n");
        assert_ne!(one.own().unwrap().parts, other.own().unwrap().parts);
        assert!(own(&[]).is_err() && own(&[b"a", b"b", b"c"]).is_err());
        // Two blocks share one limit.
        let half = vec![b' '; MAX_DEFINITIONS / 2 + 1];
        assert!(own(&[&half]).is_ok() && own(&[&half, &half]).is_err());
        // The models of the installation are no models of their own.
        let blocks = |all: &[&[u8]]| all.iter().map(|block| block.to_vec()).collect();
        let exit: [&[u8]; 2] = [crate::lean_source!("exit/model.zlib"), crate::lean_source!("exit/tail.zlib")];
        assert!(pin(*b"rule", blocks(&exit)).unwrap().own().is_none());
        assert!(pin(*b"rule", blocks(&[crate::lean_source!("bytecode/model.zlib")])).unwrap().own().is_none());
        assert!(pin(*b"rule", blocks(&exit[..1])).unwrap().own().is_some());
    }

    /// Lines of 1 KiB that zlib makes little smaller, so that a part holds no more than 1 MiB of them.
    fn noise(lines: usize) -> Vec<u8> {
        let mut text = Vec::with_capacity(lines << 10);
        for line in 0..lines {
            for word in 0..32u8 {
                let digest = crate::content::sha256(&[&line.to_le_bytes()[..], &[word]].concat());
                text.extend(digest.iter().map(|byte| b"abcdefghijklmnopqrstuvwxyz234567"[usize::from(byte & 31)]));
            }
            *text.last_mut().unwrap() = b'\n';
        }
        text
    }

    fn large(blocks: &[Vec<u8>]) -> Result<Rule> {
        pin_large(*b"rule", blocks.to_vec())
    }

    #[test]
    fn a_model_in_one_three_and_sixteen_parts() {
        for (lines, parts) in [(1, 1), (1024, 1), (1025, 2), (2500, 3), (16 << 10, 16)] {
            let text = noise(lines);
            let blocks = cut(&text).unwrap();
            assert_eq!(blocks.len(), parts, "{lines} lines");
            assert!(blocks.iter().all(|block| block.len() <= ipfs::MAX_BLOCK));
            let rule = large(&blocks).unwrap();
            let model = rule.own().unwrap();
            assert_eq!((model.encoding, model.parts.len()), (Encoding::V1, parts));
            assert_eq!(model.parts.last().unwrap().name, PARTS[parts - 1]);
            assert_eq!(model.definitions().unwrap(), text);
            // The same blocks as a model of the first encoding are another model, or none.
            assert!(pin(*b"rule", blocks).is_ok_and(|other| other != rule) || parts > 2);
        }
        // More text is cut into larger parts, which must still fit into a block each.
        let text = b"definitions\n".repeat((40 << 20) / 12);
        let blocks = cut(&text).unwrap();
        let sizes: Vec<_> = blocks.iter().map(|block| unpack(block, MAX_LARGE).unwrap().len()).collect();
        assert_eq!((sizes.len(), sizes[0], sizes[13]), (14, 3 << 20, text.len() - 13 * (3 << 20)));
        assert_eq!(large(&blocks).unwrap().own().unwrap().definitions().unwrap(), text);
        assert!(cut(&noise((16 << 10) + 1)).unwrap_err().text.contains("exceeds 1 MiB after compression"));
    }

    #[test]
    fn too_many_or_too_large_parts() {
        let text = noise((16 << 10) + 1);
        let blocks: Vec<_> = text.chunks(1 << 20).map(|part| deflate(part, 9)).collect();
        assert_eq!(blocks.len(), 17);
        assert_eq!(large(&blocks).unwrap_err().text, "Expected 1 to 16 parts of Lean definitions");
        assert!(large(&blocks[..16]).is_ok() && large(&[]).is_err());
        let lines = [&vec![b'x'; 5 << 20][..], b"\n"].concat().repeat(17);
        assert_eq!(cut(&lines).unwrap_err().text, "These Lean definitions need more than 16 parts");
        assert_eq!(cut(&lines[..lines.len() - (5 << 20) - 1]).unwrap().len(), 16);
        // A part is one block of at most 1 MiB.
        let big = deflate(&text[..2 << 20], 9);
        assert!(big.len() > ipfs::MAX_BLOCK && large(&[big]).is_err());
        // All parts together unpack to at most 96 MiB.
        let mut line = vec![b'x'; MAX_LARGE];
        *line.last_mut().unwrap() = b'\n';
        let whole = cut(&line).unwrap();
        assert!(whole.len() == 1 && large(&whole).is_ok());
        line.insert(0, b'x');
        assert!(cut(&line).is_err());
        assert_eq!(large(&[deflate(&line, 9)]).unwrap_err().text, "Invalid or oversized Lean definitions");
        let half = deflate(&line[MAX_LARGE / 2..], 9);
        assert!(large(std::slice::from_ref(&half)).is_ok());
        assert_eq!(large(&[half.clone(), half]).unwrap_err().text, "Invalid or oversized Lean definitions");
    }

    #[test]
    fn a_library_has_the_parts_and_limits_of_a_model() {
        let base = crate::identity::model_cid(large(&cut(b"model\n").unwrap()).unwrap().own().unwrap());
        let text = noise(2500);
        let blocks = cut(&text).unwrap();
        let library = Library::new(&base, blocks.clone()).unwrap();
        assert_eq!((library.base(), library.parts().len(), library.blocks()), (&base[..], 3, &blocks[..]));
        assert_eq!(library.text().unwrap(), text);
        let same: Vec<_> = large(&blocks).unwrap().own().unwrap().parts.clone();
        assert_eq!(library.parts(), same);
        let error = |blocks: &[Vec<u8>]| Library::new(&base, blocks.to_vec()).unwrap_err().text;
        // At most sixteen parts of at most 1 MiB, and 96 MiB of text.
        let many: Vec<_> = noise((16 << 10) + 1).chunks(1 << 20).map(|part| deflate(part, 9)).collect();
        assert_eq!(error(&many), "Expected 1 to 16 parts of Lean definitions");
        assert_eq!(error(&[]), "Expected 1 to 16 parts of Lean definitions");
        assert!(Library::new(&base, many[..16].to_vec()).is_ok());
        assert_eq!(error(&[deflate(&noise(2048), 9)]), "Invalid or oversized Lean definitions");
        let mut line = vec![b'x'; MAX_LARGE + 1];
        *line.last_mut().unwrap() = b'\n';
        assert_eq!(error(&[deflate(&line, 9)]), "Invalid or oversized Lean definitions");
        // The one way to cut the text, in whole lines.
        let moved = [blocks[0].clone(), blocks[2].clone(), blocks[1].clone()];
        assert!(error(&moved).contains("not cut into their parts"));
        assert!(error(&[deflate(b"a\nb", 9)]).contains("whole lines"));
        // Other parts or another base are another library.
        let swapped = Library::new(&base, vec![blocks[1].clone(), blocks[0].clone(), blocks[2].clone()]).unwrap();
        let other = Library::new(&crate::identity::library_cid(&library), blocks.clone()).unwrap();
        assert!(library != swapped && library != other);
        let keys = [&library, &swapped, &other].map(crate::identity::library_cid);
        assert!(keys[0] != keys[1] && keys[0] != keys[2] && keys[1] != keys[2]);
        // It rests on a list of links, which a DAG-CBOR CID names.
        for bad in ["", "other", &library.parts()[0].cid] {
            assert!(Library::new(bad, blocks.clone()).is_err(), "{bad}");
        }
        assert_eq!(
            Shelf { cid: "CID", path: Path::new("text") }.args(),
            ["--library", "CID", "text", "100663296", "120000000"].map(OsString::from)
        );
    }

    #[test]
    fn parts_are_cut_in_one_way() {
        let text = noise(2500);
        let blocks = cut(&text).unwrap();
        let pieces = |sizes: &[usize]| -> Vec<Vec<u8>> {
            let mut rest = &text[..];
            let cut = sizes.iter().map(|lines| {
                let (part, after) = rest.split_at(lines << 10);
                rest = after;
                deflate(part, 9)
            });
            cut.collect()
        };
        assert_eq!(pieces(&[1024, 1024, 452]), blocks);
        for other in [&[1024, 1023, 453][..], &[1000, 1024, 476], &[1024, 1024, 451, 1], &[1024, 452, 1024]] {
            let error = large(&pieces(other)).unwrap_err();
            assert_eq!(error.text, "These Lean definitions are not cut into their parts where the encoding cuts them");
        }
        // Text that fits into one part is one part, however small zlib makes two.
        let small = b"definitions\n".repeat(100);
        let halves = [deflate(&small[..600], 9), deflate(&small[600..], 9)];
        assert!(large(&[deflate(&small, 9)]).is_ok() && large(&halves).is_err());
        // Whole parts in another order are cut like a model. It is another one, with another CID.
        let swapped = [blocks[1].clone(), blocks[0].clone(), blocks[2].clone()];
        let (first, second) = (large(&blocks).unwrap(), large(&swapped).unwrap());
        assert_ne!(first.own().unwrap().definitions().unwrap(), second.own().unwrap().definitions().unwrap());
        assert_ne!(crate::identity::model_cid(first.own().unwrap()), crate::identity::model_cid(second.own().unwrap()));
        // A part holds whole lines.
        assert!(large(&[deflate(b"a\nb", 9)]).is_err() && large(&[deflate(b"a", 9), deflate(b"b\n", 9)]).is_err());
        assert!(cut(b"a\nb").is_err() && cut(b"").is_err() && large(&[deflate(b"", 9)]).is_err());
        // A line that no step can take is a part of its own.
        let wide = [&vec![b'x'; 7 << 20][..], b"\nshort\n", &vec![b'y'; 7 << 20], b"\n"].concat();
        let found = cut(&wide).unwrap();
        assert_eq!(found.len(), 3);
        assert!(large(&found).is_ok() && large(&[found[0].clone(), found[2].clone()]).is_ok());
    }
}
