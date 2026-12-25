//! The Lean definitions behind a rule. The CID of a rule covers them, so they are part of its meaning.
//!
//! A rule links its model, and the blocks behind that link say which model it is. Two models are also compiled
//! with the installation. The program brings their blocks along, and a rule that links the same blocks is
//! checked with the compiled module. The checker treats all models alike. The installed ones only save time.
use crate::{
    content::{Codec, cid},
    error::Result,
    inputs, invalid, lean_source, need,
};
use flate2::{Compress, Compression, Decompress, FlushCompress, FlushDecompress, Status};
use std::{
    ops::Deref,
    path::Path,
    sync::{Arc, LazyLock},
};

pub const MAX_EXPR: usize = 1 << 18;
pub const MAX_DEFINITIONS: usize = 1 << 24;
/// The blocks of a model, in decompression order.
pub const NAMES: [&[&str]; 2] = [&["model"], &["model", "tail"]];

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
    /// In decompression order.
    pub parts: Vec<Part>,
    /// The compressed blocks themselves.
    pub blocks: Vec<Vec<u8>>,
}

impl PartialEq for Model {
    fn eq(&self, other: &Self) -> bool {
        self.module == other.module && self.parts == other.parts
    }
}

impl Eq for Model {}

impl Model {
    /// The export of the model.
    pub fn definitions(&self) -> Result<Vec<u8>> {
        self.blocks
            .iter()
            .map(|block| unpack(block, MAX_DEFINITIONS))
            .collect::<Result<Vec<_>>>()
            .map(|all| all.concat())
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
        Ok(Self { module: "", parts, blocks })
    }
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

/// Write the rule's own model for the checker. None for an installed one.
pub fn stage(rule: &Rule, work: &Path) -> Result<Option<std::path::PathBuf>> {
    let Some(model) = rule.own() else { return Ok(None) };
    let path = work.join("definitions.ndjson");
    std::fs::write(&path, model.definitions()?).map_err(|err| crate::error::Error::file(&path, err))?;
    Ok(Some(path))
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
}
