//! Resolve one contract and share its pinned observations across a wallet check.
#![allow(unused_variables)] // Remove with the last todo!().
use crate::{error::Result, uint::U256};
use serde_json::Value;
use std::{cell::RefCell, collections::BTreeMap, path::PathBuf};

/// Ethereum mainnet, four independent operators without registration. ETH_RPC_URL replaces them.
pub const PUBLIC: [&str; 4] = [
    "https://ethereum-rpc.publicnode.com",
    "https://mainnet.gateway.tenderly.co",
    "https://ethereum.public.blockpi.network/v1/rpc/public",
    "https://eth-mainnet.public.blastapi.io",
];

/// What to check: a contract on the chain, or a file with runtime bytecode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    Address(String),
    File(PathBuf),
}

/// url: ENS_RPC_URL for lookups of names, otherwise None.
pub fn rpc(method: &str, params: Value, url: Option<&str>) -> Result<Value> {
    todo!()
}

#[derive(Debug, Clone, Default)]
pub struct Snapshot {
    pub code: Vec<u8>,
    pub address: Option<String>,
    pub block: Option<String>,
    pub block_hash: Option<String>,
    observed: RefCell<BTreeMap<String, U256>>,
}

impl Snapshot {
    /// Runtime bytecode without a deployment.
    pub fn local(code: Vec<u8>) -> Self {
        Self { code, ..Self::default() }
    }

    /// source=runtime, or the block and the preset service that was used.
    pub fn provenance(&self) -> String {
        todo!()
    }

    /// Only chain sources reach here. Local expectations are never cached.
    pub fn observe(&self, source: &str) -> Result<U256> {
        todo!()
    }

    /// The address in the slot of a source like code:SLOT. Refuse truncation, packed pointers and self-links.
    pub fn dependency(&self, source: &str) -> Result<String> {
        todo!()
    }

    /// Read a related deployment at this exact block, never at a new head.
    pub fn at(&self, address: &str) -> Result<Snapshot> {
        todo!()
    }
}

pub fn subject(target: &Target) -> Result<Snapshot> {
    todo!()
}
