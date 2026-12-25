//! Check a rule about a smart contract's bytecode with a published proof, on your own machine.
#![deny(unsafe_code)]

pub mod bundle;
pub mod cache;
pub mod catalog;
pub mod cli;
pub mod commands;
pub mod composition;
pub mod content;
pub mod display;
pub mod dnssec;
pub mod domains;
pub mod ens;
pub mod error;
pub mod ethereum;
pub mod gateway;
pub mod http;
pub mod identity;
pub mod inputs;
pub mod ipfs;
pub mod json;
pub mod lean;
pub mod library;
pub mod manual;
pub mod models;
pub mod predicate;
pub mod project;
pub mod property_dag;
pub mod proving;
pub mod resolver;
pub mod sys;
pub mod toolchain;
pub mod uint;
pub mod verifier;
pub mod world;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");
