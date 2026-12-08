#![forbid(unsafe_code)]
//! Zero-trust multi-kernel Lean 4 (`--trust=0` + `con-ron` + `nanoda_bin`) verification harness
//! and Spec-vs-Silicon false-green receipt evaluator.

pub mod dlp;
pub mod error;
pub mod falsifier;
pub mod harness;
pub mod lexer;
pub mod runner;
pub mod sandbox;
pub mod sha256;
pub mod silicon_gate;
pub mod tokenizer;
pub mod triple_kernel;
