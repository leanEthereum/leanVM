//! leanCircuit's prover: a fixed circuit proved over leanVM's proof system, with no virtual machine.
//!
//! A circuit is the verifier crate's description: tables of committed and structure columns, degree-two constraints,
//! and tuples flushed to one bus.
//! This crate takes a circuit and its witness and produces the proof that verifier checks.
//! It reuses the stable prover's commitment, bus, table sumcheck and Keccak reduction unchanged.
//!
//! The programs are circuits of their own, each with the witness it takes: leanXMSS, leanSPHINCS and leanDA.

pub mod agg;
mod check;
pub mod clean;
pub mod programs;
mod prove;
pub mod recursion;
mod witness;

pub use check::{CheckError, check};
pub use prove::{ProveError, Stats, prove, prove_with_iv};
pub use witness::{CircuitWitness, KECCAK_FULL, KECCAK_REQ, KECCAK_WIDE, KeccakCall, TableWitness};

/// `stage!("name", || ...)`: one named prover stage, in its own `tracing` span.
macro_rules! stage {
    ($name:literal, $f:expr) => {
        tracing::info_span!($name).in_scope($f)
    };
}
pub(crate) use stage;
