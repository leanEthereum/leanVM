//! The prover on the test programs the Lean back end compiled (`tests/compiled/`), and the `verifier` crate pinned
//! against `cpu::prove` on the proof of one of them (`fixture.rs`). One binary, so that they share its initialization
//! caches.

mod common;

mod fixes;
mod fixture;
mod inputs;
mod low_memory;
mod portable_verifier;
mod vm;
mod vm_proofs;
