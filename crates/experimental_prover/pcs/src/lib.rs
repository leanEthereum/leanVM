// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Tower-field polynomial commitment infrastructure.
//!
//! Boolean witnesses are packed into `K = GF(2^64)` and WHIR opens them
//! over its cubic extension `E = GF(2^192)`.

pub mod merkle;
pub mod ntt;
mod pack;
mod ring_switch;
mod stack_open;
mod tensor_algebra;
pub mod whir;
mod whir_induce;
mod whir_lanes;
mod whir_ntt_ext;

pub use stack_open::{Committed, RingPiece, RingSwitchClaim, RingSwitchOpen, StackClaim, SumPart, commit, open};
