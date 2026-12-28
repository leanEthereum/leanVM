// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Tower-field polynomial commitment infrastructure.
//!
//! Boolean witnesses are packed into `K = GF(2^64)` and WHIR opens them
//! over its cubic extension `E = GF(2^192)`.

// A CPU tier's copy links the crate it copies (`crates/tiers/generate.sh`).
#[cfg(leanvm_tier)]
extern crate base as _;

pub mod merkle;
pub mod ntt;
pub mod ood;
pub mod pack;
pub mod ring_switch;
pub mod stack_open;
pub(crate) mod tensor_algebra;
pub mod whir;
mod whir_induce;
mod whir_lanes;
mod whir_ntt_ext;
