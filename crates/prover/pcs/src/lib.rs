// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Tower-field polynomial commitment infrastructure.
//!
//! Boolean witnesses are packed into `K = GF(2^64)` and WHIR opens them
//! over its cubic extension `E = GF(2^192)`.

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

pub use ntt::LaneShape;
pub use stack_open::{PointOpening, RingSwitchOpen, StackClaim, open_points, project_claims};
pub use whir::{CommitOptions, Keccak256, Oracle, ProverData, TreeHash, commit_oracle};
