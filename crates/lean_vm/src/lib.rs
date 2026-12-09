//! leanVM aggregates:
//! - leanXMSS signature (stateful, for the consensus layer)
//! - leanSPHINCS (stateless, for the execution layer)
//! - LeanDA (PQ blobs)
//!
//! Proving runs the stable prover, or with the `experimental_prover` feature the experimental one: the same proofs.
//! `cpu_tiers` adds the experimental prover's CPU tiers (`crates/experimental_tiers`), which `cargo vendor` cannot copy.
//!
//! Example: [`crates/lean_vm/tests/api.rs`](https://github.com/leanEthereum/leanVM/blob/main/crates/lean_vm/tests/api.rs).

use ::lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use ::lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
pub use aggregation::{AggregateError, AggregateProof, MAX_RECURSIONS, PROTOCOL_VERSION};
pub use claims::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim, OutputClaims};
use isa::Prover;
pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

#[cfg(feature = "experimental_prover")]
type P = experimental_dispatch::ExperimentalProver;
#[cfg(not(feature = "experimental_prover"))]
type P = stable_lean_vm_core::StableProver;

/// Call this function before generating / verifying proofs: it starts the prover's thread pool, with `threads` threads
/// (0: one per physical core), picks the experimental prover's CPU tier, and builds the aggregation program.
///
/// # Panics
/// If the pool already runs with another thread count, or `LEANVM_TIER` names a tier this build does not run on this CPU.
pub fn setup(threads: usize) {
    P::set_num_threads(threads);
    P::init();
    aggregation::unified_guest();
}

/// When `on`, the experimental prover keeps an L0 codeword only up to 1 GiB, not 4 GiB: lower peak memory for large
/// proofs, slower proving. Off by default. The stable prover, and macOS on Apple silicon, ignore it.
pub fn set_low_memory(on: bool) {
    P::set_low_memory(on);
}

/// Runs `f(i)` for every `i < n` on the prover's thread pool. `f` must not use the pool itself.
#[doc(hidden)]
pub fn __map_collect<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    P::map_collect(n, f)
}

/// Aggregate leanXMSS and leanSPHINCS signatures, blobs and the claims of child proofs.
///
/// - `children`: at most [`MAX_RECURSIONS`], each with its claims.
/// - `raw_lean_xmss`, `raw_lean_sphincs`: `(public_key, message, signature)`, in any order.
/// - `blobs`: the encoded blobs, if any ([`lean_da::BlobMatrix::build`]).
/// - `output`: which covered claims the proof attests.
/// - `log_inv_rate`: the code rate's log, in [`MIN_LOG_INV_RATE`]..=[`MAX_LOG_INV_RATE`]; higher gives a smaller proof
///   but slower proving.
///
/// # Errors
///
/// [`AggregateError`] says why there is no proof.
///
/// Calls run one at a time: a second waits for the first.
///
/// # WARNING
/// - Signatures and children must be valid (children checked with [`AggregateProof::verify`]): otherwise proving fails.
pub fn aggregate(
    children: &[(AggregateClaims, AggregateProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, ::lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, ::lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof), AggregateError> {
    aggregation::aggregate::<P>(children, raw_lean_xmss, raw_lean_sphincs, blobs, output, log_inv_rate)
        .map(|(claims, proof, _)| (claims, proof))
}

/// The leanXMSS signature scheme.
pub mod lean_xmss {
    pub use lean_xmss::{
        LOG_LIFETIME, LeafIndex, LeanXmssExpandedSecretKey, LeanXmssPublicKey, LeanXmssSignature, MESSAGE_LEN, Message,
        PUB_KEY_SIZE, SECRET_KEY_LEN, SIG_SIZE, SecretKey, key_gen, sign, verify,
    };
}

/// The leanSPHINCS signature scheme.
pub mod lean_sphincs {
    pub use lean_sphincs::{
        LeanSphincsExpandedSecretKey, LeanSphincsPublicKey, LeanSphincsSignature, MESSAGE_LEN, Message, PUB_KEY_SIZE,
        Profile, SECRET_KEY_LEN, SIG_SIZE, SecretKey, key_gen, sign, verify,
    };
}

/// leanVRF, a Merkle tree over SHAKE256 with one leaf per slot.
pub mod lean_vrf {
    pub use lean_vrf::{VRF_TREE_DEPTH, VRF_VALUE_LEN, VrfKey, VrfProof, VrfValue, verify_vrf_proof};
}

/// LeanDA blobs: their encoding, their commitment, and the check of one cell against it.
pub mod lean_da {
    pub use lean_da::{
        BLOB_SYMBOLS, Blob, BlobCountError, BlobMatrix, CELL_SYMBOLS, CELLS_PER_ROW, Codeword, DA_MAX_ROWS,
        MERKLE_PATH_LEN, Symbol, verify_cell,
    };
}
