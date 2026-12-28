//! leanVM aggregates:
//! - leanXMSS signature (stateful, for the consensus layer)
//! - leanSPHINCS (stateless, for the execution layer)
//! - LeanDA (PQ blobs)
//! - leanPCS statements, each the hash of a list of claims whose opening proofs a proof of the tree verifies
//!
//! `cpu_tiers` adds the prover's CPU tiers (`crates/tiers`), which `cargo vendor` cannot copy.
//!
//! Example: [`crates/lean_vm/tests/api.rs`](https://github.com/leanEthereum/leanVM/blob/main/crates/lean_vm/tests/api.rs).

use ::lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use ::lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
pub use aggregation::{AggregateError, AggregateProof, MAX_RAW_LEAN_PCS_CLAIMS, MAX_RECURSIONS, PROTOCOL_VERSION};
pub use claims::{AggregateClaims, LeanPcsStatement, LeanSphincsClaim, LeanXmssClaim, OutputClaims};
use dispatch::TieredProver as P;
pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

/// Call this function before generating / verifying proofs: it starts the prover's thread pool, with `threads` threads
/// (0: one per physical core, less one performance core on a host with efficiency cores), picks the prover's CPU tier,
/// and builds the aggregation program.
///
/// # Panics
/// If the pool already runs with another thread count, or `LEANVM_TIER` names a tier this build does not run on this CPU.
pub fn setup(threads: usize) {
    P::set_num_threads(threads);
    P::init();
    aggregation::unified_guest();
}

/// When `on`, the prover keeps an L0 codeword only up to 1 GiB, not 4 GiB: lower peak memory for large proofs, slower
/// proving. Off by default. macOS on Apple silicon ignores it.
pub fn set_low_memory(on: bool) {
    P::set_low_memory(on);
}

/// Runs `f(i)` for every `i < n` on the prover's thread pool. `f` must not use the pool itself.
#[doc(hidden)]
pub fn __map_collect<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    P::map_collect(n, f)
}

/// Aggregate leanXMSS and leanSPHINCS signatures, leanPCS opening proofs, blobs and the claims of child proofs.
///
/// - `children`: at most [`MAX_RECURSIONS`], each with its claims.
/// - `raw_lean_xmss`, `raw_lean_sphincs`: `(public_key, message, signature)`, in any order.
/// - `raw_lean_pcs`: the `(claim, opening_proof)` pairs of the node's one raw leanPCS statement, in order, at most
///   [`MAX_RAW_LEAN_PCS_CLAIMS`]. If there are any, the node covers [`lean_pcs::statement`] of the claims. An opening
///   proof that [`lean_pcs::verify`] refuses gives [`AggregateError::InvalidOpeningProof`].
/// - `lean_pcs_merge`: the claim hashes ([`lean_pcs::claim_hash`]) of two statements in the children's lists, the
///   same one twice if wanted, at most [`lean_pcs::MAX_CLAIMS_PER_STATEMENT`] together. The node covers the statement
///   of all of them, the first's then the second's ([`lean_pcs::statement_of_hashes`]).
/// - `blobs`: the encoded blobs, if any ([`lean_da::BlobMatrix::build`]).
/// - `output`: which covered claims the proof attests.
/// - `log_inv_rate`: the code rate's log, in [`MIN_LOG_INV_RATE`]..=[`MAX_LOG_INV_RATE`]; higher gives a smaller proof
///   but slower proving.
/// - The node weighs at most `200000`: `8200` a child, `800` a blob, `16` a raw leanXMSS claim, `100` a raw
///   leanSPHINCS claim, `12500` a raw leanPCS opening proof, `750` a merge, `1` a child's claim of any list.
///
/// # Errors
///
/// [`AggregateError`] says why there is no proof.
///
/// Calls run one at a time: a second waits for the first.
///
/// # Panics
/// As [`setup`] does, when it has not run.
///
/// # WARNING
/// - Children must be valid, checked with [`AggregateProof::verify`]: an invalid one can make proving fail.
pub fn aggregate(
    children: &[(AggregateClaims, AggregateProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, ::lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, ::lean_sphincs::Message, LeanSphincsSignature)>,
    raw_lean_pcs: Vec<(lean_pcs::LeanPcsClaim, Vec<u8>)>,
    lean_pcs_merge: Option<(&[lean_pcs::ClaimHash], &[lean_pcs::ClaimHash])>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof), AggregateError> {
    aggregation::aggregate(
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        raw_lean_pcs,
        lean_pcs_merge,
        blobs,
        output,
        log_inv_rate,
    )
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
        SECRET_KEY_LEN, SIG_SIZE, SIGNATURE_LIMIT, SecretKey, key_gen, sign, verify,
    };
}

/// leanPCS, a polynomial commitment on leanVM's WHIR: the prover and the verifier of an opening proof, and the
/// statement of a list of claims, which an aggregate proof carries.
pub mod lean_pcs {
    pub use lean_pcs::{
        ClaimHash, Commitment, Committed, DIGEST_BYTES, Digest, LeanPcsClaim, MAX_CLAIMS_PER_STATEMENT, MAX_VARIABLES,
        MIN_VARIABLES, STATEMENT_BYTES, VERSION, claim_hash, commit, open, statement, statement_of_hashes, verify,
    };
    /// The field of a claim's out-of-domain value, point and value.
    pub use verifier::E;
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
