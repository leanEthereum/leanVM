//! leanVM aggregates:
//! - leanXMSS signature (stateful, for the consensus layer)
//! - leanSPHINCS (stateless, for the execution layer)
//! - leanDA (PQ blobs)
//!
//! Proving runs the stable prover, or with the `experimental_prover` feature the experimental one: the same proofs.
//! `cpu_tiers` adds the experimental prover's CPU tiers (`crates/experimental_tiers`), which `cargo vendor` cannot copy.
//!
//! Example: [`crates/lean_vm/tests/api.rs`](https://github.com/leanEthereum/leanVM/blob/main/crates/lean_vm/tests/api.rs).

pub use aggregation::{MAX_RECURSIONS, PROTOCOL_VERSION};
pub use claims::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim, OutputClaims};
pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

mod in_process;
pub use in_process::{AggregateError, AggregateProof, aggregate, lean_da, set_low_memory, setup};

pub mod lean_xmss {
    pub use lean_xmss::{
        DEFAULT_BOTTOM_TREE_CACHE_SIZE, LOG_LIFETIME, LeafIndex, LeanXmssExpandedSecretKey, LeanXmssPublicKey,
        LeanXmssSignature, MESSAGE_LEN, Message, PUB_KEY_SIZE, SECRET_KEY_LEN, SIG_SIZE, SecretKey, key_gen, sign,
        verify,
    };
}

/// Stateless leanSPHINCS signatures.
///
/// Prepare a signing key once to reuse its top Merkle tree across messages.
///
/// ```
/// use lean_vm::lean_sphincs::{LeanSphincsSigningKey, verify};
///
/// # let seed = [7; 32];
/// let signer = LeanSphincsSigningKey::from_seed(&seed);
/// let public_key = signer.public_key();
/// for message in [[1; 32], [2; 32]] {
///     let signature = signer.sign(&message);
///     assert!(verify(&public_key, &message, &signature));
/// }
/// ```
pub mod lean_sphincs {
    pub use lean_sphincs::{
        LOG_LIFETIME, LeanSphincsPublicKey, LeanSphincsSignature, LeanSphincsSigningKey, MESSAGE_LEN, Message,
        PUB_KEY_SIZE, SECRET_KEY_LEN, SIG_SIZE, SecretKey, key_gen, sign, verify,
    };
}

pub mod lean_vrf {
    pub use lean_vrf::{VRF_TREE_DEPTH, VrfKey, VrfProof, verify_vrf_proof};
}
