//! leanVM aggregates:
//! - leanXMSS signature (stateful, for the consensus layer)
//! - leanSPHINCS (stateless, for the execution layer)
//! - leanDA (PQ blobs)
//!
//! Backed by Lean 4 Clean-compiled fixed circuits (`lean_circuit`) and a single universal fixed-key recursion circuit.
//!
//! Example: [`crates/lean_vm/tests/api.rs`](https://github.com/leanEthereum/leanVM/blob/main/crates/lean_vm/tests/api.rs).

pub use claims::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim, OutputClaims};
pub use lean_circuit::agg::{MAX_RECURSIONS, PROTOCOL_VERSION};
pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

mod in_process;
pub use in_process::{__init_circuit_key, AggregateError, AggregateProof, aggregate, lean_da, setup};

pub mod lean_xmss {
    pub use lean_xmss::{
        DEFAULT_BOTTOM_TREE_CACHE_SIZE, LOG_LIFETIME, LeafIndex, LeanXmssExpandedSecretKey, LeanXmssPublicKey,
        LeanXmssSignature, MESSAGE_LEN, Message, PUB_KEY_SIZE, SECRET_KEY_LEN, SIG_SIZE, SecretKey, key_gen, sign,
        verify,
    };
}

pub mod lean_sphincs {
    pub use lean_sphincs::{
        LOG_LIFETIME, LeanSphincsPublicKey, LeanSphincsSignature, MESSAGE_LEN, Message, PUB_KEY_SIZE, SECRET_KEY_LEN,
        SIG_SIZE, SecretKey, key_gen, sign, verify,
    };
}

pub mod lean_vrf {
    pub use lean_vrf::{VRF_TREE_DEPTH, VrfKey, VrfProof, verify_vrf_proof};
}
