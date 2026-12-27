//! Recursive aggregation of signature claims, leanPCS statements and LeanDA blobs, proved by
//! [`dispatch::TieredProver`].
//!
//! One bytecode (`guest/compiled.txt`, compiled from `formal/Proofs/lean_vm/LeanVM/Guest/Program/`) serves
//! every node of an aggregation tree.
//!
//! A node verifies `n_raw_lean_xmss` leanXMSS signatures, `n_raw_lean_sphincs` leanSPHINCS
//! signatures and `n_children` sub-proofs **of this same bytecode**, and
//! by default publishes the sorted deduplicated union of their signer sets. A claim
//! of either scheme is a `(pubkey, message)` pair; a leanXMSS signature carries its own
//! leaf index, which the statement does not record. Coverage is what carries the
//! security claim: a write-once slot per declared claim, written once by each raw
//! signature, each raw leanPCS statement (below) and each child claim, plus a final count,
//! so every declared claim is backed by a real signature, a verified statement or a
//! verified child.
//!
//! Those slots are one contiguous region per list, so the one range check a write
//! already needs also keeps a writer off the other lists' declared claims: that
//! is what makes the published split mean which scheme verified which claim, at
//! every level of the tree.
//!
//! A node also takes leanPCS statements, each of an ordered list of claims with their
//! opening proofs, and publishes them in one more list, with its own region of slots. A raw
//! statement's check verifies the opening proof of each of its claims and writes the statement
//! of the bytes it verified into the slot it covers. A node's raw statements hold at
//! most 16 claims in all.
//!
//! A duplicate slot sits outside the prefix the digest hashes, so a claim in one is
//! covered and not published. `aggregate`'s `OutputClaims::Only` rests on that. A slot
//! holds six cells: an entry's five, 80 bytes in all, then its coverage mark. A claim's are
//! its root, P and message, which a signature's check writes from the key and message it
//! verifies; a statement's are its 40 bytes then 40 zero bytes.
//!
//! The bytecode is compiled to a fixed point on its own size
//! ([`unified_guest`]): the recursion placeholders depend on the inner bytecode
//! size, and here the inner bytecode is this one. Its digest does not need a
//! fixed point, riding the statement instead of the code. The compiled guest
//! (`guest/compiled.txt`) is not committed: `build.rs` downloads it, or compiles it with
//! `formal/Proofs/lean_vm/scripts/compile-guest` when its Lean sources changed, and embeds it only
//! with the hash committed in `guest/digests.txt`.
//!
//! One fixed polynomial, the stacked bytecode, is too
//! big to evaluate in-circuit, so each node exports one deferred claim on it
//! and batches its children's carried claims with the fresh ones its
//! verifications raise (`doc/leanvm/main.tex` §Deferred evaluation claims). Only
//! the root's is discharged natively, by [`AggregateProof::verify`].
//!
//! `gen_verify` derives the guest's whole witness for a child from the layout
//! of the inner program (the prover's `cpu::layout`) and the summary the `verifier`
//! crate reads out of the child's proof.

mod cells;
mod child;
mod claim_pool;
mod coverage;
mod deferred;
mod error;
mod guest;
mod hints;
mod lean_pcs_openings;
mod node;
mod placeholders;
mod proof;
#[cfg(any(test, feature = "signers-cache"))]
pub mod signers_cache;
mod statement;
#[cfg(test)]
mod tests;

pub use claims::{AggregateClaims, LeanPcsStatement, LeanSphincsClaim, LeanXmssClaim, OutputClaims};
pub use error::AggregateError;
pub use guest::unified_guest;
pub use node::{MAX_RAW_LEAN_PCS_OPENINGS, aggregate};
pub use proof::AggregateProof;

/// The most children of a node. [`aggregate`]'s size budget admits fewer.
pub const MAX_RECURSIONS: usize = 32;

/// Bumped when old proofs or signatures stop verifying.
pub const PROTOCOL_VERSION: u32 = 18;

pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};
