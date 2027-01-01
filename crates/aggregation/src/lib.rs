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
//! signature, the raw leanPCS statement (below) and each child claim, plus a final count,
//! so every declared claim is backed by a real signature, a verified statement or a
//! verified child.
//!
//! Those slots are one contiguous region per list, so the one range check a write
//! already needs also keeps a writer off the other lists' declared claims: that
//! is what makes the published split mean which scheme verified which claim, at
//! every level of the tree.
//!
//! A node also takes at most one raw leanPCS statement, an ordered list of 1 to 64 claims
//! with their opening proofs. It publishes that statement and its children's in a third list,
//! with its own region of slots: the guest verifies each opening proof and writes the
//! statement of the claims it verified into the slot it covers.
//!
//! A duplicate slot sits outside the prefix the digest hashes, so a claim in one is
//! covered and not published. `aggregate`'s `OutputClaims::Only` rests on that. A slot
//! holds an entry's five cells (`CLAIM_CELLS`), then its coverage mark. A signature's check
//! writes a claim's from the key and message it verifies.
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
mod lean_pcs_opening_proofs;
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
pub use node::aggregate;
pub use proof::AggregateProof;

/// The most children of a node.
pub const MAX_RECURSIONS: usize = 32;

/// Bumped when old proofs or signatures stop verifying.
pub const PROTOCOL_VERSION: u32 = 26;

pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

/// The fuzzer's hooks into the next node this thread aggregates.
#[cfg(feature = "fuzzing")]
#[doc(hidden)]
pub mod fuzzing {
    use super::hints::{EXECUTE_ONLY, FORGE, LEAF_LIE, REFUSAL, RUN};
    use primitives::field::F192;

    /// Edit the next node's hint streams, each a name and its entries in the order the guest pops them, before it is
    /// proved.
    pub fn forge_next(forge: impl FnOnce(&mut Vec<(String, Vec<Vec<F192>>)>) + 'static) {
        FORGE.with(|f| *f.borrow_mut() = Some(Box::new(move |hints| forge(&mut hints.0))));
    }

    /// Drop an edit or a stop no node took.
    pub fn disarm() {
        FORGE.with(|f| f.borrow_mut().take());
        EXECUTE_ONLY.with(|e| e.set(false));
        LEAF_LIE.take();
    }

    /// Stop the next node this thread aggregates after its run, with `AggregateError::ProvingFailed`.
    pub fn execute_next() {
        EXECUTE_ONLY.with(|e| e.set(true));
    }

    /// Make the next leaf this thread aggregates defer its value plus `delta`, in its hint and its statement: a lie
    /// the guest does not check, which only [`AggregateProof::verify`](super::AggregateProof::verify) refuses.
    pub fn lie_in_next_leaf(delta: F192) {
        LEAF_LIE.set(delta);
    }

    /// The run of the last node [`execute_next`] stopped: its stats and memory size, or why it failed.
    pub fn take_run() -> Option<Result<(isa::Stats, usize), String>> {
        RUN.with(|r| r.borrow_mut().take())
    }

    /// Why the prover refused the last node this thread aggregated.
    pub fn take_refusal() -> Option<String> {
        REFUSAL.with(|r| r.borrow_mut().take())
    }
}
