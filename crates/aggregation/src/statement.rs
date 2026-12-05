//! Claim-list digests and a node's public statement.

use super::cells::{cell_bytes, count, pack_16_bytes};
use super::deferred::DeferredBytecodeClaim;
use super::guest::fiat_shamir_iv_scalars;
use super::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim};
use fiat_shamir_prover::merkle::hash_to_scalars;
use primitives::field::F128;

/// Cells per declared claim: leanXMSS holds a 40-byte pubkey and 32-byte message in 5 cells
/// (`[root[0..16], pp[0..16], root[16..20] | pp[16..20] << 32, msg[0..16], msg[16..32]]`),
/// leanSPHINCS holds a 32-byte pubkey and 32-byte message in 4 cells.
pub(super) const LX_CLAIM_CELLS: usize = 5;
pub(super) const SP_CLAIM_CELLS: usize = 4;

/// Claims the guest hashes a loop frame: 17 claims is a whole number of block pairs for both
/// 5-cell leanXMSS claims (`17 * 80 = 5 * 272`) and 4-cell leanSPHINCS claims (`17 * 64 = 4 * 272`).
pub(super) const CLAIM_GROUP: usize = 17;
const _: () = assert!((CLAIM_GROUP * LX_CLAIM_CELLS * 16).is_multiple_of(2 * keccak256::RATE));
const _: () = assert!((CLAIM_GROUP * SP_CLAIM_CELLS * 16).is_multiple_of(2 * keccak256::RATE));
/// Groups of [`CLAIM_GROUP`] the guest's main list loop hashes a frame.
pub(super) const BIG_GROUPS: usize = 8;
const CLAIM_BIG: usize = CLAIM_GROUP * BIG_GROUPS;

/// How the guest splits a list of `n` claims: the whole frames of [`CLAIM_BIG`], then
/// the whole groups of [`CLAIM_GROUP`], then the claims after them. Its own product
/// identity and range checks pin all three, so this only has to agree with them
/// (`list_split` in the guest). A list is never empty here: both claim lists are
/// guarded at the call, since the guest hashes an empty one without a split at all.
pub(super) fn list_split(n: usize) -> Vec<F128> {
    assert!(n > 0, "an empty list has no split");
    let rest = n % CLAIM_BIG;
    vec![
        count(n / CLAIM_BIG),
        count(rest / CLAIM_GROUP),
        count(rest % CLAIM_GROUP),
    ]
}

/// One scheme's declared claims, hashed plainly as its cells, and an empty list hashes
/// the empty string. The guest computes this same digest [`CLAIM_GROUP`] claims at a time
/// (`claim_list_digest`).
pub(super) fn claim_list_digest<const C: usize>(claims: impl IntoIterator<Item = [F128; C]>) -> [F128; 2] {
    cell_hash(claims.into_iter().flatten())
}

pub(super) fn lean_xmss_claim_cells((pk, message): &LeanXmssClaim) -> [F128; LX_CLAIM_CELLS] {
    let pk = pk.to_bytes();
    let root_hi = u64::from(u32::from_le_bytes(pk[16..20].try_into().unwrap()));
    let pp_hi = u64::from(u32::from_le_bytes(pk[36..40].try_into().unwrap()));
    [
        pack_16_bytes(&pk[0..16]),
        pack_16_bytes(&pk[20..36]),
        F128::new(root_hi | (pp_hi << 32), 0),
        pack_16_bytes(&message[..16]),
        pack_16_bytes(&message[16..]),
    ]
}

pub(super) fn lean_sphincs_claim_cells((pk, message): &LeanSphincsClaim) -> [F128; SP_CLAIM_CELLS] {
    let pk = pk.to_bytes();
    [
        pack_16_bytes(&pk[..16]),
        pack_16_bytes(&pk[16..]),
        pack_16_bytes(&message[..16]),
        pack_16_bytes(&message[16..]),
    ]
}

/// The statement's fixed header, ahead of the deferred cells: the IV, the two
/// claim-list digests (leanXMSS then leanSPHINCS), and the DA digest ([`verifier::da::digest`]).
/// Fed to the guest as `STMT_HEADER`, which pins where its deferred cells start;
/// the header cells themselves are written out again there, and only the
/// end-to-end statement check holds the two spellings together.
pub(super) const STATEMENT_HEADER: usize = 8;

/// A plain hash over cells: what the guest gets from `keccak_cells` over the same cells.
fn cell_hash(cells: impl IntoIterator<Item = F128>) -> [F128; 2] {
    hash_to_scalars(&keccak256::hash(&cell_bytes(cells)))
}

/// A node's public statement, hashed to the two words the VM publishes as its public input. The
/// guest's `statement_digest` computes exactly this, both for itself and when it
/// rebuilds a child's, which is what forces a whole tree onto one bytecode and
/// each child's claims, bound by the two list digests, onto its parent's lists.
///
/// Fixed-length preimage, so a plain hash, with no domain tag of its own: every
/// field has a fixed width, and the header leads with the environment digest, which
/// binds this bytecode and the proof system's version and so already separates the
/// preimage from every other use of the hash here. The header cells, then the
/// deferred cells, each hashed as its two lanes. Each claim list's digest binds its
/// own length through the hash's padding, so the pair binds both lists whole.
pub(super) fn statement_digest(claims: &AggregateClaims, defer: &DeferredBytecodeClaim) -> [F128; 2] {
    let header: [[F128; 2]; STATEMENT_HEADER / 2] = [
        fiat_shamir_iv_scalars(),
        claim_list_digest(claims.lean_xmss.iter().map(lean_xmss_claim_cells)),
        claim_list_digest(claims.lean_sphincs.iter().map(lean_sphincs_claim_cells)),
        hash_to_scalars(&verifier::da::digest(claims.da_commitment)),
    ];
    cell_hash(header.into_iter().flatten().chain(defer.to_words()))
}
