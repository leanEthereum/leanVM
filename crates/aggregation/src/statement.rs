//! Claim-list digests and a node's public statement.

use super::cells::{VALUE_BYTES, cell_bytes, count, pack_16_bytes, value_cells};
use super::deferred::DeferredBytecodeClaim;
use super::guest::fiat_shamir_iv_scalars;
use super::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim};
use fiat_shamir_prover::merkle::hash_to_scalars;
use primitives::field::F128;

/// A claim's cells: the pubkey's two values ([`value_cells`]), then the message's two halves.
pub(super) const CLAIM_CELLS: usize = 6;
/// Claims the guest hashes a loop frame: whole block pairs.
pub(super) const CLAIM_GROUP: usize = 17;
const _: () = assert!((CLAIM_GROUP * CLAIM_CELLS * 16).is_multiple_of(2 * keccak256::RATE));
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

/// One scheme's declared claims, hashed plainly: each claim's cells, its pubkey then
/// the message it signed, and an empty list hashes the empty string. The guest
/// computes this same digest [`CLAIM_GROUP`] claims at a time (`claim_list_digest`).
pub(super) fn claim_list_digest(claims: impl IntoIterator<Item = impl IntoIterator<Item = F128>>) -> [F128; 2] {
    cell_hash(claims.into_iter().flatten())
}

/// A claim as the cells the guest hashes and its verifier reads: the pubkey's two values, the one every hash of
/// the scheme starts with first, then the message that pubkey signed.
fn claim_cells(first: &[u8; VALUE_BYTES], second: &[u8; VALUE_BYTES], message: &[u8; 32]) -> Vec<F128> {
    let cells = [value_cells(first), value_cells(second)].concat();
    let cells = [
        cells,
        vec![pack_16_bytes(&message[..16]), pack_16_bytes(&message[16..])],
    ]
    .concat();
    debug_assert_eq!(cells.len(), CLAIM_CELLS);
    cells
}

/// A leanXMSS claim's cells: the public parameter, the root, then the message.
pub(super) fn lean_xmss_claim_cells((pk, message): &LeanXmssClaim) -> Vec<F128> {
    let bytes = pk.to_bytes();
    let (root, _) = bytes.split_first_chunk().unwrap();
    claim_cells(lean_xmss::internals::pk_public_param(pk), root, message)
}

/// A leanSPHINCS claim's cells: `PK.seed`, `PK.root`, then the message.
pub(super) fn lean_sphincs_claim_cells((pk, message): &LeanSphincsClaim) -> Vec<F128> {
    let pk_seed = lean_sphincs::internals::pk_seed(pk);
    claim_cells(pk_seed, lean_sphincs::internals::pk_root(pk), message)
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
