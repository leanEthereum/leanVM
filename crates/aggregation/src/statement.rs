//! Claim-list digests and a node's public statement.

use super::cells::{cell_bytes, count, low_limb, pack_16_bytes, word_bytes};
use super::deferred::DeferredBytecodeClaim;
use super::guest::fiat_shamir_iv_scalars;
use super::{AggregateClaims, LeanPcsStatement, LeanSphincsClaim, LeanXmssClaim};
use fiat_shamir_prover::merkle::hash_to_scalars;
use primitives::field::F192;

/// Entries the guest hashes a loop frame: 85 cells, five whole block pairs.
pub(super) const CLAIM_GROUP: usize = 17;
const _: () = assert!((CLAIM_GROUP * CLAIM_CELLS * 16).is_multiple_of(2 * keccak256::RATE));
/// Groups of [`CLAIM_GROUP`] the guest's main list loop hashes a frame.
pub(super) const BIG_GROUPS: usize = 8;
const CLAIM_BIG: usize = CLAIM_GROUP * BIG_GROUPS;

/// How the guest splits a list of `n` claims: the whole frames of [`CLAIM_BIG`], then
/// the whole groups of [`CLAIM_GROUP`], then the claims after them. Its own product
/// identity and range checks pin all three, so this only has to agree with them
/// (`list_split` in the guest). A list is never empty here: every list is
/// guarded at the call, since the guest hashes an empty one without a split at all.
pub(super) fn list_split(n: usize) -> Vec<F192> {
    assert!(n > 0, "an empty list has no split");
    let rest = n % CLAIM_BIG;
    vec![
        count(n / CLAIM_BIG),
        count(rest / CLAIM_GROUP),
        count(rest % CLAIM_GROUP),
    ]
}

/// One list's declared entries, hashed plainly: an entry's cells one after another, and an empty list hashes the
/// empty string. The guest computes this same digest [`CLAIM_GROUP`] entries at a time (`claim_list_digest`).
pub(super) fn claim_list_digest(entries: impl IntoIterator<Item = [F192; CLAIM_CELLS]>) -> [F192; 2] {
    cell_hash(entries.into_iter().flatten())
}

/// The cells an entry has in a list, 80 bytes, 16 a cell. A claim of either scheme is its key's root, its public
/// parameter `P`, then the message ([`claim_cells`]); a leanPCS statement is its 40 bytes, then zeros
/// ([`lean_pcs_cells`]).
pub(super) const CLAIM_CELLS: usize = 5;

/// The cells of a slot of the guest's claim tables (`SLOT_CELLS`): a claim's cells, then its coverage mark.
pub(super) const SLOT_CELLS: usize = CLAIM_CELLS + 1;

/// A leanPCS statement's cells in a list.
pub(super) fn lean_pcs_cells(statement: &LeanPcsStatement) -> [F192; CLAIM_CELLS] {
    let zero = F192::ZERO;
    [
        pack_16_bytes(statement),
        pack_16_bytes(&statement[16..]),
        low_limb(&statement[32..]),
        zero,
        zero,
    ]
}
/// The cells the guest hints for a raw signature's claim ([`claim_hint`]). The guest reads `h[0..6]`, the 32-bit
/// values, each as a value slot's second cell, and `h[6..13]` in `K`, in pairs and the last beside an edge cell.
pub(super) const CLAIM_HINT: usize = 13;

/// A hash value's bytes, a root or a public parameter.
type Value = [u8; 20];

/// A claim's cells in a list, its bytes `root | P | M` 16 a cell.
fn claim_cells(root: &Value, p: &Value, message: &[u8; 40]) -> [F192; CLAIM_CELLS] {
    let mut bytes = [0; CLAIM_CELLS * 16];
    bytes[..20].copy_from_slice(root);
    bytes[20..40].copy_from_slice(p);
    bytes[40..].copy_from_slice(message);
    std::array::from_fn(|k| pack_16_bytes(&bytes[16 * k..]))
}

/// What the guest hints for a raw signature's claim (`claim_cells` in the guest), each in a cell's low limb: `P`'s
/// words `P[0..4]` to `P[16..20]`, the root's bytes 16 to 20, its limbs `root[0..8]` and `root[8..16]`, then the
/// message's five limbs.
fn claim_hint(root: &Value, p: &Value, message: &[u8; 40]) -> Vec<F192> {
    let words = p.chunks(4).map(low_limb);
    let root_parts = [low_limb(&root[16..]), low_limb(&root[..8]), low_limb(&root[8..16])];
    let hint: Vec<F192> = words.chain(root_parts).chain(message.chunks(8).map(low_limb)).collect();
    debug_assert_eq!(hint.len(), CLAIM_HINT);
    hint
}

/// FRAME's first four bytes as the value of the high limb of the message digest's input cell 3, which holds them at
/// its bit 32, and its bytes 4 to 20, the input's cell 4: the same for every claim of a scheme.
pub(super) fn frame_parts(frame: &[u8; 20]) -> (F192, F192) {
    let first = u64::from(u32::from_le_bytes(frame[..4].try_into().unwrap())) << 32;
    (F192::new(first, 0, 0), pack_16_bytes(&frame[4..]))
}

/// A leanXMSS claim's cells in a list ([`CLAIM_CELLS`]).
pub(super) fn lean_xmss_claim_cells((pk, message): &LeanXmssClaim) -> [F192; CLAIM_CELLS] {
    use lean_xmss::internals::{pk_public_param, pk_root};
    claim_cells(pk_root(pk), pk_public_param(pk), message)
}

/// What the guest hints for a raw leanXMSS signature's claim ([`claim_hint`]).
pub(super) fn lean_xmss_claim_hint((pk, message): &LeanXmssClaim) -> Vec<F192> {
    use lean_xmss::internals::{pk_public_param, pk_root};
    claim_hint(pk_root(pk), pk_public_param(pk), message)
}

/// A leanSPHINCS claim's cells in a list ([`CLAIM_CELLS`]), `P` being `PK.seed`.
pub(super) fn lean_sphincs_claim_cells((pk, message): &LeanSphincsClaim) -> [F192; CLAIM_CELLS] {
    use lean_sphincs::internals::{pk_root, pk_seed};
    claim_cells(pk_root(pk), pk_seed(pk), message)
}

/// What the guest hints for a raw leanSPHINCS signature's claim ([`claim_hint`]).
pub(super) fn lean_sphincs_claim_hint((pk, message): &LeanSphincsClaim) -> Vec<F192> {
    use lean_sphincs::internals::{pk_root, pk_seed};
    claim_hint(pk_root(pk), pk_seed(pk), message)
}

// The guest reads both schemes' message digests as `R | P | root | FRAME | M | tail`, 16 bytes a cell: P from byte 20,
// the root from byte 40, the message from byte 80, one block.
const _: () = {
    use lean_sphincs::internals as sp;
    use lean_xmss::internals as lx;
    assert!(lx::N == 20 && sp::N == 20 && lx::FRAME.len() == 20 && sp::FRAME.len() == 20);
    assert!(lean_xmss::MESSAGE_LEN == 40 && lean_sphincs::MESSAGE_LEN == 40);
    assert!(lx::DIGEST_INPUT_LEN == 124 && sp::DIGEST_INPUT_LEN == 120);
};

/// The statement's fixed header, ahead of the deferred cells: the IV, the three
/// claim-list digests (leanXMSS, leanSPHINCS, leanPCS statements), and the DA digest
/// ([`verifier::da::digest`]).
/// Fed to the guest as `STMT_HEADER`, which pins where its deferred cells start;
/// the header cells themselves are written out again there, and only the
/// end-to-end statement check holds the two spellings together.
pub(super) const STATEMENT_HEADER: usize = 10;

/// A plain hash over cells: what the guest gets from `keccak_cells` over the same cells.
fn cell_hash(cells: impl IntoIterator<Item = F192>) -> [F192; 2] {
    hash_to_scalars(&keccak256::hash(&cell_bytes(cells)))
}

/// A node's public statement, hashed to the two words the VM publishes as its public input. The
/// guest's `statement_digest` computes exactly this, both for itself and when it
/// rebuilds a child's, which is what forces a whole tree onto one bytecode and
/// each child's claims, bound by the three list digests, onto its parent's lists.
///
/// Fixed-length preimage, so a plain hash, with no domain tag of its own: every
/// field has a fixed width, and the header leads with the environment digest, which
/// binds this bytecode and the proof system's version and so already separates the
/// preimage from every other use of the hash here. The header cells, each a digest half
/// hashed as its two lanes, then the deferred words, 24 bytes each ([`word_bytes`]).
/// Each list's digest binds its own length through the hash's padding, so the three
/// digests bind the three lists whole.
pub(super) fn statement_digest(claims: &AggregateClaims, defer: &DeferredBytecodeClaim) -> [F192; 2] {
    let header: [[F192; 2]; STATEMENT_HEADER / 2] = [
        fiat_shamir_iv_scalars(),
        claim_list_digest(claims.lean_xmss.iter().map(lean_xmss_claim_cells)),
        claim_list_digest(claims.lean_sphincs.iter().map(lean_sphincs_claim_cells)),
        claim_list_digest(claims.lean_pcs.iter().map(lean_pcs_cells)),
        hash_to_scalars(&verifier::da::digest(claims.da_commitment)),
    ];
    let mut preimage = cell_bytes(header.into_iter().flatten());
    preimage.extend(word_bytes(defer.to_words()));
    hash_to_scalars(&keccak256::hash(&preimage))
}
