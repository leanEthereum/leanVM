//! Claim-list digests and a node's public statement.

use super::cells::{cell_bytes, count};
use super::deferred::DeferredBytecodeClaim;
use super::guest::fiat_shamir_iv_scalars;
use super::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim};
use fiat_shamir_prover::merkle::hash_to_scalars;
use primitives::field::F128;

/// Claims the guest hashes a loop frame: 34 cells, two whole block pairs.
pub(super) const CLAIM_GROUP: usize = 17;
const _: () = assert!((CLAIM_GROUP * 32).is_multiple_of(2 * keccak256::RATE));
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

/// One scheme's declared claims, hashed plainly: a claim's cells one after another, and an empty list hashes the
/// empty string. The guest computes this same digest [`CLAIM_GROUP`] claims at a time (`claim_list_digest`).
pub(super) fn claim_list_digest<const W: usize>(claims: impl IntoIterator<Item = [F128; W]>) -> [F128; 2] {
    cell_hash(claims.into_iter().flatten())
}

/// A claim's cells, either scheme's: `P` as `QP0 = (0, P[0..8])` and `QP1 = (P[8..16], P[16..18])`, the lanes a hash
/// input's odd layout reads it in, then the first block of the message digest's input, leanSPHINCS's
/// `R | P | root | FRAME | M` padded or leanXMSS's `R | P | root | FRAME | M | BE32(leaf index)` with the index zero,
/// `R` zero, as its lanes 2 to 7 and 12 to 16 two a cell (`M2` the last lane and zero). The guest reads FRAME's lanes 8
/// to 11 as constants ([`frame_cells`]), hints `R` and adds the leaf index to lane 16.
fn packed_claim_cells(p: &[u8; 18], input: &[u8]) -> [F128; LX_INPUT] {
    let lanes = digest_lanes(input);
    let lane = |bytes: &[u8]| {
        let mut out = [0; 8];
        out[..bytes.len()].copy_from_slice(bytes);
        u64::from_le_bytes(out)
    };
    let cell = |a: usize, b: Option<usize>| F128::new(lanes[a], b.map_or(0, |b| lanes[b]));
    [
        F128::new(0, lane(&p[..8])),
        F128::new(lane(&p[8..16]), lane(&p[16..])),
        cell(2, Some(3)),
        cell(4, Some(5)),
        cell(6, Some(7)),
        cell(12, Some(13)),
        cell(14, Some(15)),
        cell(16, None),
    ]
}

/// The cells a leanXMSS claim has, and the cells it is the hash of.
pub(super) const LX_CLAIM: usize = 2;
pub(super) const LX_INPUT: usize = 8;

/// The rate lanes of the message digest's first block, its input of at most a block, padded if shorter.
fn digest_lanes(input: &[u8]) -> [u64; 17] {
    let mut block = [0; keccak256::RATE];
    block[..input.len()].copy_from_slice(input);
    if input.len() < keccak256::RATE {
        block[input.len()] ^= keccak256::PAD_FIRST;
        block[keccak256::RATE - 1] ^= keccak256::PAD_LAST;
    }
    std::array::from_fn(|l| u64::from_le_bytes(block[8 * l..][..8].try_into().unwrap()))
}

/// FRAME's lanes 8 to 11 of a message digest's block, two cells, the same for every claim of a scheme.
fn frame_cells(input: &[u8]) -> [F128; 2] {
    let lanes = digest_lanes(input);
    [F128::new(lanes[8], lanes[9]), F128::new(lanes[10], lanes[11])]
}

/// A leanXMSS claim's two cells: the hash of its [`lean_xmss_claim_input`], which the guest hints and hashes in one
/// row.
pub(super) fn lean_xmss_claim_cells(claim: &LeanXmssClaim) -> [F128; LX_CLAIM] {
    cell_hash(lean_xmss_claim_input(claim))
}

/// The cells a leanXMSS claim is the hash of ([`packed_claim_cells`]): a claim holds no leaf index.
pub(super) fn lean_xmss_claim_input((pk, message): &LeanXmssClaim) -> [F128; LX_INPUT] {
    use lean_xmss::internals::{RANDOMIZER_LEN, digest_input, pk_public_param, pk_root};
    let p = pk_public_param(pk);
    packed_claim_cells(p, &digest_input(&[0; RANDOMIZER_LEN], p, pk_root(pk), 0, message))
}

/// leanXMSS's FRAME cells.
pub(super) fn lean_xmss_frame_cells() -> [F128; 2] {
    use lean_xmss::internals::digest_input;
    frame_cells(&digest_input(
        &[0; 18],
        &[0; 18],
        &[0; 18],
        0,
        &[0; lean_xmss::MESSAGE_LEN],
    ))
}
const _: () = {
    use lean_xmss::internals::*;
    // R, P and the root end in lane 6, FRAME fills lanes 6 to 11 and M starts at lane 12, its end and the leaf index in
    // lane 16, the padding a second block.
    assert!(RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N == 54 && FRAME.len() == 42 && lean_xmss::MESSAGE_LEN == 36);
    assert!(DIGEST_INPUT_LEN == 136 && keccak256::RATE == 136);
};

/// A leanSPHINCS claim's [`packed_claim_cells`], `P` being `PK.seed`: what the guest hints and hashes.
pub(super) fn lean_sphincs_packed_cells((pk, message): &LeanSphincsClaim) -> [F128; LX_INPUT] {
    use lean_sphincs::internals::{digest_input, pk_root, pk_seed};
    let p = pk_seed(pk);
    packed_claim_cells(p, &digest_input(&[0; 18], p, pk_root(pk), message))
}

/// A leanSPHINCS claim's cells: the hash of its [`lean_sphincs_packed_cells`].
pub(super) fn lean_sphincs_claim_cells(claim: &LeanSphincsClaim) -> [F128; 2] {
    cell_hash(lean_sphincs_packed_cells(claim))
}

/// leanSPHINCS's FRAME cells.
pub(super) fn lean_sphincs_frame_cells() -> [F128; 2] {
    use lean_sphincs::internals::digest_input;
    frame_cells(&digest_input(
        &[0; 18],
        &[0; 18],
        &[0; 18],
        &[0; lean_sphincs::MESSAGE_LEN],
    ))
}
const _: () = {
    use lean_sphincs::internals::*;
    assert!(N == 18 && FRAME.len() == 42 && lean_sphincs::MESSAGE_LEN == 36 && DIGEST_INPUT_LEN == 132);
};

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
