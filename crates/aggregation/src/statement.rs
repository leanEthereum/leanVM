//! Claim-list digests and a node's public statement.

use super::cells::{cell_bytes, count, pack_16_bytes, padded_lanes, word_bytes};
use super::deferred::DeferredBytecodeClaim;
use super::guest::fiat_shamir_iv_scalars;
use super::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim};
use fiat_shamir_prover::merkle::hash_to_scalars;
use primitives::field::F192;

/// Claims the guest hashes a loop frame: 85 cells, five whole block pairs.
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
pub(super) fn list_split(n: usize) -> Vec<F192> {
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
pub(super) fn claim_list_digest(claims: impl IntoIterator<Item = [F192; CLAIM_CELLS]>) -> [F192; 2] {
    cell_hash(claims.into_iter().flatten())
}

/// A claim's claim cells, either scheme's: `P` as `EP0 = (P[0..8], P[8..16])` and `EP1 = (P[16..18], 0)`, the lanes a
/// hash input's even layout reads it in, then six cells of the message digest's padded block, `R` zero: cell `k` lanes
/// `first[k]` and `first[k] + 1`, the second zero past lane 16. The guest hints `R` and reads the block's other lanes,
/// the same for every claim of a scheme, as constants.
fn packed_claim_cells(p: &[u8; 18], input: &[u8], first: [usize; 6]) -> [F192; CLAIM_INPUT] {
    let lanes = padded_lanes(input);
    let lane = |bytes: &[u8]| {
        let mut out = [0; 8];
        out[..bytes.len()].copy_from_slice(bytes);
        u64::from_le_bytes(out)
    };
    let cell = |a: usize| F192::new(lanes[a], lanes[a + 1], 0);
    let [d1, d2, d3, m0, m1, m2] = first.map(cell);
    [
        F192::new(lane(&p[..8]), lane(&p[8..16]), 0),
        F192::new(lane(&p[16..]), 0, 0),
        d1,
        d2,
        d3,
        m0,
        m1,
        m2,
    ]
}

/// The cells a claim of either scheme has in a list, 80 bytes: `root[12..14] | P | root[0..12]`, the message's first 32
/// bytes (leanXMSS's from byte 30, wrapped), then `M[32..36] | root[14..18]` and eight zero bytes
/// ([`lean_xmss_raw_cells`], [`lean_sphincs_raw_cells`]).
pub(super) const CLAIM_CELLS: usize = 5;
/// The claim cells a raw signature's check hints and pins ([`lean_xmss_claim_input`], [`lean_sphincs_claim_input`]).
pub(super) const CLAIM_INPUT: usize = 8;
/// The cells the guest hints for a raw signature's claim ([`lean_xmss_claim_hint`], [`lean_sphincs_claim_hint`]).
pub(super) const LX_CLAIM_HINT: usize = 21;
pub(super) const SP_CLAIM_HINT: usize = 18;

/// A 16-bit piece of a limb, as a value slot's second cell holds it.
fn piece16(limb: u64) -> F192 {
    F192::new(limb & 0xffff, 0, 0)
}

/// A 32-bit piece of a limb, as a value read's cell 4 holds it: `(0, x^32 piece)`.
fn piece32(limb: u64) -> F192 {
    F192::new(0, (limb & 0xffff_ffff) << 32, 0)
}

/// What the guest hints for a raw signature's claim, either scheme's (`canonical_claim` in the guest): the claim's
/// cells, the third plus `z`'s low 16 bits; the cells its rows read where the claim's third to sixth hold limb pairs:
/// `(0, x^32 c3's top 32 bits)`, `(c3 high, c4 low)`, `(c4 high, c5 low)`, `(c5 high, 0)`; `z`'s next 32 bits as
/// [`piece32`], `b4`, zero, `z`'s low 16 bits; then `rest`. `z` is the root's last 6 bytes, `c4`'s low 48 bits.
fn claim_hint(input: [F192; CLAIM_INPUT], b4: F192, rest: &[F192]) -> Vec<F192> {
    let [c0, c1, c2, c3, c4, c5, c6, c7] = input;
    let z = c4.c0;
    let mut hint = vec![c0, c1, c2 + piece16(z), c3, c4, c5, c6, c7];
    hint.extend([
        F192::new(0, c3.c0 >> 32 << 32, 0),
        F192::new(c3.c1, c4.c0, 0),
        F192::new(c4.c1, c5.c0, 0),
        F192::new(c5.c1, 0, 0),
    ]);
    hint.extend([piece32(z >> 16), b4, F192::ZERO, piece16(z)]);
    hint.extend(rest);
    hint
}

/// What the guest hints for a raw leanXMSS signature's claim ([`claim_hint`]): `M0`'s message bytes, `M[0..6]` as a
/// 16-bit piece and a [`piece32`], the latter `b4`; `M2`'s low 48 bits, `M[30..36]`, as three 16-bit pieces; then
/// `M0`'s high limb.
pub(super) fn lean_xmss_claim_hint(claim: &LeanXmssClaim) -> Vec<F192> {
    lean_xmss_cells_hint(lean_xmss_claim_input(claim))
}

/// [`lean_xmss_claim_hint`] of claim cells `input`, a claim's or not.
pub(super) fn lean_xmss_cells_hint(input: [F192; CLAIM_INPUT]) -> Vec<F192> {
    let (m0, m2) = (input[5].c0 >> 16, input[7].c0);
    let rest = [
        piece16(m0),
        piece16(m2),
        piece16(m2 >> 16),
        piece16(m2 >> 32),
        F192::new(input[5].c1, 0, 0),
    ];
    let hint = claim_hint(input, piece32(m0 >> 16), &rest);
    debug_assert_eq!(hint.len(), LX_CLAIM_HINT);
    hint
}

/// What the guest hints for a raw leanSPHINCS signature's claim ([`claim_hint`]): `M2`'s message bytes, `M[32..36]`,
/// as two 16-bit pieces.
pub(super) fn lean_sphincs_claim_hint(claim: &LeanSphincsClaim) -> Vec<F192> {
    lean_sphincs_cells_hint(lean_sphincs_claim_input(claim))
}

/// [`lean_sphincs_claim_hint`] of claim cells `input`, a claim's or not.
pub(super) fn lean_sphincs_cells_hint(input: [F192; CLAIM_INPUT]) -> Vec<F192> {
    let m2 = input[7].c0;
    let hint = claim_hint(input, F192::ZERO, &[piece16(m2), piece16(m2 >> 16)]);
    debug_assert_eq!(hint.len(), SP_CLAIM_HINT);
    hint
}

/// A leanXMSS claim's cells at a zero key and message: the constant bytes alone, FRAME's and the padding's.
pub(super) fn lean_xmss_claim_constants() -> [F192; CLAIM_INPUT] {
    use lean_xmss::internals::{N, PUBLIC_PARAM_LEN, RANDOMIZER_LEN, digest_input};
    let input = digest_input(
        &[0; RANDOMIZER_LEN],
        &[0; PUBLIC_PARAM_LEN],
        &[0; N],
        0,
        &[0; lean_xmss::MESSAGE_LEN],
    );
    packed_claim_cells(&[0; PUBLIC_PARAM_LEN], &input, LX_CLAIM_LANES)
}

/// A leanSPHINCS claim's cells at a zero key and message: the constant bytes alone, FRAME's and the padding's.
pub(super) fn lean_sphincs_claim_constants() -> [F192; CLAIM_INPUT] {
    use lean_sphincs::internals::{N, digest_input};
    let input = digest_input(&[0; N], &[0; N], &[0; N], &[0; lean_sphincs::MESSAGE_LEN]);
    packed_claim_cells(&[0; N], &input, SP_CLAIM_LANES)
}

/// leanSPHINCS's FRAME as the message digest's block holds it after `R | P | root`, its lanes 8 to 11: two cells, the
/// same for every claim.
pub(super) fn frame_cells(frame: &[u8; 42]) -> [F192; 2] {
    [pack_16_bytes(&frame[10..]), pack_16_bytes(&frame[26..])]
}

/// leanXMSS's FRAME as the message digest's block holds it after `R | P | root`, its lanes 8 and 9: one cell, the same
/// for every claim.
pub(super) fn lean_xmss_frame_cell() -> F192 {
    pack_16_bytes(&lean_xmss::internals::FRAME[10..])
}

/// A leanXMSS claim's cells in a list, laid out as [`lean_xmss_raw_cells`] writes them ([`CLAIM_CELLS`]).
pub(super) fn lean_xmss_claim_cells(claim: &LeanXmssClaim) -> [F192; CLAIM_CELLS] {
    lean_xmss_raw_cells(lean_xmss_claim_input(claim))
}

const LOW16: u64 = 0xffff;
const LOW32: u64 = 0xffff_ffff;

/// A claim's last cell from claim cells `c`: `M[32..36]` from `M2`, bytes 2 to 6 of its low limb for leanXMSS and 0 to
/// 4 for leanSPHINCS, then `root[14..18]` from `D3`, its high limb zero. A child's claims are checked for that zero
/// limb alone, so every claim cell sequence the guest hashes is a claim's.
fn last_cell(c: [F192; CLAIM_INPUT], m_at: u32) -> F192 {
    F192::new(((c[7].c0 >> m_at) & LOW32) | (((c[4].c0 >> 16) & LOW32) << 32), 0, 0)
}

/// The list cells of leanXMSS claim cells `c`, as the guest writes them from the pinned cells: `D1` with `root[12..14]`
/// for `R`'s bytes, then `P[0..14]`; `D2`, `P[14..18] | root[0..12]`; `M0` with `M[30..32]` for FRAME's bytes, then
/// `M[0..14]`; `M1`, `M[14..30]`; then `M[32..36] | root[14..18]`, its high limb zero ([`last_cell`]).
pub(super) fn lean_xmss_raw_cells(c: [F192; CLAIM_INPUT]) -> [F192; CLAIM_CELLS] {
    [
        c[2] + piece16(c[4].c0),
        c[3],
        F192::new((c[5].c0 & !LOW16) | (c[7].c0 & LOW16), c[5].c1, 0),
        c[6],
        last_cell(c, 16),
    ]
}

/// The list cells of leanSPHINCS claim cells `c`, as [`lean_xmss_raw_cells`]: `root[12..14] | P[0..14]`,
/// `P[14..18] | root[0..12]`, `M0 = M[0..16]`, `M1 = M[16..32]`, then `M[32..36] | root[14..18]`.
pub(super) fn lean_sphincs_raw_cells(c: [F192; CLAIM_INPUT]) -> [F192; CLAIM_CELLS] {
    [c[2] + piece16(c[4].c0), c[3], c[5], c[6], last_cell(c, 0)]
}

/// A leanXMSS claim's claim cells ([`packed_claim_cells`]), what the guest hints and pins: lanes 2 to 7
/// and 10 to 15 of the message digest's block, the leaf index zero, as a claim holds none. The guest reads lanes 8 and
/// 9 ([`lean_xmss_frame_cell`]) and 16, the padding's last byte, as constants and adds the leaf index to the last cell.
pub(super) fn lean_xmss_claim_input((pk, message): &LeanXmssClaim) -> [F192; CLAIM_INPUT] {
    use lean_xmss::internals::{RANDOMIZER_LEN, digest_input, pk_public_param, pk_root};
    let p = pk_public_param(pk);
    let input = digest_input(&[0; RANDOMIZER_LEN], p, pk_root(pk), 0, message);
    packed_claim_cells(p, &input, LX_CLAIM_LANES)
}
const LX_CLAIM_LANES: [usize; 6] = [2, 4, 6, 10, 12, 14];
const _: () = {
    use lean_xmss::internals::*;
    // R, P and the root end in lane 6, FRAME fills lanes 6 to 10 and M lanes 10 to 14, the leaf index bytes 118 to 121,
    // in lanes 14 and 15, and the padding's first byte lane 15.
    assert!(RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N == 54 && FRAME.len() == 28 && lean_xmss::MESSAGE_LEN == 36);
    assert!(DIGEST_INPUT_LEN == 122 && keccak256::RATE == 136);
};

/// A leanSPHINCS claim's cells in a list, laid out as [`lean_sphincs_raw_cells`] writes them ([`CLAIM_CELLS`]).
pub(super) fn lean_sphincs_claim_cells(claim: &LeanSphincsClaim) -> [F192; CLAIM_CELLS] {
    lean_sphincs_raw_cells(lean_sphincs_claim_input(claim))
}

/// A leanSPHINCS claim's claim cells ([`packed_claim_cells`]), `P` being `PK.seed`, what the guest hints and pins:
/// lanes 2 to 7 and 12 to 16 of the message digest's block, FRAME's lanes 8 to 11 the guest's constants
/// ([`frame_cells`]).
pub(super) fn lean_sphincs_claim_input((pk, message): &LeanSphincsClaim) -> [F192; CLAIM_INPUT] {
    use lean_sphincs::internals::{N, digest_input, pk_root, pk_seed};
    let p = pk_seed(pk);
    let input = digest_input(&[0; N], p, pk_root(pk), message);
    packed_claim_cells(p, &input, SP_CLAIM_LANES)
}
const SP_CLAIM_LANES: [usize; 6] = [2, 4, 6, 12, 14, 16];
const _: () = {
    use lean_sphincs::internals::*;
    // R, P and the root end in lane 6, FRAME fills lanes 6 to 11 and M lanes 12 to 16, the padding from its byte 4.
    assert!(3 * N == 54 && FRAME.len() == 42 && lean_sphincs::MESSAGE_LEN == 36 && DIGEST_INPUT_LEN == 132);
};

/// The statement's fixed header, ahead of the deferred cells: the IV, the two
/// claim-list digests (leanXMSS then leanSPHINCS), and the DA digest ([`verifier::da::digest`]).
/// Fed to the guest as `STMT_HEADER`, which pins where its deferred cells start;
/// the header cells themselves are written out again there, and only the
/// end-to-end statement check holds the two spellings together.
pub(super) const STATEMENT_HEADER: usize = 8;

/// A plain hash over cells: what the guest gets from `keccak_cells` over the same cells.
fn cell_hash(cells: impl IntoIterator<Item = F192>) -> [F192; 2] {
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
/// preimage from every other use of the hash here. The header cells, each a digest half
/// hashed as its two lanes, then the deferred words, 24 bytes each ([`word_bytes`]).
/// Each claim list's digest binds its own length through the hash's padding, so the pair
/// binds both lists whole.
pub(super) fn statement_digest(claims: &AggregateClaims, defer: &DeferredBytecodeClaim) -> [F192; 2] {
    let header: [[F192; 2]; STATEMENT_HEADER / 2] = [
        fiat_shamir_iv_scalars(),
        claim_list_digest(claims.lean_xmss.iter().map(lean_xmss_claim_cells)),
        claim_list_digest(claims.lean_sphincs.iter().map(lean_sphincs_claim_cells)),
        hash_to_scalars(&verifier::da::digest(claims.da_commitment)),
    ];
    let mut preimage = cell_bytes(header.into_iter().flatten());
    preimage.extend(word_bytes(defer.to_words()));
    hash_to_scalars(&keccak256::hash(&preimage))
}
