//! Hint streams and the raw signatures' witnesses.

use super::cells::{count, pack_16_bytes, padded_lanes};
use super::error::AggregateError;
use super::statement::{lean_sphincs_claim_input, lean_xmss_claim_input};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::to_scalar;
use lean_xmss::internals::{self as lx, PREFIX_LEN};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F128;

// leanXMSS's digits are dispatched DIGIT_GROUP at a time, a byte of the digest.
pub(super) const DIGIT_GROUP: usize = 4;
/// The guest's `LX_WINDOW`: index bits a path dispatch covers.
pub(super) const LX_WINDOW: usize = 8;
const _: () = assert!(lx::W * DIGIT_GROUP == 8 && lx::V.is_multiple_of(DIGIT_GROUP));
// The guest dispatches on a leaf index a window at a time, and its digest reads the index's bytes off the windows.
const _: () = assert!(lean_xmss::LOG_LIFETIME == 32 && LX_WINDOW == 8);
// The guest reads the leanSPHINCS digest as this shape lays it out: each FORS leaf index two halves of 5 bits, the 160
// bits filling the digest's first 20 bytes; then the bottom layer's tree, 23 bits of bytes 20 to 22, whose low 5 bits
// are the middle layer's leaf and the rest the top layer's; then the bottom leaf, the low 5 bits of byte 23. A path
// window is 8 levels or fewer. A codeword's digits are 4 bits, two a byte. An encoding's input is one block, the FORS
// key's three, the one-time key's six.
const _: () = {
    use lean_sphincs::internals::*;
    assert!(LAYERS == 3 && LAYER_HEIGHTS[0] == 5 && LAYER_HEIGHTS[1] == 5 && LAYER_HEIGHTS[2] == 18);
    assert!(FORS_HEIGHT == 10 && FORS_TREES == 16 && MD_BYTES == 20);
    assert!(W == 4 && V == 36 && CHAIN_LEN == 16 && N == 18);
    assert!(ENCODING_INPUT_LEN == 62 && COUNTER_LEN == 4 && PREFIX_LEN == 40);
    assert!(keccak256::permutations(PREFIX_LEN + FORS_TREES * N) == 3 && SP_WOTS_BLOCKS == 6);
};

/// Named hint entries for a single sub-proof, ordered within each stream.
pub(super) type SubHints = Vec<(&'static str, Vec<F128>)>;

/// An edit to a node's hints: how a test hands the guest a witness the honest host
/// would not.
#[cfg(test)]
pub(super) type Forgery = Box<dyn FnOnce(&mut Hints)>;

#[cfg(test)]
thread_local! {
    /// The forgery the next node this thread aggregates gets.
    pub(super) static FORGE: std::cell::RefCell<Option<Forgery>> = const { std::cell::RefCell::new(None) };
    /// Why the prover refused the last node this thread aggregated.
    pub(super) static REFUSAL: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// The `hint_witness` streams of a run: each a name and its entries, in the order the guest pops them.
#[derive(Default)]
pub(super) struct Hints(pub(super) Vec<(String, Vec<Vec<F128>>)>);

impl Hints {
    pub(super) fn push(&mut self, name: &str, entry: Vec<F128>) {
        match self.0.iter_mut().find(|(n, _)| n == name) {
            Some((_, entries)) => entries.push(entry),
            None => self.0.push((name.to_string(), vec![entry])),
        }
    }

    pub(super) fn extend(&mut self, entries: SubHints) {
        for (name, entry) in entries {
            self.push(name, entry);
        }
    }

    /// Stream `name`'s entries, for a test to forge.
    #[cfg(test)]
    pub(super) fn stream_mut(&mut self, name: &str) -> &mut Vec<Vec<F128>> {
        let (_, entries) = self.0.iter_mut().find(|(n, _)| n == name).expect("a hinted stream");
        entries
    }

    /// Entry `i` of stream `name`, for a test to forge.
    #[cfg(test)]
    pub(super) fn entry_mut(&mut self, name: &str, i: usize) -> &mut Vec<F128> {
        &mut self.stream_mut(name)[i]
    }

    /// The streams as [`isa::Prover::prove`] takes them.
    pub(super) fn witness(self) -> Vec<(String, Vec<Vec<verifier::E>>)> {
        let scalars = |entry: Vec<F128>| entry.iter().map(to_scalar).collect();
        let streams = self.0.into_iter();
        streams
            .map(|(name, entries)| (name, entries.into_iter().map(scalars).collect()))
            .collect()
    }
}

/// The digits of a WOTS+C codeword as the guest dispatches on them, `group` at a time, each group's index in base
/// `base`, most significant first, in the exponent.
pub(super) fn digit_hints(codeword: &[u8], group: usize, base: usize) -> Vec<F128> {
    let index = |digits: &[u8]| digits.iter().fold(0, |index, &d| index * base + usize::from(d));
    codeword.chunks(group).map(|digits| count(index(digits))).collect()
}

/// An 18-byte value as a run of two cells: its first 16 bytes, then its last two and zeros.
pub(super) fn value_cells(value: &[u8; lx::N]) -> Vec<F128> {
    let mut tail = [0; 16];
    tail[..2].copy_from_slice(&value[16..]);
    vec![pack_16_bytes(value), pack_16_bytes(&tail)]
}
const _: () = assert!(lx::N == 18);

/// A randomizer as the guest hints it: its first 16 bytes, then its last two in the exponent.
pub(super) fn randomizer_hint(r: &[u8; lx::N]) -> Vec<F128> {
    vec![pack_16_bytes(r), count(r[16].into()), count(r[17].into())]
}

/// The starts of the chains a verifier walks, those below digit `top`, in order.
pub(super) fn chain_starts(x: &[u8], values: &[[u8; lx::N]], top: u8) -> impl Iterator<Item = Vec<F128>> {
    x.iter()
        .zip(values)
        .filter(move |&(&d, _)| d < top)
        .map(|(_, value)| value_cells(value))
}

/// A path's siblings from the leaf's level up, [`value_cells`] each.
pub(super) fn sibling_cells(path: &[[u8; lx::N]]) -> Vec<F128> {
    path.iter().flat_map(value_cells).collect()
}

/// `BE32(v)` at lane bit 32, where an address's `w3` sits in its lane 4: the part of a node's address word that `v`'s
/// bits of its index give.
pub(super) fn index_word(v: u64) -> F128 {
    F128::new(u64::from((v as u32).swap_bytes()) << 32, 0)
}

/// `BE24(v)` in the low lane, where lane 3 holds a tree number.
pub(super) fn tree_word(v: u64) -> F128 {
    F128::new((v & 255) << 16 | (v >> 8 & 255) << 8 | (v >> 16 & 255), 0)
}

const _: () = assert!(PREFIX_LEN == lean_sphincs::internals::PREFIX_LEN && PREFIX_LEN == 2 * 16 + 8);

/// The grid cells of a key's input `P | ADRSc | values` that hold `values` bytes of values: grid cell `k` is the padded
/// input's cell `k + 2`, so a value's byte `b` is grid byte `8 + b`, and grid cell 0's low limb holds `ADRSc`'s last 8
/// bytes.
pub(super) const fn grid_cells(values: usize) -> usize {
    (8 + values).div_ceil(16)
}

/// A key's grid as the guest hints it: the grid cells from 1 on that hold only values, then the edges, a lane each:
/// grid cell 0's high limb and, where the values end halfway through a cell, that cell's low limb.
pub(super) fn key_grid(values: &[u8]) -> (Vec<F128>, Vec<F128>) {
    debug_assert!(values.len().is_multiple_of(8));
    let lanes = padded_lanes(&[&[0; PREFIX_LEN][..], values].concat());
    let cell = |k: usize| F128::new(lanes[2 * k + 4], lanes[2 * k + 5]);
    let end = 8 + values.len();
    let mut edges = vec![F128::new(cell(0).c1, 0)];
    if end % 16 == 8 {
        edges.push(F128::new(cell(end / 16).c0, 0));
    }
    ((1..end / 16).map(cell).collect(), edges)
}

/// Blocks of leanXMSS's one-time public key's input `P | ADRSc | ends`, and its grid cells, through the input's last.
pub(super) const WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + LX_ENDS);
pub(super) const WOTS_STREAM: usize = grid_cells(LX_ENDS) + 1;
const LX_ENDS: usize = lx::V * lx::N;
// The ends stop halfway through grid cell 81, whose high limb's first byte is the padding's; grid cell 82 is the
// input's last cell.
const _: () = assert!((8 + LX_ENDS) % 16 == 8 && WOTS_STREAM + 2 == WOTS_BLOCKS * keccak256::RATE / 16);
const _: () = assert!(WOTS_STREAM == 83 && WOTS_BLOCKS == 10);

/// Blocks of leanSPHINCS's one-time public key's input, and the grid cells that hold its ends, which end at a cell's
/// end.
pub(super) const SP_WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + SP_ENDS);
pub(super) const SP_WOTS_STREAM: usize = grid_cells(SP_ENDS);
const SP_ENDS: usize = lean_sphincs::internals::V * lean_sphincs::internals::N;
const _: () = assert!((8 + SP_ENDS).is_multiple_of(16) && SP_WOTS_BLOCKS == 6 && SP_WOTS_STREAM == 41);

/// The grid cells of the FORS key's input that hold the roots, which end halfway through the last.
pub(super) const SP_ROOTS: usize = grid_cells(SP_FORS_ROOTS);
const SP_FORS_ROOTS: usize = lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::N;
const _: () = assert!((8 + SP_FORS_ROOTS) % 16 == 8 && SP_ROOTS == 19);
const _: () = assert!(keccak256::permutations(PREFIX_LEN + SP_FORS_ROOTS) == 3);

/// Each leanXMSS path window `m` above the first's part of the address word of node `s` of the first window, `s` from
/// 1 to `LX_WINDOW`: window `w`'s node `s` gets `x^(LX_WINDOW w)` times it from each window above `w`.
pub(super) fn lean_xmss_q(index: u64) -> Vec<F128> {
    let windows = 1..lean_xmss::LOG_LIFETIME / LX_WINDOW;
    let bits = windows.map(|m| index & (255 << (LX_WINDOW * m)));
    bits.flat_map(|bits| (1..=LX_WINDOW).map(move |s| index_word(bits >> s)))
        .collect()
}

/// One leanXMSS signature's witness: the cells its claim is the hash of, the leaf index shifted by each multiple of
/// `LX_WINDOW` and those windows in the exponent, each window above the first's part of the address words of a
/// window's nodes, the one-time public key's grid ([`key_grid`]), the digest's bytes in the exponent, the randomizer,
/// each walked chain's start and the path's siblings.
pub(super) fn lean_xmss_hints(
    pk: &LeanXmssPublicKey,
    sig: &LeanXmssSignature,
    message: &lean_xmss::Message,
) -> Result<SubHints, AggregateError> {
    use lx::*;
    let (pp, e) = (pk_public_param(pk), sig.leaf_index());
    let index = u64::from(e);
    let windows = (0..lean_xmss::LOG_LIFETIME).step_by(LX_WINDOW).map(|s| index >> s);
    let digest = message_digest(sig_randomizer(sig), pp, pk_root(pk), e, message);
    let x = codeword(&digest).ok_or(AggregateError::InvalidSignature)?;
    let values = sig_chain_values(sig);
    let (grid, edges) = key_grid(chain_ends(pp, e, &x, values).as_flattened());
    let mut hints: SubHints = vec![
        ("lx_claim", lean_xmss_claim_input(&(*pk, *message)).to_vec()),
        ("lx_index", windows.clone().map(|x| F128::new(x, 0)).collect()),
        (
            "lx_windows",
            windows.map(|x| count((x % (1 << LX_WINDOW)) as usize)).collect(),
        ),
        ("lx_q", lean_xmss_q(index)),
        ("lx_stream", grid),
        ("lx_stream_edges", edges),
        ("lx_sibs", sibling_cells(sig_path(sig))),
        ("lx_rand", randomizer_hint(sig_randomizer(sig))),
        ("lx_digits", digit_hints(&x, DIGIT_GROUP, lx::CHAIN_LEN)),
    ];
    let top = (lx::CHAIN_LEN - 1) as u8;
    hints.extend(chain_starts(&x, values, top).map(|start| ("wots_chain", start)));
    Ok(hints)
}

/// The top layer's leaf windows, bits 0 to 2, 3 to 10 and 11 to 17.
pub(super) const SP_TOP_WINDOWS: [u64; 3] = [7, 255 << 3, 127 << 11];
const _: () = assert!(lean_sphincs::internals::LAYER_HEIGHTS[2] == 18);

/// One leanSPHINCS signature's witness: its claim's packed cells, the index's pieces and the windows that spell it in
/// the exponent; `R`; each FORS leaf index's halves in the exponent; `H_msg`'s unused lane; the top leaf's windows as
/// lane 3's tree number and as their parts of the address words of the nodes below them; each FORS tree's secret,
/// siblings and its high half's part of the address words of the nodes below it; the FORS key's grid; then per layer,
/// bottom first, the counter's bytes in the exponent, the key's grid, its codeword's digits in the exponent, each walked
/// chain's start and the path's siblings.
pub(super) fn lean_sphincs_hints(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
) -> Result<SubHints, AggregateError> {
    let (hints, valid) = lean_sphincs_hints_at(pk, sig, message, None);
    valid.then_some(hints).ok_or(AggregateError::InvalidSignature)
}

/// [`lean_sphincs_hints`] at the index and FORS leaves `at`, the digest's if `None`: the witness a prover holding `sig`
/// hints to have the guest dispatch on them. Also whether the signature verifies there: every layer's encoding a
/// codeword, and the top layer reaching `PK.root`.
pub(super) fn lean_sphincs_hints_at(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
    at: Option<(u64, [usize; lean_sphincs::internals::FORS_TREES])>,
) -> (SubHints, bool) {
    use lean_sphincs::internals::*;
    let (seed, r) = (pk_seed(pk), sig_randomizer(sig));
    let digest = message_digest(r, seed, pk_root(pk), message);
    let (idx, leaves) = at.unwrap_or_else(|| digest_fields(&digest));
    // The leaves of the three layers, the top one above its first window and above its second; the windows: digest
    // byte 23 (the bottom leaf, then unused bits), the middle leaf, then the top leaf's bits 0 to 2, 3 to 10, and 11 to
    // 17 below digest byte 20's unused bit. The unused bits are the digest's.
    let (l0, l1, l2) = (idx % 32, (idx >> 5) % 32, idx >> 10);
    let pieces = [l0, l1, l2, l2 >> 3, l2 >> 11];
    let windows = [
        u64::from(digest[MD_BYTES + 3] & !31) | l0,
        l1,
        l2 % 8,
        (l2 >> 3) % 256,
        u64::from(digest[MD_BYTES] & 0x80) | l2 >> 11,
    ];
    let half = 1 << (FORS_HEIGHT / 2);
    let [_, mid, high] = SP_TOP_WINDOWS;
    // Each window's part of the address words of the nodes below it.
    let top_q = (1..=mid.trailing_zeros()).map(|z| index_word((l2 & mid) >> z));
    let top_q = top_q.chain((1..=high.trailing_zeros()).map(|z| index_word((l2 & high) >> z)));
    let mut hints: SubHints = vec![
        ("sp_claim", lean_sphincs_claim_input(&(*pk, *message)).to_vec()),
        ("sp_index", pieces.map(|v| F128::new(v, 0)).to_vec()),
        ("sp_index_windows", windows.map(|w| count(w as usize)).to_vec()),
        ("sp_rand", randomizer_hint(r)),
        (
            "sp_fors_windows",
            leaves
                .iter()
                .flat_map(|&s| [count(s % half), count(s / half)])
                .collect(),
        ),
        (
            "sp_junk",
            vec![F128::new(u64::from_le_bytes(digest[24..].try_into().unwrap()), 0)],
        ),
        ("sp_g", SP_TOP_WINDOWS.map(|m| tree_word(l2 & m)).to_vec()),
        ("sp_top_q", top_q.collect()),
    ];
    for (&s, tree) in leaves.iter().zip(sig_fors(sig)) {
        let high = (s / half * half) as u64;
        hints.push(("sp_fors", value_cells(tree.secret())));
        hints.push(("sp_fors_sibs", sibling_cells(tree.path())));
        hints.push((
            "sp_fors_q",
            (0..=FORS_HEIGHT / 2).map(|z| index_word(high >> z)).collect(),
        ));
    }
    let key = OtsKey::of_index(0, idx);
    let roots = fors_roots(seed, &key, &leaves, sig_fors(sig));
    let (grid, edges) = key_grid(roots.as_flattened());
    hints.push(("sp_roots", grid));
    hints.push(("sp_roots_edges", edges));
    let (mut signed, mut valid) = (fors_pk(seed, &key, &roots), true);
    for (layer, layer_sig) in sig_layers(sig).iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let enc = encoding(seed, &key, &signed, layer_sig.counter());
        valid &= codeword(&enc).is_some();
        let x = digits(&enc);
        let counter = layer_sig.counter().to_be_bytes().map(|b| count(b.into()));
        hints.push(("sp_ctr", counter.to_vec()));
        let values = layer_sig.wots();
        let ends = chain_ends(seed, &key, &x, values);
        let (grid, edges) = key_grid(ends.as_flattened());
        hints.push(("sp_stream", grid));
        hints.push(("sp_stream_lane", edges));
        hints.push(("sp_digits", digit_hints(&x, 1, CHAIN_LEN)));
        hints.extend(chain_starts(&x, values, (CHAIN_LEN - 1) as u8).map(|start| ("wots_chain", start)));
        let path = sig_path(sig, layer);
        hints.push(("sp_sibs", sibling_cells(path)));
        signed = tree_fold(seed, &key, wots_pk(seed, &key, &ends), path);
    }
    (hints, valid && signed == *pk_root(pk))
}
