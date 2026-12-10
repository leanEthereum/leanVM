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

/// The runs a Merkle path's nodes read, from the leaf's parent up, each three cells: its two children, then zeros.
/// `node(z, i, children)` is node `i` at height `z`.
pub(super) fn path_runs(
    leaf: [u8; lx::N],
    e: usize,
    path: &[[u8; lx::N]],
    node: impl Fn(usize, usize, &[[u8; lx::N]; 2]) -> [u8; lx::N],
) -> Vec<F128> {
    let mut runs = Vec::with_capacity(3 * path.len());
    let mut current = leaf;
    for (z, sibling) in path.iter().enumerate() {
        let children = if (e >> z) & 1 == 0 {
            [current, *sibling]
        } else {
            [*sibling, current]
        };
        let mut bytes = [0; 48];
        bytes[..2 * lx::N].copy_from_slice(children.as_flattened());
        runs.extend(bytes.chunks(16).map(pack_16_bytes));
        current = node(z + 1, (e >> z) >> 1, &children);
    }
    runs
}

/// A leanXMSS path's runs ([`path_runs`]) from the one-time key of `ends` at leaf index `e`.
pub(super) fn lean_xmss_runs(
    pp: &lx::PublicParam,
    e: u32,
    ends: &[[u8; lx::N]; lx::V],
    path: &[[u8; lx::N]],
) -> Vec<F128> {
    path_runs(lx::wots_pk(pp, e, ends), e as usize, path, |z, j, pair| {
        lx::node(pp, z, j as u32, pair)
    })
}

/// The starts of the chains a verifier walks, those below digit `top`, in order.
pub(super) fn chain_starts(x: &[u8], values: &[[u8; lx::N]], top: u8) -> impl Iterator<Item = Vec<F128>> {
    x.iter()
        .zip(values)
        .filter(move |&(&d, _)| d < top)
        .map(|(_, value)| value_cells(value))
}

/// One leanXMSS signature's witness: the cells its claim is the hash of, the leaf index shifted by each multiple of
/// `LX_WINDOW` and those windows in the exponent, the one-time public key's input ([`wots_stream`]), the digest's
/// bytes in the exponent, the randomizer, each walked chain's start and the path's runs from the leaf up.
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
    let ends = chain_ends(pp, e, &x, values);
    let mut hints: SubHints = vec![
        ("lx_claim", lean_xmss_claim_input(&(*pk, *message)).to_vec()),
        ("lx_index", windows.clone().map(|x| F128::new(x, 0)).collect()),
        (
            "lx_windows",
            windows.map(|x| count((x % (1 << LX_WINDOW)) as usize)).collect(),
        ),
        ("lx_stream", wots_stream(&ends)),
        ("lx_runs", lean_xmss_runs(pp, e, &ends, sig_path(sig))),
        ("lx_rand", randomizer_hint(sig_randomizer(sig))),
        ("lx_digits", digit_hints(&x, DIGIT_GROUP, lx::CHAIN_LEN)),
    ];
    let top = (lx::CHAIN_LEN - 1) as u8;
    hints.extend(chain_starts(&x, values, top).map(|start| ("wots_chain", start)));
    Ok(hints)
}

const _: () = assert!(PREFIX_LEN == lean_sphincs::internals::PREFIX_LEN);

/// The guest's grid cells, from cell 3 on, of a hash input `P | ADRSc | values` holding `values` bytes: cell `m` its
/// lanes `2m - 1` and `2m`, through the cell whose lane `2m - 1` ends the block where the values end.
const fn stream_cells(values: usize) -> usize {
    (PREFIX_LEN + values).div_ceil(keccak256::RATE) * keccak256::RATE / 16 - 2
}

/// Blocks of leanXMSS's one-time public key's input `P | ADRSc | ends`, and its grid cells.
pub(super) const WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + lx::V * lx::N);
pub(super) const WOTS_STREAM: usize = stream_cells(lx::V * lx::N);

/// Blocks of leanSPHINCS's one-time public key's input, and the grid cells that hold its ends, the last one's high limb
/// the padding's first byte.
pub(super) const SP_WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + SP_ENDS);
pub(super) const SP_WOTS_STREAM: usize = (PREFIX_LEN + SP_ENDS + 8) / 16 - 2;
const SP_ENDS: usize = lean_sphincs::internals::V * lean_sphincs::internals::N;
const _: () = assert!((PREFIX_LEN + SP_ENDS).is_multiple_of(16));
/// The grid cells of the FORS key's input that hold the roots, which end at a cell's end.
pub(super) const SP_ROOTS: usize = (PREFIX_LEN + SP_FORS_ROOTS) / 16 - 2;
const SP_FORS_ROOTS: usize = lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::N;
const _: () = assert!((PREFIX_LEN + SP_FORS_ROOTS) % 16 == 8);
// The guest's key hashes assume their shapes: `verify_lean_xmss` hashes a one-time key of two blocks at least;
// `sp_layer`'s last block is odd, read in the even layout from the stream's last cell, then padding;
// `verify_lean_sphincs` hashes the FORS key as three blocks over 18 root cells.
const _: () = assert!(WOTS_BLOCKS >= 2);
const _: () =
    assert!(SP_WOTS_BLOCKS.is_multiple_of(2) && (17 * (SP_WOTS_BLOCKS - 1)).div_ceil(2) - 3 == SP_WOTS_STREAM - 1);
const _: () = assert!(keccak256::permutations(PREFIX_LEN + SP_FORS_ROOTS) == 3 && SP_ROOTS == 18);

/// The grid cells of a hash input `P | ADRSc | values`, padded ([`stream_cells`]). The prefix is in none of them.
pub(super) fn packed_stream(values: &[u8]) -> Vec<F128> {
    let lanes = padded_lanes(&[&[0; PREFIX_LEN][..], values].concat());
    (3..3 + stream_cells(values.len()))
        .map(|m| F128::new(lanes[2 * m - 1], lanes[2 * m]))
        .collect()
}

/// A one-time public key's input `P | ADRSc | ends`, either scheme's, as its grid cells.
pub(super) fn wots_stream(ends: &[[u8; lx::N]]) -> Vec<F128> {
    packed_stream(ends.as_flattened())
}

/// One leanSPHINCS signature's witness: its claim's packed cells, the index's pieces and the windows that spell it in
/// the exponent; `R`; each FORS leaf index's halves in the exponent and its high half; the FORS key's stream of the
/// roots; `H_msg`'s unused lane; each FORS tree's secret and its path's runs; then per layer, bottom first, the
/// counter's bytes in the exponent, the key's stream, its last cell's low limb, its codeword's bytes in the exponent,
/// each walked chain's start and the path's runs.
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
            "sp_fors_index",
            leaves.iter().map(|&s| F128::new((s / half) as u64, 0)).collect(),
        ),
        (
            "sp_junk",
            vec![F128::new(u64::from_le_bytes(digest[24..].try_into().unwrap()), 0)],
        ),
    ];
    let key = OtsKey::of_index(0, idx);
    for (c, tree) in sig_fors(sig).iter().enumerate() {
        let s = leaves[c];
        hints.push(("sp_fors", value_cells(tree.secret())));
        let leaf = fors_leaf(seed, &key, c, s as u32, tree.secret());
        let runs = path_runs(leaf, s, tree.path(), |z, i, pair| {
            fors_node(seed, &key, c, z, i as u32, pair)
        });
        hints.push(("sp_fors_runs", runs));
    }
    let roots = fors_roots(seed, &key, &leaves, sig_fors(sig));
    hints.push(("sp_roots", packed_stream(roots.as_flattened())[..SP_ROOTS].to_vec()));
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
        let stream = wots_stream(&ends);
        hints.push(("sp_stream", stream[..SP_WOTS_STREAM - 1].to_vec()));
        hints.push(("sp_stream_lane", vec![F128::new(stream[SP_WOTS_STREAM - 1].c0, 0)]));
        hints.push(("sp_digits", digit_hints(&x, 2, CHAIN_LEN)));
        hints.extend(chain_starts(&x, values, (CHAIN_LEN - 1) as u8).map(|start| ("wots_chain", start)));
        let (path, leaf) = (sig_path(sig, layer), wots_pk(seed, &key, &ends));
        let runs = path_runs(leaf, key.leaf as usize, path, |z, i, pair| {
            tree_node(seed, &key, z, i as u32, pair)
        });
        hints.push(("sp_runs", runs));
        signed = tree_fold(seed, &key, leaf, path);
    }
    (hints, valid && signed == *pk_root(pk))
}
