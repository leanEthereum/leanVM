//! Hint streams and the raw signatures' witnesses.

use super::cells::{count, pack_16_bytes};
use super::error::AggregateError;
use super::statement::{lean_sphincs_claim_input, lean_xmss_claim_input};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::to_scalar;
use lean_xmss::internals::{self as lx, PREFIX_LEN};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F128;

// Both schemes' one-time keys go through the guest's one WOTS+C chain walk: the same chain length and digits
// dispatched DIGIT_GROUP at a time, a byte of the digest.
pub(super) const DIGIT_GROUP: usize = 4;
/// The guest's `LX_WINDOW`: index bits a path dispatch covers.
pub(super) const LX_WINDOW: usize = 8;
const _: () = {
    use lean_sphincs::internals as sp;
    assert!(sp::W * DIGIT_GROUP == 8 && lx::W == sp::W && sp::V == lx::V && sp::V.is_multiple_of(DIGIT_GROUP));
};
// The guest dispatches on a leaf index a window at a time, and its digest reads the index's bytes off the windows.
const _: () = assert!(lean_xmss::LOG_LIFETIME == 32 && LX_WINDOW == 8);
// The guest reads the leanSPHINCS digest as this shape lays it out: each FORS leaf index two halves of 5 bits, the
// 280 bits filling the first call's 32 bytes and the second call's first three, then the tree index's three bytes, the
// first holding the top leaf's two high bits, then the bottom leaf: a byte of index per layer below the top one, whose
// tree has 10 levels. An encoding's input is one block, and the FORS key's fills four, its padding a fifth.
const _: () = {
    use lean_sphincs::internals::*;
    assert!(LAYERS == 3 && LAYER_HEIGHTS[0] == 8 && LAYER_HEIGHTS[1] == 8 && LAYER_HEIGHTS[2] == 10);
    assert!(FORS_HEIGHT == 10 && FORS_TREES == 28 && MD_BYTES == 35);
    assert!(TREE_INDEX_BYTES == 3 && LEAF_INDEX_BYTES == 1 && DIGEST_BYTES == 39);
    assert!(ENCODING_INPUT_LEN == 62 && COUNTER_LEN == 4 && PREFIX_LEN == 40);
    assert!(PREFIX_LEN + FORS_TREES * N == 4 * keccak256::RATE);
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

/// The digits of a WOTS+C codeword as the guest dispatches on them, [`DIGIT_GROUP`] at a time, each group's index in
/// base `CHAIN_LEN` in the exponent: little endian, or most significant first if `msb_first` (leanSPHINCS's
/// `base_2b`).
pub(super) fn digit_hints(codeword: &[u8], msb_first: bool) -> Vec<F128> {
    let index = |group: &[u8]| {
        let digit = |j: usize| usize::from(group[if msb_first { j } else { group.len() - 1 - j }]);
        (0..group.len()).fold(0, |index, j| index * lx::CHAIN_LEN + digit(j))
    };
    codeword.chunks(DIGIT_GROUP).map(|group| count(index(group))).collect()
}

/// An 18-byte value as a `KeccakFree` entry: two cells, its first 16 bytes, then its last two and zeros.
pub(super) fn value_cells(value: &[u8; lx::N]) -> Vec<F128> {
    let mut tail = [0; 16];
    tail[..2].copy_from_slice(&value[16..]);
    vec![pack_16_bytes(value), pack_16_bytes(&tail)]
}
const _: () = assert!(lx::N == 18);

/// One leanXMSS signature's witness: the cells its claim is the hash of, the leaf index shifted by each multiple of
/// `LX_WINDOW` and those windows in the exponent, the one-time public key's input ([`wots_stream`]), the digest's
/// bytes in the exponent, and the `KeccakFree` values: the randomizer, every chain's value, the path's siblings from
/// the leaf up.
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
    let mut hints: SubHints = vec![
        ("lx_claim", lean_xmss_claim_input(&(*pk, *message)).to_vec()),
        ("lx_index", windows.clone().map(|x| F128::new(x, 0)).collect()),
        (
            "lx_windows",
            windows.map(|x| count((x % (1 << LX_WINDOW)) as usize)).collect(),
        ),
        ("lx_stream", wots_stream(&lean_xmss_ends(pp, e, &x, values))),
        ("lx_rand", value_cells(sig_randomizer(sig))),
        ("lx_digits", digit_hints(&x, true)),
    ];
    // Every chain's value, in order: a walked chain's start, an unwalked one's popped for no row (`free_skip`).
    for value in values {
        hints.push(("wots_chain", value_cells(value)));
    }
    for sibling in sig_path(sig) {
        hints.push(("lx_sib", value_cells(sibling)));
    }
    Ok(hints)
}

/// A leanXMSS one-time key's chain ends, each chain walked from its value at its digit of `x`.
pub(super) fn lean_xmss_ends(
    pp: &lx::PublicParam,
    e: lean_xmss::LeafIndex,
    x: &[u8; lx::V],
    values: &[lx::Digest; lx::V],
) -> [lx::Digest; lx::V] {
    std::array::from_fn(|i| {
        let start = usize::from(x[i]);
        lx::chain(pp, e, i, start, lx::CHAIN_LEN - 1 - start, values[i])
    })
}

const _: () = assert!(PREFIX_LEN == lean_sphincs::internals::PREFIX_LEN);

/// The guest's grid cells, from cell 3 on, of a hash input `P | ADRSc | values` holding `values` bytes: cell `m` its
/// lanes `2m - 1` and `2m`, through the cell whose lane `2m - 1` ends the block where the values end.
const fn stream_cells(values: usize) -> usize {
    (PREFIX_LEN + values).div_ceil(keccak256::RATE) * keccak256::RATE / 16 - 2
}

/// Blocks of the one-time public key's input `P | ADRSc | ends`, either scheme's, and its grid cells.
pub(super) const WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + lx::V * lx::N);
pub(super) const WOTS_STREAM: usize = stream_cells(lx::V * lx::N);
/// The FORS key's grid cells of the roots: its last block is padding alone.
pub(super) const SP_ROOTS: usize = stream_cells(lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::N);

/// The grid cells of a hash input `P | ADRSc | values`, padded ([`stream_cells`]). The prefix is in none of them.
pub(super) fn packed_stream(values: &[u8]) -> Vec<F128> {
    let len = PREFIX_LEN + values.len();
    let blocks = keccak256::permutations(len);
    let mut bytes = [&[0; PREFIX_LEN][..], values].concat();
    bytes.resize(blocks * keccak256::RATE + 8, 0);
    bytes[len] ^= keccak256::PAD_FIRST;
    bytes[blocks * keccak256::RATE - 1] ^= keccak256::PAD_LAST;
    let lane = |l: usize| u64::from_le_bytes(bytes[8 * l..][..8].try_into().unwrap());
    (3..3 + stream_cells(values.len()))
        .map(|m| F128::new(lane(2 * m - 1), lane(2 * m)))
        .collect()
}

/// A one-time public key's input `P | ADRSc | ends`, either scheme's, as the guest's [`WOTS_STREAM`] grid cells.
pub(super) fn wots_stream(ends: &[lx::Digest; lx::V]) -> Vec<F128> {
    packed_stream(ends.as_flattened())
}

/// One leanSPHINCS signature's witness: its claim's packed cells, the index's pieces and the bytes that spell it in the
/// exponent; `R`, a cell and its last two bytes in the exponent; each FORS leaf index's halves in the exponent and its
/// high half; the FORS key's stream of the roots; `H_msg`'s unused byte in the exponent and its unused lane; then per
/// layer, bottom first, the key's stream and its codeword's bytes in the exponent; and the `KeccakFree` values: each
/// FORS tree's secret and path, each layer's counter, every chain's value and the path.
pub(super) fn lean_sphincs_hints(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
) -> Result<SubHints, AggregateError> {
    use lean_sphincs::internals::*;
    let (seed, r) = (pk_seed(pk), sig_randomizer(sig));
    let input = digest_input(r, seed, pk_root(pk), message);
    let digest = message_digest(r, seed, pk_root(pk), message);
    let second = keccak256::hash(&[&input[..], &[1]].concat());
    let (idx, leaves) = digest_fields(&digest);
    let (t0, t1) = (idx >> 8, idx >> 16);
    let pieces = [t1 >> 8, t1, t0, t1 << 40 | (t0 & 0xff), t0 << 40 | (idx & 0xff)];
    let half = 1 << (FORS_HEIGHT / 2);
    let mut hints: SubHints = vec![
        ("sp_claim", lean_sphincs_claim_input(&(*pk, *message)).to_vec()),
        ("sp_index", pieces.map(|v| F128::new(v, 0)).to_vec()),
        (
            "sp_index_windows",
            (MD_BYTES..DIGEST_BYTES)
                .rev()
                .map(|b| count(digest[b].into()))
                .collect(),
        ),
        ("sp_rand", vec![pack_16_bytes(r)]),
        ("sp_rand_tail", vec![count(r[16].into()), count(r[17].into())]),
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
            vec![
                count(second[7].into()),
                F128::new(u64::from_le_bytes(second[8..16].try_into().unwrap()), 0),
            ],
        ),
    ];
    let key = OtsKey::of_index(0, idx);
    let mut roots = [[0; N]; FORS_TREES];
    for (c, (tree, root)) in sig_fors(sig).iter().zip(&mut roots).enumerate() {
        hints.push(("sp_fors", value_cells(tree.secret())));
        for sibling in tree.path() {
            hints.push(("sp_fors", value_cells(sibling)));
        }
        let leaf = fors_leaf(seed, &key, c, leaves[c] as u32, tree.secret());
        *root = keccak256::path_fold(leaf, leaves[c], tree.path(), |z, i, pair| {
            fors_node(seed, &key, c, z, i as u32, pair)
        });
    }
    hints.push(("sp_roots", packed_stream(roots.as_flattened())));
    let mut signed = fors_pk(seed, &key, &roots);
    for (layer, layer_sig) in sig_layers(sig).iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let (x, leaf) = wots_leaf(seed, &key, &signed, layer_sig.counter(), layer_sig.wots())
            .ok_or(AggregateError::InvalidSignature)?;
        let mut counter = [0; N];
        counter[..COUNTER_LEN].copy_from_slice(&layer_sig.counter().to_be_bytes());
        hints.push(("sp_ctr", value_cells(&counter)));
        let values = layer_sig.wots();
        let ends: [Digest; V] = std::array::from_fn(|i| {
            let start = usize::from(x[i]);
            chain(seed, &key, i, start, CHAIN_LEN - 1 - start, values[i])
        });
        hints.push(("sp_stream", wots_stream(&ends)));
        hints.push(("sp_digits", digit_hints(&x, true)));
        // Every chain's value, an unwalked one's popped for no row (`free_skip`).
        for value in values {
            hints.push(("wots_chain", value_cells(value)));
        }
        for sibling in sig_path(sig, layer) {
            hints.push(("sp_sib", value_cells(sibling)));
        }
        signed = tree_fold(seed, &key, leaf, sig_path(sig, layer));
    }
    if signed != *pk_root(pk) {
        return Err(AggregateError::InvalidSignature);
    }
    Ok(hints)
}
