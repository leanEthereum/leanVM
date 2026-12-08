//! Hint streams and the raw signatures' witnesses.

use super::cells::{count, pack_16_bytes};
use super::error::AggregateError;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::to_scalar;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F128;

// Both schemes' one-time keys go through the guest's one WOTS+C chain walk: the same chain length and digits
// dispatched a group at a time. leanSPHINCS groups DIGIT_GROUP digits, a byte of its encoding digest; leanXMSS
// LX_DIGIT_GROUP.
pub(super) const DIGIT_GROUP: usize = 4;
/// The guest's `LX_DIGIT_GROUP`.
pub(super) const LX_DIGIT_GROUP: usize = 4;
/// The guest's `LX_WINDOW`: index bits a path dispatch covers.
pub(super) const LX_WINDOW: usize = 8;
const _: () =
    assert!(lean_sphincs::internals::W * DIGIT_GROUP == 8 && lean_sphincs::internals::V.is_multiple_of(DIGIT_GROUP));
const _: () = assert!(
    lean_xmss::internals::W == lean_sphincs::internals::W && lean_xmss::internals::V.is_multiple_of(LX_DIGIT_GROUP)
);
// The guest dispatches on a leaf index a window at a time.
const _: () = assert!(lean_xmss::LOG_LIFETIME == 32 && lean_xmss::LOG_LIFETIME.is_multiple_of(LX_WINDOW));
// The guest reads the leanSPHINCS digest as this shape lays it out: the FORS leaves, two windows each, fill the first
// call's 32 bytes and the second call's first three, the tree index's three bytes follow, the first holding the top
// leaf's two high bits, then the bottom leaf, a byte each layer below the top one, an unused byte and an unused lane.
const _: () = {
    use lean_sphincs::internals::*;
    assert!(LAYERS == 3 && LAYER_HEIGHTS[0] == TREE_WINDOW && LAYER_HEIGHTS[1] == TREE_WINDOW);
    assert!(LAYER_HEIGHTS[2] > TREE_WINDOW && LAYER_HEIGHTS[2] - TREE_WINDOW <= 8 && TREE_WINDOW == 8);
    assert!(FORS_HEIGHT == 2 * FORS_WINDOW && FORS_TREES * FORS_HEIGHT == 280 && MD_BYTES == 35);
    assert!(TREE_INDEX_BYTES == 3 && LEAF_INDEX_BYTES == 1 && DIGEST_BYTES == 39 && DIGEST_CALLS == 2);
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

/// The digits of a WOTS+C codeword as the guest dispatches on them: `size` at a
/// time, then the rest, each group's index little endian in base `CHAIN_LEN`, in the
/// exponent.
pub(super) fn digit_hints(codeword: &[u8], size: usize) -> impl Iterator<Item = Vec<F128>> + '_ {
    codeword.chunks(size).map(|group| {
        let index = group.iter().rev().fold(0, |index, &digit| {
            index * lean_xmss::internals::CHAIN_LEN + digit as usize
        });
        vec![count(index)]
    })
}

/// An 18-byte value as the guest reads it: its slot's two cells, its first 16 bytes, then its last two and zeros.
pub(super) fn value_cells(value: &[u8; lean_xmss::internals::N]) -> Vec<F128> {
    let mut tail = [0; 16];
    tail[..2].copy_from_slice(&value[16..]);
    vec![pack_16_bytes(value), pack_16_bytes(&tail)]
}
const _: () = assert!(lean_xmss::internals::N == 18);

/// One leanXMSS signature's witness: the key's public parameter, its leaf index shifted by each multiple of
/// `LX_WINDOW` and moved to bit 16 (where a hash input's second cell holds it) and those windows in the exponent,
/// then the sibling of every node on the path, the randomizer, the codeword's digits and the chain values they start
/// from, each value its slot's two cells.
pub(super) fn lean_xmss_hints(
    pk: &LeanXmssPublicKey,
    sig: &LeanXmssSignature,
    message: &lean_xmss::Message,
) -> Result<SubHints, AggregateError> {
    use lean_xmss::internals::{codeword, message_digest, pk_public_param, sig_chain_values, sig_path, sig_randomizer};
    let index = u64::from(sig.leaf_index());
    let windows = (0..lean_xmss::LOG_LIFETIME).step_by(LX_WINDOW).map(|s| index >> s);
    let mut hints: SubHints = vec![
        ("lx_param", value_cells(pk_public_param(pk))),
        ("lx_index", windows.clone().map(|x| F128::new(x << 16, 0)).collect()),
        (
            "lx_windows",
            windows.map(|x| count((x % (1 << LX_WINDOW)) as usize)).collect(),
        ),
    ];
    // The root is the key's, which the guest checks against the claim through the key's digest: only the codeword
    // is needed.
    let digest = message_digest(pk_public_param(pk), sig.leaf_index(), sig_randomizer(sig), message);
    let codeword = codeword(&digest).ok_or(AggregateError::InvalidSignature)?;
    for sibling in sig_path(sig) {
        hints.push(("lx_path", value_cells(sibling)));
    }
    hints.push(("randomizer", value_cells(sig_randomizer(sig))));
    hints.push(("lx_digits", digit_hints(&codeword, LX_DIGIT_GROUP).flatten().collect()));
    for value in sig_chain_values(sig) {
        hints.push(("chain_starts", value_cells(value)));
    }
    Ok(hints)
}

/// One leanSPHINCS signature's witness, stream by stream: `PK.seed`, `PK.root` and the randomizer, each value its slot's
/// two cells; the index without its low 8 v bits, moved to bit 16, and the digest's bytes that spell it, in the
/// exponent; per FORS tree its secret and path, its leaf's two windows in the exponent and its leaf above the low window
/// at bit 48; the layers' counters, each the two halves of its big-endian bytes, and their paths; per layer, bottom
/// first, the encoding digest's bytes in the exponent and the chain values; then `H_msg`'s byte and lane past the
/// digest.
pub(super) fn lean_sphincs_hints(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
) -> Result<SubHints, AggregateError> {
    use lean_sphincs::internals::*;
    let seed = pk_seed(pk);
    let digest = h_msg(sig_randomizer(sig), seed, pk_root(pk), message);
    let (idx, leaves) = digest_fields(&digest);
    // The bottom leaf's byte, the tree index's three before it.
    let index_byte = DIGEST_BYTES - 1;
    let mut hints: SubHints = vec![
        ("sp_seed", value_cells(seed)),
        ("sp_root", value_cells(pk_root(pk))),
        ("sp_rand", value_cells(sig_randomizer(sig))),
        (
            "sp_index",
            (0..4).map(|v| F128::new((idx >> (8 * v)) << 16, 0)).collect(),
        ),
        (
            "sp_index_windows",
            (0..4).map(|v| count(digest[index_byte - v].into())).collect(),
        ),
        (
            "sp_fors",
            sig_fors(sig)
                .iter()
                .flat_map(|tree| [tree.secret()].into_iter().chain(tree.path()).flat_map(value_cells))
                .collect(),
        ),
        (
            "sp_fors_windows",
            leaves
                .iter()
                .flat_map(|&s| [count(s % (1 << FORS_WINDOW)), count(s >> FORS_WINDOW)])
                .collect(),
        ),
        (
            "sp_fors_index",
            leaves
                .iter()
                .map(|&s| F128::new(((s >> FORS_WINDOW) as u64) << 48, 0))
                .collect(),
        ),
        (
            "sp_counters",
            sig_layers(sig)
                .iter()
                .flat_map(|layer| {
                    let be = layer.counter().to_be_bytes();
                    [u16::from_le_bytes([be[0], be[1]]), u16::from_le_bytes([be[2], be[3]])]
                })
                .map(|half| F128::new(half.into(), 0))
                .collect(),
        ),
        (
            "sp_path",
            (0..LAYERS)
                .flat_map(|layer| sig_path(sig, layer))
                .flat_map(value_cells)
                .collect(),
        ),
    ];
    let mut signed = fors_recover(seed, idx, &leaves, sig_fors(sig));
    for (layer, layer_sig) in sig_layers(sig).iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let (codeword, leaf) = wots_leaf(seed, &key, &signed, layer_sig.counter(), layer_sig.wots())
            .ok_or(AggregateError::InvalidSignature)?;
        let bytes = codeword.chunks(DIGIT_GROUP).map(|group| {
            let byte = group
                .iter()
                .fold(0, |byte, &digit| byte * CHAIN_LEN + usize::from(digit));
            count(byte)
        });
        hints.push(("sp_digits", bytes.collect()));
        for value in layer_sig.wots() {
            hints.push(("chain_starts", value_cells(value)));
        }
        signed = tree_fold(seed, &key, leaf, sig_path(sig, layer));
    }
    hints.push(("sp_unused", vec![count(digest[DIGEST_BYTES].into())]));
    let high = u64::from_le_bytes(digest[DIGEST_BYTES + 1..][..8].try_into().unwrap());
    hints.push(("sp_unused_high", vec![F128::new(high, 0)]));
    Ok(hints)
}
