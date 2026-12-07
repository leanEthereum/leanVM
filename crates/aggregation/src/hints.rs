//! Hint streams and the raw signatures' witnesses.

use super::cells::{count, exponent_bytes, pack_16_bytes, value_cells};
use super::error::AggregateError;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::to_scalar;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F128;

// Both schemes' one-time keys go through the guest's WOTS+C walks: the same chain
// length and DIGIT_GROUP digits dispatched at a time, a whole number of groups to each
// cell of the encoding digest's window.
pub(super) const DIGIT_GROUP: usize = 3;
/// The guest's `LX_WINDOW`: the most path levels one dispatch walks.
pub(super) const LX_WINDOW: usize = 7;
/// The guest's `SP_WINDOW`, likewise for leanSPHINCS's paths.
pub(super) const SP_WINDOW: usize = 3;
const _: () = assert!(
    lean_xmss::internals::W == lean_sphincs::internals::W
        && lean_xmss::internals::V.is_multiple_of(DIGIT_GROUP)
        && lean_sphincs::internals::V.is_multiple_of(DIGIT_GROUP)
);
// A window dispatches on one more bit than its levels, below the guest's 16, its shift
// among the leanXMSS walk's `powers`; the guest dispatches a leanSPHINCS path's last
// window, of at most SP_WINDOW + 1 levels, case by case.
const _: () = assert!(
    LX_WINDOW < 16
        && LX_WINDOW <= DIGIT_GROUP * (lean_xmss::internals::CHAIN_LEN - 1)
        && SP_WINDOW == 3
        && lean_xmss::LOG_LIFETIME == 32
);
// The guest reads the leanSPHINCS digest as this shape lays it out: the FORS leaves
// fill the first call and the second's first bytes, each byte in at most two of them,
// the tree index's three bytes follow, then the bottom leaf, in the second call's low
// lane. It reads the layers' leaves off those bytes, and places a FORS tree index in two
// bytes and a codeword's digits a whole number to a byte.
const _: () = assert!(lean_sphincs::internals::LAYER_HEIGHTS[0] == 8 && lean_sphincs::internals::LAYER_HEIGHTS[1] == 8);
const _: () = assert!(lean_sphincs::internals::LAYER_HEIGHTS[2] == 10 && lean_sphincs::internals::LAYERS == 3);
const _: () = assert!(
    lean_sphincs::internals::FORS_HEIGHT == 10
        && lean_sphincs::internals::FORS_TREES << lean_sphincs::internals::FORS_HEIGHT <= 1 << 16
);
const _: () = assert!(lean_sphincs::internals::TREE_INDEX_BYTES == 3 && lean_sphincs::internals::LEAF_INDEX_BYTES == 1);
const _: () = assert!(
    lean_sphincs::internals::MD_BYTES > 32
        && lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::FORS_HEIGHT
            == 8 * lean_sphincs::internals::MD_BYTES
);
const _: () = assert!(lean_sphincs::internals::DIGEST_CALLS == 2 && 8 % lean_sphincs::internals::W == 0);

/// The first level of each of the guest's leanXMSS path windows: [`LX_WINDOW`] levels each, then the top, at most
/// one more, which has no next level's bit to dispatch on.
pub(super) fn lx_window_starts() -> impl Iterator<Item = usize> {
    let windows = (lean_xmss::LOG_LIFETIME - 2) / LX_WINDOW + 1;
    (0..windows).map(|w| w * LX_WINDOW)
}

/// The end of `H_msg`'s second call's low lane: its bytes past the digest are the
/// guest's `SP_UNUSED_BYTES`, `8 - (DIGEST_BYTES - 32)`.
const SP_LANE_END: usize = 32 + 8;
const _: () =
    assert!(lean_sphincs::internals::DIGEST_BYTES > 32 && lean_sphincs::internals::DIGEST_BYTES <= SP_LANE_END);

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

/// A 32-byte message as two cells.
fn message_cells(message: &[u8; 32]) -> Vec<F128> {
    vec![pack_16_bytes(&message[..16]), pack_16_bytes(&message[16..])]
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

/// One leanXMSS signature's witness: its public parameter and message, which the guest hashes with the root the path
/// reaches into the claim's digest, the randomizer, each chain's start and end, the sibling of every node on the path
/// (each value as its two cells, [`value_cells`]), the zero fillers of the up-front places ([`super::place`]), then
/// the leaf index shifted to each path window's first level and the codeword's digits.
pub(super) fn lean_xmss_hints(
    pk: &LeanXmssPublicKey,
    sig: &LeanXmssSignature,
    message: &lean_xmss::Message,
) -> Result<SubHints, AggregateError> {
    use lean_xmss::internals::{
        CHAIN_LEN, chain, codeword, message_digest, pk_public_param, sig_chain_values, sig_path, sig_randomizer,
    };
    let pp = pk_public_param(pk);
    let index = u64::from(sig.leaf_index());
    let shifted = lx_window_starts().map(|z| F128::new(index >> z, 0));
    // The root is the one the path reaches, which the claim's digest binds: only the codeword is needed.
    let digest = message_digest(pp, sig.leaf_index(), sig_randomizer(sig), message);
    let codeword = codeword(&digest).ok_or(AggregateError::InvalidSignature)?;
    let message = message_cells(message);
    let mut hints: SubHints = vec![
        ("lx_param", value_cells(pp)),
        ("lx_message", vec![message[0]]),
        ("lx_message", vec![message[1]]),
        ("randomizer", value_cells(sig_randomizer(sig))),
    ];
    let starts = sig_chain_values(sig);
    for value in starts {
        hints.push(("chain_starts", value_cells(value)));
    }
    for sibling in sig_path(sig) {
        hints.push(("lx_path", value_cells(sibling)));
    }
    for (i, (start, &digit)) in starts.iter().zip(&codeword).enumerate() {
        let end = chain(
            pp,
            sig.leaf_index(),
            i,
            digit.into(),
            CHAIN_LEN - 1 - usize::from(digit),
            *start,
        );
        hints.push(("chain_ends", value_cells(&end)));
    }
    hints.push(("lx_fill", vec![F128::ZERO; super::place::lean_xmss().fill_cells()]));
    hints.push(("lx_index", shifted.collect()));
    hints.push(("lx_digits", digit_hints(&codeword, DIGIT_GROUP).flatten().collect()));
    Ok(hints)
}

/// One leanSPHINCS signature's witness: its message, `PK.seed` and `PK.root`, which the guest hashes into the claim's
/// digest, the randomizer, the zero fillers of the up-front places ([`super::place`]), the bytes of `H_msg`'s second
/// call's low lane past the digest, each FORS tree's secret and the sibling of every node on its climb, then per layer,
/// bottom first, the encoding counter's bytes, the codeword digits (three at a time, in the exponent), each chain's
/// start and end, the one-time key's fillers, and the sibling of every node on the key's path, each value as its two
/// cells ([`value_cells`]). Bytes are in the exponent ([`exponent_bytes`]).
///
/// The guest derives the index and every FORS leaf from the digest itself, so nothing here carries them.
pub(super) fn lean_sphincs_hints(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
) -> Result<SubHints, AggregateError> {
    use lean_sphincs::internals::{FORS_HEIGHT, sig_fors, sig_randomizer};
    let pk_seed = lean_sphincs::internals::pk_seed(pk);
    let halves = message_cells(message);
    let mut hints: SubHints = vec![
        ("sp_message", vec![halves[0]]),
        ("sp_message", vec![halves[1]]),
        ("sp_seed", value_cells(pk_seed)),
        ("sp_root", value_cells(lean_sphincs::internals::pk_root(pk))),
        ("sp_rand", value_cells(sig_randomizer(sig))),
        ("sp_fill", vec![F128::ZERO; super::place::lean_sphincs().fill_cells()]),
    ];
    let digest = lean_sphincs::internals::h_msg(
        sig_randomizer(sig),
        pk_seed,
        lean_sphincs::internals::pk_root(pk),
        message,
    );
    let (idx, leaves) = lean_sphincs::internals::digest_fields(&digest);
    hints.push((
        "sp_unused",
        exponent_bytes(&digest[lean_sphincs::internals::DIGEST_BYTES..SP_LANE_END]),
    ));
    for tree in sig_fors(sig) {
        hints.push(("sp_fors_secrets", value_cells(tree.secret())));
    }
    // A node's sibling is the child its index bit at the level does not name. The FORS
    // climbs come tree by tree, each from its leaf up.
    let mut level = 0;
    let mut signed = lean_sphincs::internals::fors_recover(pk_seed, idx, &leaves, sig_fors(sig), |pair| {
        let (tree, z) = (level / FORS_HEIGHT, level % FORS_HEIGHT);
        hints.push(("sp_path", value_cells(&pair[1 ^ (leaves[tree] >> z & 1)])));
        level += 1;
    });
    for (layer, layer_sig) in lean_sphincs::internals::sig_layers(sig).iter().enumerate() {
        let key = lean_sphincs::internals::OtsKey::of_index(layer, idx);
        let (codeword, ends) =
            lean_sphincs::internals::wots_ends(pk_seed, &key, &signed, layer_sig.counter(), layer_sig.wots())
                .ok_or(AggregateError::InvalidSignature)?;
        hints.push(("sp_counter", exponent_bytes(&layer_sig.counter().to_be_bytes())));
        hints.extend(digit_hints(&codeword, DIGIT_GROUP).map(|entry| ("digits", entry)));
        for value in layer_sig.wots() {
            hints.push(("chain_starts", value_cells(value)));
        }
        for end in &ends {
            hints.push(("chain_ends", value_cells(end)));
        }
        hints.push((
            "spw_fill",
            vec![F128::ZERO; super::place::lean_sphincs_wots().fill_cells()],
        ));
        let path = lean_sphincs::internals::sig_path(sig, layer);
        for sibling in path {
            hints.push(("sp_path", value_cells(sibling)));
        }
        let leaf = lean_sphincs::internals::wots_leaf_hash(pk_seed, &key, &ends);
        signed = lean_sphincs::internals::tree_fold(pk_seed, &key, leaf, path, |_| {});
    }
    Ok(hints)
}
