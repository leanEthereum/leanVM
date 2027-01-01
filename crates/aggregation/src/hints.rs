//! Hint streams and the raw signatures' witnesses.

use super::cells::{bytes_word, count};
use super::error::AggregateError;
use super::statement::{lean_sphincs_claim_hint, lean_xmss_claim_hint};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::to_scalar;
use lean_xmss::internals::{self as lx, PREFIX_LEN};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;

// leanXMSS's digits are dispatched DIGIT_GROUP at a time, a byte of the digest.
pub(super) const DIGIT_GROUP: usize = 4;
/// The guest's `LX_WINDOW`: index bits a path dispatch covers.
pub(super) const LX_WINDOW: usize = 8;
const _: () = assert!(lx::W * DIGIT_GROUP == 8 && lx::V.is_multiple_of(DIGIT_GROUP));
// The guest dispatches on a leaf index a window at a time, and its digest reads the index's bytes off the windows.
const _: () = assert!(lean_xmss::LOG_LIFETIME == 32 && LX_WINDOW == 8);
// The guest reads the leanSPHINCS digest as this shape lays it out: each FORS leaf index two halves of 5 bits, the 170
// bits from the digest's first byte; then the bottom layer's tree, 25 bits of bytes 22 to 25, whose low 5 bits are the
// middle layer's leaf and the rest the top layer's (20 bits, windows of 7, 7 and 6 bits); then the bottom leaf, the
// low 5 bits of byte 26. A codeword's digits are 4 bits, two a byte. Every hash input starts with a 42-byte prefix.
const _: () = {
    use lean_sphincs::internals::*;
    assert!(LAYERS == 3 && LAYER_HEIGHTS[0] == 5 && LAYER_HEIGHTS[1] == 5 && LAYER_HEIGHTS[2] == 20);
    assert!(FORS_HEIGHT == 10 && FORS_TREES == 17 && MD_BYTES == 22);
    assert!(W == 4 && V == 40 && CHAIN_LEN == 16 && N == 20);
    assert!(ENCODING_INPUT_LEN == 66 && COUNTER_LEN == 4 && PREFIX_LEN == 42);
};
const _: () = assert!(PREFIX_LEN == lean_sphincs::internals::PREFIX_LEN);

/// Named hint entries for one signature, child proof or deferred claim, ordered within each stream.
pub(super) type SubHints = Vec<(&'static str, Vec<F192>)>;

/// An edit to a node's hints: how a test hands the guest a witness the honest host
/// would not.
#[cfg(any(test, feature = "fuzzing"))]
pub(super) type Forgery = Box<dyn FnOnce(&mut Hints)>;

#[cfg(any(test, feature = "fuzzing"))]
thread_local! {
    /// The forgery the next node this thread aggregates gets.
    pub(super) static FORGE: std::cell::RefCell<Option<Forgery>> = const { std::cell::RefCell::new(None) };
    /// Why the prover refused the last node this thread aggregated.
    pub(super) static REFUSAL: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

#[cfg(feature = "fuzzing")]
thread_local! {
    /// Whether the next node this thread aggregates stops after its run.
    pub(super) static EXECUTE_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The run of the last node stopped there: its stats and memory size, or why it failed.
    pub(super) static RUN: std::cell::RefCell<Option<Result<(isa::Stats, usize), String>>> =
        const { std::cell::RefCell::new(None) };
    /// What the next leaf this thread aggregates adds to its deferred value.
    pub(super) static LEAF_LIE: std::cell::Cell<F192> = const { std::cell::Cell::new(F192::ZERO) };
}

/// The `hint_witness` streams of a run: each a name and its entries, in the order the guest pops them.
#[derive(Default)]
pub(super) struct Hints(pub(super) Vec<(String, Vec<Vec<F192>>)>);

impl Hints {
    pub(super) fn push(&mut self, name: &str, entry: Vec<F192>) {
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
    pub(super) fn stream_mut(&mut self, name: &str) -> &mut Vec<Vec<F192>> {
        let (_, entries) = self.0.iter_mut().find(|(n, _)| n == name).expect("a hinted stream");
        entries
    }

    /// Entry `i` of stream `name`, for a test to forge.
    #[cfg(test)]
    pub(super) fn entry_mut(&mut self, name: &str, i: usize) -> &mut Vec<F192> {
        &mut self.stream_mut(name)[i]
    }

    /// The streams as [`dispatch::TieredProver::prove`] takes them.
    pub(super) fn witness(self) -> Vec<(String, Vec<Vec<verifier::E>>)> {
        let scalars = |entry: Vec<F192>| entry.iter().map(to_scalar).collect();
        let streams = self.0.into_iter();
        streams
            .map(|(name, entries)| (name, entries.into_iter().map(scalars).collect()))
            .collect()
    }
}

/// The digits of a WOTS+C codeword as the guest dispatches on them, `group` at a time, each group's index in base
/// `base`, most significant first, in the exponent.
pub(super) fn digit_hints(codeword: &[u8], group: usize, base: usize) -> Vec<F192> {
    let index = |digits: &[u8]| digits.iter().fold(0, |index, &d| index * base + usize::from(d));
    codeword.chunks(group).map(|digits| count(index(digits))).collect()
}

/// A randomizer as the guest hints it, where the message digest's input holds it: a word of its first 16 bytes, then
/// one of its last four.
pub(super) fn randomizer_words(r: &[u8; lx::N]) -> [F192; 2] {
    [bytes_word(&r[..16]), bytes_word(&r[16..])]
}
const _: () = assert!(lx::N == 20 && lean_sphincs::internals::N == 20 && lx::RANDOMIZER_LEN == lx::N);

/// Values, one word each ([`bytes_word`]), in order: a key's chain starts (one `wots_chain` entry; a chain at the top
/// digit's start is its end, which the guest does not read), or a path's siblings from the leaf's level up.
pub(super) fn value_words(values: &[[u8; lx::N]]) -> Vec<F192> {
    values.iter().map(|value| bytes_word(value)).collect()
}

/// `BE32(w2) | BE32(w3)` where a hash's word 2 holds an address's `w2` and `w3`, its low limb, `w3` taken modulo 2^32.
pub(super) fn address_word(w2: u32, w3: u64) -> F192 {
    F192::new((u64::from(w2) << 32 | u64::from(w3 as u32)).swap_bytes(), 0, 0)
}

/// `BE32(v)` where a hash's word 1 holds a tree's last four bytes, bytes 1 to 4 of its middle limb, as a low limb.
fn tree_word(v: u64) -> F192 {
    let [a, b, c, d] = (v as u32).to_be_bytes();
    bytes_word(&[0, a, b, c, d])
}

/// A key's stream as the guest holds it: the values that its hash's input `P | ADRSc | values` holds after the prefix,
/// one word each ([`bytes_word`]). A value that a boundary of the input's blocks falls inside is two words: its bytes
/// in the earlier block, then the rest. Block 0 reads the first five words, and each later block its words in the input
/// layout whose word 0 holds as many bytes as the block's first (`stream_hash` in the guest).
pub(super) fn key_stream(values: &[[u8; lx::N]]) -> Vec<F192> {
    let mut words = Vec::new();
    for (i, value) in values.iter().enumerate() {
        let room = keccak256::RATE - (PREFIX_LEN + lx::N * i) % keccak256::RATE;
        let (first, rest) = value.split_at(room.min(lx::N));
        words.push(bytes_word(first));
        if !rest.is_empty() {
            words.push(bytes_word(rest));
        }
    }
    words
}
// Every value boundary is 2 modulo 4 and every block boundary 0, so a block never ends where a value does: the cuts
// are `KECCAK`'s output layouts 9 to 13, after 2, 6, 10, 14 or 18 bytes.
const _: () = assert!(PREFIX_LEN % 4 == 2 && lx::N.is_multiple_of(4) && keccak256::RATE.is_multiple_of(4));

// The guest's `stream_hash` reads block 0 as five words of values: a stream has at least five.
const _: () = assert!(lx::V >= 5 && lean_sphincs::internals::V >= 5 && lean_sphincs::internals::FORS_TREES >= 5);

/// The bits of a leaf index that a path window `(lo, n)` reads, `n` from bit `lo`, at their place in it.
fn window_bits(index: u64, (lo, n): (usize, usize)) -> u64 {
    index & (((1 << n) - 1) << lo)
}

/// Each window above the first's part of the address words of the nodes `z` below it, `z` from 1 to its first bit, on
/// the path of the leaf `index` in a tree of height `height`: its bits shifted by `z`, and in the top window's the
/// level `z`.
fn window_words(index: u64, height: usize, windows: &[(usize, usize)]) -> Vec<F192> {
    let words = |&(lo, n): &(usize, usize)| {
        let bits = window_bits(index, (lo, n));
        let level = move |z| if lo + n == height { z as u32 } else { 0 };
        (1..=lo).map(move |z| address_word(level(z), bits >> z))
    };
    windows[1..].iter().flat_map(words).collect()
}

/// A leanXMSS path's [`window_words`].
pub(super) fn lean_xmss_q(index: u64) -> Vec<F192> {
    let windows: [_; lean_xmss::LOG_LIFETIME / LX_WINDOW] = std::array::from_fn(|u| (LX_WINDOW * u, LX_WINDOW));
    window_words(index, lean_xmss::LOG_LIFETIME, &windows)
}

/// One leanXMSS signature's witness: its claim's hint ([`lean_xmss_claim_hint`]), the randomizer, the leaf index
/// shifted by each multiple of `LX_WINDOW` and those windows in the exponent, the digest's bytes in the exponent, every
/// chain's start, the one-time key's stream ([`key_stream`]), the path's siblings and each window's part of the address
/// words below it.
pub(super) fn lean_xmss_hints(
    pk: &LeanXmssPublicKey,
    sig: &LeanXmssSignature,
    message: &lean_xmss::Message,
) -> Result<SubHints, AggregateError> {
    use lx::*;
    let (pp, e) = (pk_public_param(pk), sig.leaf_index());
    let index = u64::from(e);
    let windows = (0..lean_xmss::LOG_LIFETIME).step_by(LX_WINDOW).map(|s| index >> s);
    // `lean_xmss::verify`'s walk: the digest a codeword, and the one-time key's leaf and the path reaching the root.
    let digest = message_digest(sig_randomizer(sig), pp, pk_root(pk), e, message);
    let x = codeword(&digest).ok_or(AggregateError::InvalidSignature)?;
    let values = sig_chain_values(sig);
    let ends = chain_ends(pp, e, &x, values);
    let root = keccak256::path_fold(
        wots_pk(pp, e, &ends),
        e as usize,
        sig_path(sig),
        |level, j, children| node(pp, level, j as u32, children),
    );
    if root != *pk_root(pk) {
        return Err(AggregateError::InvalidSignature);
    }
    let hints: SubHints = vec![
        ("lx_claim", lean_xmss_claim_hint(&(*pk, *message))),
        ("lx_rand", randomizer_words(sig_randomizer(sig)).to_vec()),
        ("lx_index", windows.clone().map(|x| F192::new(x, 0, 0)).collect()),
        (
            "lx_windows",
            windows.map(|x| count((x % (1 << LX_WINDOW)) as usize)).collect(),
        ),
        ("lx_digits", digit_hints(&x, DIGIT_GROUP, lx::CHAIN_LEN)),
        ("wots_chain", value_words(values)),
        ("lx_stream", key_stream(&ends)),
        ("lx_sibs", value_words(sig_path(sig))),
        ("lx_q", lean_xmss_q(index)),
    ];
    Ok(hints)
}

/// The top layer's leaf windows, by their first bit and width: window `w`'s are `7 w` and `7 - w // 2`, `lo` and `n` in
/// the guest's `sp_top_window`.
const SP_TOP_WINDOWS: [(usize, usize); 3] = [(0, 7), (7, 7), (14, 6)];
const _: () = assert!(lean_sphincs::internals::LAYER_HEIGHTS[2] == 20);

/// One leanSPHINCS signature's witness: its claim's hint ([`lean_sphincs_claim_hint`]), `R`, the digest's bits no
/// window reads, each layer's counter, its four bytes as the encoding's input holds them, the index's parts and the
/// windows that spell it in the exponent, each FORS leaf index's halves in the exponent; each FORS tree's secret,
/// siblings and the address words of its leaf and lower nodes, less its low half's bits; then per layer, bottom
/// first, the path's siblings, the key's stream, its codeword's digits in the exponent and every chain's start; then
/// the top windows' parts of the address words below them, the level in the top one's. The FORS key's stream is not
/// hinted: the trees' top nodes write it.
pub(super) fn lean_sphincs_hints(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
) -> Result<SubHints, AggregateError> {
    use lean_sphincs::internals::*;
    let digest = message_digest(sig_randomizer(sig), pk_seed(pk), pk_root(pk), message);
    let (hints, valid) = lean_sphincs_hints_at(pk, sig, message, digest_fields(&digest));
    valid.then_some(hints).ok_or(AggregateError::InvalidSignature)
}

/// [`lean_sphincs_hints`] at the index and FORS leaves `(idx, leaves)`: the witness a prover holding `sig` hints to
/// have the guest dispatch on them. Also whether the signature verifies there: every layer's encoding a codeword, and
/// the top layer reaching `PK.root`.
pub(super) fn lean_sphincs_hints_at(
    pk: &LeanSphincsPublicKey,
    sig: &LeanSphincsSignature,
    message: &lean_sphincs::Message,
    (idx, leaves): (u64, [usize; lean_sphincs::internals::FORS_TREES]),
) -> (SubHints, bool) {
    use lean_sphincs::internals::*;
    let (seed, r) = (pk_seed(pk), sig_randomizer(sig));
    let d = message_digest(r, seed, pk_root(pk), message);
    let (l0, l1, top) = (idx % 32, (idx >> 5) % 32, idx >> 10);
    let junk = vec![
        bytes_word(&d[27..31]),
        count(d[31].into()),
        count((d[21] & 63).into()),
        count((d[22] >> 1).into()),
        count((d[26] >> 5).into()),
    ];
    let mut index = vec![F192::new(l0, 0, 0), F192::new(l1, 0, 0)];
    let mut windows = vec![count(l0 as usize), count(l1 as usize)];
    for window in SP_TOP_WINDOWS {
        let v = window_bits(top, window);
        let kp = (v as u32).to_be_bytes();
        index.extend([
            tree_word(v << 5),
            tree_word(v),
            bytes_word(&[0, 0, 0, 0, 0, 0, 0, kp[1]]),
            bytes_word(&kp[2..]),
        ]);
        windows.push(count((v >> window.0) as usize));
    }
    let half = 1 << (FORS_HEIGHT / 2);
    let key = OtsKey::of_index(0, idx);
    let roots = fors_roots(seed, &key, &leaves, sig_fors(sig));
    let layers = sig_layers(sig);
    let mut streams = Vec::new();
    let (mut signed, mut valid) = (fors_pk(seed, &key, &roots), true);
    for (layer, layer_sig) in layers.iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let enc = encoding(seed, &key, &signed, layer_sig.counter());
        valid &= codeword(&enc).is_some();
        let x = digits(&enc);
        let ends = chain_ends(seed, &key, &x, layer_sig.wots());
        let path = sig_path(sig, layer);
        signed = tree_fold(seed, &key, wots_pk(seed, &key, &ends), path);
        streams.push((x, key_stream(&ends), path));
    }
    let counters = layers
        .iter()
        .map(|layer_sig| bytes_word(&layer_sig.counter().to_be_bytes()));
    let mut hints: SubHints = vec![
        ("sp_claim", lean_sphincs_claim_hint(&(*pk, *message))),
        ("sp_rand", randomizer_words(r).to_vec()),
        ("sp_junk", junk),
        ("sp_ctr", counters.collect()),
        ("sp_index", index),
        ("sp_index_windows", windows),
        (
            "sp_fors_windows",
            leaves
                .iter()
                .flat_map(|&s| [count(s % half), count(s / half)])
                .collect(),
        ),
    ];
    for (ch, (&s, tree)) in leaves.iter().zip(sig_fors(sig)).enumerate() {
        let high = ((ch << FORS_HEIGHT) + s / half * half) as u64;
        hints.push(("sp_fors", vec![bytes_word(tree.secret())]));
        hints.push(("sp_fors_sibs", value_words(tree.path())));
        hints.push((
            "sp_fors_q",
            (0..=FORS_HEIGHT / 2)
                .map(|z| address_word(z as u32, high >> z))
                .collect(),
        ));
    }
    for ((x, stream, path), layer_sig) in streams.into_iter().zip(layers) {
        hints.push(("sp_sibs", value_words(path)));
        hints.push(("sp_stream", stream));
        hints.push(("sp_digits", digit_hints(&x, 1, CHAIN_LEN)));
        hints.push(("wots_chain", value_words(layer_sig.wots())));
    }
    hints.push(("sp_top_q", window_words(top, LAYER_HEIGHTS[2], &SP_TOP_WINDOWS)));
    (hints, valid && signed == *pk_root(pk))
}
