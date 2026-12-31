//! Hint streams and the raw signatures' witnesses.

use super::cells::{bytes_word, count, low_limb, pack_16_bytes};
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

/// A randomizer as the guest hints it: its first 16 bytes a cell, its last four a low limb, where the message digest's
/// input holds them.
pub(super) fn randomizer_cells(r: &[u8; lx::N]) -> [F192; 2] {
    [pack_16_bytes(r), low_limb(&r[16..])]
}
const _: () = assert!(lx::N == 20 && lean_sphincs::internals::N == 20 && lx::RANDOMIZER_LEN == lx::N);

/// Values, one word each ([`bytes_word`]), in order: a key's chain starts (one `wots_chain` entry; a chain at the top
/// digit's start is its end, which the guest does not read), or a path's siblings from the leaf's level up.
pub(super) fn value_words(values: &[[u8; lx::N]]) -> Vec<F192> {
    values.iter().map(|value| bytes_word(value)).collect()
}

/// `BE32(v)` where an address's `w3` sits in a hash's word 2: its first two bytes at bits 48 to 64, its last two at 64 to
/// 80.
pub(super) fn index_word(v: u64) -> F192 {
    let b = (v as u32).to_be_bytes().map(u64::from);
    F192::new(b[0] << 48 | b[1] << 56, b[2] | b[3] << 8, 0)
}

/// `BE32(v)` where a hash's word 1 holds a tree's last four bytes: bits 8 to 40 of its high limb, as a low limb.
fn tree_word(v: u64) -> F192 {
    let b = (v as u32).to_be_bytes().map(u64::from);
    F192::new(b[0] << 8 | b[1] << 16 | b[2] << 24 | b[3] << 32, 0, 0)
}

/// A key's stream as the guest holds it, the values of the input `P | ADRSc | values`: a value one word
/// ([`bytes_word`]), but a value a block boundary of the input falls inside two words, its bytes in the earlier block
/// then the rest. Block 0 reads the first five words after the address, each later block its words in the `packed`
/// layout of its first word's bytes (`stream_hash` in the guest).
pub(super) fn key_stream(values: &[[u8; lx::N]]) -> Vec<F192> {
    let mut words = Vec::new();
    for (i, value) in values.iter().enumerate() {
        let start = PREFIX_LEN + lx::N * i;
        let (first, rest) = value.split_at(lx::N.min(keccak256::RATE - start % keccak256::RATE));
        words.push(bytes_word(first));
        if !rest.is_empty() {
            words.push(bytes_word(rest));
        }
    }
    words
}
// Every value boundary is 2 modulo 4 and every block boundary 0, so a block never ends where a value does: the cuts
// are the guest's `cut` writes, at 2, 6, 10, 14 or 18 bytes.
const _: () = assert!(PREFIX_LEN % 4 == 2 && lx::N.is_multiple_of(4) && keccak256::RATE.is_multiple_of(4));

/// The first cell of a key's stream in 16-byte cells past its first two values. The guest no longer reads it.
pub(super) const GRID0: usize = 5;

/// The last cell of a key's stream of `values` bytes of values, 16 bytes a cell.
pub(super) const fn stream_last(values: usize) -> usize {
    (PREFIX_LEN + values - 1) / 16
}

/// leanXMSS's one-time public key's input: its blocks. The guest derives them from `V`, and no longer reads these.
pub(super) const LX_LAST: usize = stream_last(LX_ENDS);
pub(super) const WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + LX_ENDS);
const LX_ENDS: usize = lx::V * lx::N;

/// leanSPHINCS's one-time public key's input and the FORS key's: their blocks. The guest derives them from the
/// counts of values, and no longer reads these.
pub(super) const SP_LAST: usize = stream_last(SP_ENDS);
pub(super) const SP_WOTS_BLOCKS: usize = keccak256::permutations(PREFIX_LEN + SP_ENDS);
pub(super) const SP_ROOTS_LAST: usize = stream_last(SP_FORS_ROOTS);
const SP_ENDS: usize = lean_sphincs::internals::V * lean_sphincs::internals::N;
const SP_FORS_ROOTS: usize = lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::N;
// The guest's `stream_hash` reads block 0 as five words of values: a stream has at least five.
const _: () = assert!(lx::V >= 5 && lean_sphincs::internals::V >= 5 && lean_sphincs::internals::FORS_TREES >= 5);

/// Each leanXMSS path window `u` above the first's part of the address words of the nodes `z` below it, `z` from 1 to
/// `LX_WINDOW u`: `BE32` of its bits at their place in the index, shifted by `z`.
pub(super) fn lean_xmss_q(index: u64) -> Vec<F192> {
    let windows = 1..lean_xmss::LOG_LIFETIME / LX_WINDOW;
    windows
        .flat_map(|u| {
            let bits = index & (255 << (LX_WINDOW * u));
            (1..=LX_WINDOW * u).map(move |z| index_word(bits >> z))
        })
        .collect()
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
        ("lx_rand", randomizer_cells(sig_randomizer(sig)).to_vec()),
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
const SP_TOP_WINDOWS: [(u32, u32); 3] = [(0, 7), (7, 7), (14, 6)];
const _: () = assert!(lean_sphincs::internals::LAYER_HEIGHTS[2] == 20);

/// One leanSPHINCS signature's witness: its claim's hint ([`lean_sphincs_claim_hint`]), `R`, the digest's bits no
/// window reads, each layer's counter, its four bytes as the encoding's input holds them, the index's parts and the
/// windows that spell it in the exponent, each FORS leaf index's halves in the exponent; each FORS tree's secret,
/// siblings and its high half's part of the address words of the nodes below it; then per layer, bottom first, the
/// path's siblings, the key's stream, its codeword's digits in the exponent and every chain's start; then the top
/// windows' parts of the address words below them. The FORS key's stream is not hinted: the trees' top nodes write it.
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
        low_limb(&d[27..31]),
        count(d[31].into()),
        count((d[21] & 63).into()),
        count((d[22] >> 1).into()),
        count((d[26] >> 5).into()),
    ];
    let mut index = vec![F192::new(l0, 0, 0), F192::new(l1, 0, 0)];
    let mut windows = vec![count(l0 as usize), count(l1 as usize)];
    for (lo, n) in SP_TOP_WINDOWS {
        let v = top & (((1 << n) - 1) << lo);
        let kp = (v as u32).to_be_bytes().map(u64::from);
        index.extend([
            tree_word(v << 5),
            tree_word(v),
            F192::new(kp[1] << 56, 0, 0),
            F192::new(kp[2] | kp[3] << 8, 0, 0),
        ]);
        windows.push(count((v >> lo) as usize));
    }
    let top_q = SP_TOP_WINDOWS[1..].iter().flat_map(|&(lo, n)| {
        let v = top & (((1 << n) - 1) << lo);
        (1..=lo).map(move |z| index_word(v >> z))
    });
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
        .map(|layer_sig| low_limb(&layer_sig.counter().to_be_bytes()));
    let mut hints: SubHints = vec![
        ("sp_claim", lean_sphincs_claim_hint(&(*pk, *message))),
        ("sp_rand", randomizer_cells(r).to_vec()),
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
    for (&s, tree) in leaves.iter().zip(sig_fors(sig)) {
        let high = (s / half * half) as u64;
        hints.push(("sp_fors", vec![bytes_word(tree.secret())]));
        hints.push(("sp_fors_sibs", value_words(tree.path())));
        hints.push((
            "sp_fors_q",
            (0..=FORS_HEIGHT / 2).map(|z| index_word(high >> z)).collect(),
        ));
    }
    for ((x, stream, path), layer_sig) in streams.into_iter().zip(layers) {
        hints.push(("sp_sibs", value_words(path)));
        hints.push(("sp_stream", stream));
        hints.push(("sp_digits", digit_hints(&x, 1, CHAIN_LEN)));
        hints.push(("wots_chain", value_words(layer_sig.wots())));
    }
    hints.push(("sp_top_q", top_q.collect()));
    (hints, valid && signed == *pk_root(pk))
}
