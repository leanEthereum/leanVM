//! The one-time signature, WOTS+C: `v` hash chains of `2^w - 1` steps, and a
//! target-sum code in place of the Winternitz checksum.
//!
//! The message digest of key `e` is `H(R | P | root | FRAME | M | BE32(e))`, its first `n` bytes read as `v` digits of
//! `w` bits, most significant first within a byte. It is a codeword when they sum to `T`. The signer grinds the
//! randomizer `R` until it is, two permutations a trial.

use keccak256::{OUT_LEN, RATE};

use crate::*;

/// The signed context: `leanXMSS:n18:h32:w4v72T147`, then zeros.
pub const CONTEXT: [u8; 40] = {
    let tag = b"leanXMSS:n18:h32:w4v72T147";
    let mut out = [0; 40];
    let mut k = 0;
    while k < tag.len() {
        out[k] = tag[k];
        k += 1;
    }
    out
};
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; 42] = {
    let mut out = [0; 42];
    out[1] = CONTEXT.len() as u8;
    let mut k = 0;
    while k < CONTEXT.len() {
        out[2 + k] = CONTEXT[k];
        k += 1;
    }
    out
};
/// Bytes of the message digest's input `R | P | root | FRAME | M | BE32(e)`: one block, the padding a second.
pub const DIGEST_INPUT_LEN: usize = RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE;
const _: () = assert!(DIGEST_INPUT_LEN == 136 && DIGEST_INPUT_LEN == RATE);

/// The starts of the `v` chains of key `e`, one hash of the seed each.
pub(crate) fn wots_secrets(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex) -> [Digest; V] {
    core::array::from_fn(|i| th(pp, &prf_adrs(e, i), seed.as_bytes()))
}

/// One step of chain `i` of key `e`, from position `j` to `j + 1`: `Th(P, ADRSc(CHAIN, e, i, j), value)`.
pub fn chain_step(pp: &PublicParam, e: LeafIndex, i: usize, j: usize, value: &Digest) -> Digest {
    th(pp, &chain_adrs(e, i, j), value)
}

/// `steps` steps of chain `i` of key `e` from position `start`.
pub fn chain(pp: &PublicParam, e: LeafIndex, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start..start + steps).fold(value, |current, j| chain_step(pp, e, i, j, &current))
}

/// The address of chain `i`'s secret of key `e`.
fn prf_adrs(e: LeafIndex, i: usize) -> Adrs {
    adrs(ADRS_WOTS_PRF, e, i as u32, 0)
}

/// The address of the step of chain `i` of key `e` from position `j`.
pub fn chain_adrs(e: LeafIndex, i: usize, j: usize) -> Adrs {
    adrs(ADRS_CHAIN, e, i as u32, j as u32)
}

/// The address of key `e`'s one-time public key.
pub fn wots_pk_adrs(e: LeafIndex) -> Adrs {
    adrs(ADRS_WOTS_PK, e, 0, 0)
}

/// The Merkle leaf of key `e`, its one-time public key: `Th` over its `v` chain ends.
pub fn wots_pk(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &wots_pk_adrs(e), ends)
}

/// The digest's input of key `e`, `R | P | root | FRAME | M | BE32(e)`. The leaf index makes a randomizer search
/// target one key's codeword, not any of the keys'.
pub fn digest_input(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0; DIGEST_INPUT_LEN];
    let parts: [&[u8]; 6] = [randomizer, pp, root, &FRAME, message, &e.to_be_bytes()];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

/// The message digest of key `e`, `Keccak-256(R | P | root | FRAME | M | BE32(e))`, all 32 bytes.
pub fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> keccak256::Hash {
    keccak256::hash(&digest_input(randomizer, pp, root, e, message))
}

/// The randomizer `base + c`, both little endian, modulo `2^(8 RANDOMIZER_LEN)`: a 128-bit word, then a 16-bit one.
pub(crate) fn randomizer_plus(base: &Randomizer, c: u64) -> Randomizer {
    let (low, high) = base.split_first_chunk::<16>().unwrap();
    let (low, carry) = u128::from_le_bytes(*low).overflowing_add(c.into());
    let high = u16::from_le_bytes(*high.as_array().unwrap()).wrapping_add(carry.into());
    let mut out = [0; RANDOMIZER_LEN];
    out[..16].copy_from_slice(&low.to_le_bytes());
    out[16..].copy_from_slice(&high.to_le_bytes());
    out
}
const _: () = assert!(RANDOMIZER_LEN == 16 + 2);

/// The digest's `v` digits, if it is a codeword.
pub fn codeword(digest: &keccak256::Hash) -> Option<[u8; V]> {
    is_codeword(&lanes_at(0, &digest[..N])).then(|| digits(digest))
}

/// Lanes that hold a digest's first `n` bytes.
const VALUE_LANES: usize = 3;

/// The [`VALUE_LANES`] little-endian lanes that hold `bytes` from byte `shift` on, and zeros elsewhere.
fn lanes_at(shift: usize, bytes: &[u8]) -> [u64; VALUE_LANES] {
    let mut out = [0; 8 * VALUE_LANES];
    out[shift..shift + bytes.len()].copy_from_slice(bytes);
    core::array::from_fn(|j| u64::from_le_bytes(*out[8 * j..].first_chunk().unwrap()))
}

/// The `v` digits of the digest's first `n` bytes, codeword or not: digit `4 b + k` is `(byte_b >> (6 - 2 k)) & 3`.
pub fn digits(digest: &keccak256::Hash) -> [u8; V] {
    const _: () = assert!(W == 2);
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// Whether the digest held by the first bytes of `lanes`, little endian, is a codeword: its two-bit digits sum to `T`,
/// a digit being its low bit plus twice its high bit, whatever their order in a byte. The bits of `lanes` past the
/// digest's first `n` bytes do not count.
fn is_codeword(lanes: &[u64; VALUE_LANES]) -> bool {
    const _: () = assert!(W == 2 && W * V == 8 * N && 8 * (VALUE_LANES - 1) < N && N <= 8 * VALUE_LANES);
    const LOW: u64 = u64::MAX / 3;
    let digit_sum = |word: u64| (word & LOW).count_ones() + 2 * (word & !LOW).count_ones();
    let past = 8 * (8 * VALUE_LANES - N);
    let [a, b, c] = *lanes;
    digit_sum(a) + digit_sum(b) + digit_sum(c << past) == TARGET_SUM as u32
}

/// Trials hashed at once.
const GRIND_BATCH: usize = 64;

/// The least `c` below `MAX_RANDOMIZER_TRIALS` whose randomizer `base + c`, as the first [`RANDOMIZER_LEN`] bytes of
/// `input`, makes its digest a codeword: the least, which keeps one key to one codeword. A trial costs two
/// permutations, the input's block and the padding's.
fn least_trial(input: &[u8; DIGEST_INPUT_LEN], base: &Randomizer) -> Option<u64> {
    let (mut inputs, mut digests) = ([*input; GRIND_BATCH], [[0; OUT_LEN]; GRIND_BATCH]);
    (0..MAX_RANDOMIZER_TRIALS).step_by(GRIND_BATCH).find_map(|first| {
        let n = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
        for (c, input) in (first..).zip(&mut inputs[..n]) {
            input[..RANDOMIZER_LEN].copy_from_slice(&randomizer_plus(base, c));
        }
        let (inputs, digests) = (&inputs[..n], &mut digests[..n]);
        keccak256::hash_many(inputs.as_flattened(), DIGEST_INPUT_LEN, digests.as_flattened_mut());
        digests
            .iter()
            .position(|d| codeword(d).is_some())
            .map(|hit| first + hit as u64)
    })
}

/// `R_0`, the first randomizer key `e` tries for `message`: `Th(P, ADRSc(KEYS, e, 1, 0), S | M)`.
#[cfg(feature = "std")]
fn first_randomizer(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex, message: &Message) -> Randomizer {
    let mut hasher = hasher(pp, &adrs(ADRS_KEYS, e, 1, 0));
    keccak256::truncate(hasher.update(seed.as_bytes()).update(message).finalize())
}

/// The value of each chain of key `e` at its digit's position.
#[cfg(feature = "std")]
pub(crate) fn wots_open(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex, x: &[u8; V]) -> [Digest; V] {
    let secrets = wots_secrets(pp, seed, e);
    core::array::from_fn(|i| chain(pp, e, i, 0, x[i] as usize, secrets[i]))
}

/// `Ots.sign`: the randomizer of the LEAST admissible trial `R_0 + c` and the chain
/// value each digit opens. Deterministic in its inputs, so signing one message again
/// gives the same signature and a key never opens two codewords.
#[cfg(feature = "std")]
pub(crate) fn wots_sign(
    pp: &PublicParam,
    root: &Digest,
    seed: &SchemeSeed,
    e: LeafIndex,
    message: &Message,
) -> Option<(Randomizer, [Digest; V])> {
    let base = first_randomizer(pp, seed, e, message);
    let input = digest_input(&[0; RANDOMIZER_LEN], pp, root, e, message);
    let randomizer = randomizer_plus(&base, least_trial(&input, &base)?);
    let x = codeword(&message_digest(&randomizer, pp, root, e, message))?;
    Some((randomizer, wots_open(pp, seed, e, &x)))
}

/// `Ots.leaf`: the leaf a claimed signature recovers, or `None` if the digest is not a
/// codeword.
pub fn wots_leaf(
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
    randomizer: &Randomizer,
    values: &[Digest; V],
) -> Option<Digest> {
    let x = codeword(&message_digest(randomizer, pp, root, e, message))?;
    Some(wots_pk(pp, e, &chain_ends(pp, e, &x, values)))
}

/// Each chain's end, from the value at its digit's position.
#[cfg(not(feature = "std"))]
fn chain_ends(pp: &PublicParam, e: LeafIndex, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    core::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pp, e, i, start, CHAIN_LEN - 1 - start, values[i])
    })
}

/// Each chain's end, from the value at its digit's position: as [`chain`] computes it, each step one batch over the
/// chains still running.
#[cfg(feature = "std")]
fn chain_ends(pp: &PublicParam, e: LeafIndex, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    let mut ends = *values;
    for from in 0..CHAIN_LEN - 1 {
        let running: Vec<usize> = (0..V).filter(|&i| usize::from(x[i]) <= from).collect();
        let steps = running.iter().map(|&i| (chain_adrs(e, i, from), [ends[i]]));
        for (&i, end) in running.iter().zip(th_many(pp, steps)) {
            ends[i] = end;
        }
    }
    ends
}

/// The leaves of the `n` keys from `first` on, from the seed: what key generation and a
/// signature's path spend their hashes on. As [`wots_secrets`], [`chain`] and
/// [`wots_pk`] compute them, each stage one batch over every key: the secrets,
/// each chain step, then the leaves.
#[cfg(feature = "std")]
pub(crate) fn wots_public_leaves(pp: &PublicParam, seed: &SchemeSeed, first: LeafIndex, n: usize) -> Vec<Digest> {
    let key = |k: usize| first + (k / V) as u32;
    // Chain `i` of the `k`th key at `k * V + i`.
    let prf = (0..n * V).map(|k| (prf_adrs(key(k), k % V), [*seed.as_bytes()]));
    let mut values = th_many(pp, prf);
    for from in 0..CHAIN_LEN - 1 {
        let steps = values.iter().enumerate();
        values = th_many(pp, steps.map(|(k, &value)| (chain_adrs(key(k), k % V, from), [value])));
    }
    let ends = values.as_chunks::<V>().0.iter().enumerate();
    th_many(pp, ends.map(|(k, &ends)| (wots_pk_adrs(first + k as u32), ends)))
}

#[cfg(all(test, feature = "std"))]
pub(crate) mod tests {
    use super::*;

    /// The leaf of key `e`, one hash input at a time.
    pub(crate) fn one_key_leaf(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex) -> Digest {
        let secrets = wots_secrets(pp, seed, e);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0, CHAIN_LEN - 1, secrets[i]));
        wots_pk(pp, e, &ends)
    }

    /// The first randomizer, counting up from zero, under which the digits of the digest of `message` under `pp`,
    /// `root` and key `e` sum to `sum`, and those digits.
    pub(crate) fn randomizer_of_sum(
        pp: &PublicParam,
        root: &Digest,
        e: LeafIndex,
        message: &Message,
        sum: usize,
    ) -> (Randomizer, [u8; V]) {
        let trials = (0..).map(|c| randomizer_plus(&[0; RANDOMIZER_LEN], c));
        let mut trials = trials.map(|r| (r, digits(&message_digest(&r, pp, root, e, message))));
        trials
            .find(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum)
            .unwrap()
    }

    /// The trials of `message`'s digest under key `e` of [`least_trial_key`] that are codewords, from the least one to
    /// the end of its batch.
    fn admissible_in_first_batch(message: &Message) -> (u64, Vec<u64>) {
        let (seed, pp, root, e) = least_trial_key();
        let base = first_randomizer(&pp, &seed, e, message);
        let admissible =
            |c: &u64| codeword(&message_digest(&randomizer_plus(&base, *c), &pp, &root, e, message)).is_some();
        let least = least_trial(&digest_input(&[0; RANDOMIZER_LEN], &pp, &root, e, message), &base).unwrap();
        let batch_end = (least / GRIND_BATCH as u64 + 1) * GRIND_BATCH as u64;
        (least, (least..batch_end).filter(admissible).collect())
    }

    fn least_trial_key() -> (SchemeSeed, PublicParam, Digest, LeafIndex) {
        let seed = scheme_seed(&[7; 32]);
        (seed, public_param(&seed, &(0..=u32::MAX)), [0x5a; N], 5)
    }

    fn least_trial_message(k: u32) -> Message {
        let mut message = [0; MESSAGE_LEN];
        message[..4].copy_from_slice(&k.to_le_bytes());
        message
    }

    /// The signer takes the least admissible trial, for a message whose next admissible trial is in the same batch.
    #[test]
    fn sign_takes_the_least_trial() {
        const MESSAGE: u32 = LEAST_TRIAL_MESSAGE;
        let message = least_trial_message(MESSAGE);
        let (least, admissible) = admissible_in_first_batch(&message);
        assert!(
            admissible.len() >= 2 && admissible[0] == least,
            "two codewords in one batch"
        );
        let (seed, pp, root, e) = least_trial_key();
        let base = first_randomizer(&pp, &seed, e, &message);
        assert_eq!(
            wots_sign(&pp, &root, &seed, e, &message).unwrap().0,
            randomizer_plus(&base, least)
        );
        // No trial below the least is admissible.
        let admissible =
            |c: u64| codeword(&message_digest(&randomizer_plus(&base, c), &pp, &root, e, &message)).is_some();
        assert!(!(0..least).any(admissible));
    }

    /// The fixture of [`sign_takes_the_least_trial`].
    const LEAST_TRIAL_MESSAGE: u32 = 1363;

    /// Finds [`LEAST_TRIAL_MESSAGE`]. Run once with `--ignored --nocapture`.
    #[test]
    #[ignore]
    fn find_least_trial_message() {
        let k = (0..)
            .find(|&k| admissible_in_first_batch(&least_trial_message(k)).1.len() >= 2)
            .unwrap();
        println!("LEAST_TRIAL_MESSAGE = {k}");
    }

    /// A trial's randomizer carries across its 128-bit word and wraps at `2^144`.
    #[test]
    fn randomizer_plus_carries() {
        let mut base = [0xff; RANDOMIZER_LEN];
        assert_eq!(randomizer_plus(&base, 2), core::array::from_fn(|k| u8::from(k == 0)));
        base[16..].copy_from_slice(&[7, 0]);
        assert_eq!(
            randomizer_plus(&base, 1),
            core::array::from_fn(|k| if k == 16 { 8 } else { 0 })
        );
    }

    /// Batched leaves equal the one-key computation: from a first key that is not aligned, for counts that are not a
    /// whole number of lanes, and up to the last key index.
    #[test]
    fn batched_leaves_match_one_key() {
        let seed = scheme_seed(&[7; 32]);
        let pp = public_param(&seed, &(0..=u32::MAX));
        for (first, n) in [(3, 1), (0x1_0005, 18), (u32::MAX - 4, 5)] {
            let leaves = wots_public_leaves(&pp, &seed, first, n);
            assert_eq!(leaves.len(), n);
            for (e, leaf) in (0..n).map(|k| first + k as u32).zip(&leaves) {
                assert_eq!(*leaf, one_key_leaf(&pp, &seed, e), "key {e}");
            }
        }
    }
}
