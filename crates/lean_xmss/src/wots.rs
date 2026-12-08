//! The one-time signature, WOTS+C: `v` hash chains of `2^w - 1` steps, and a
//! target-sum code in place of the Winternitz checksum.
//!
//! The message digest is `Th(P, A, slot(R) | M)`, read as `v` digits of `w` bits, little
//! endian. It is a codeword when they sum to `T`. The signer grinds the randomizer
//! `R` until it is, one permutation a trial.

use keccak256::{RATE, VALUE_LANES};

use crate::*;

/// The starts of the `v` chains of key `e`, one hash of the seed each.
pub(crate) fn wots_secrets(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex) -> [Digest; V] {
    core::array::from_fn(|i| th(pp, &prf_tweak(e, i), seed.as_bytes()))
}

/// `steps` steps of chain `i` from position `start`. A step's address carries the
/// chain and the position it leaves.
pub fn chain(pp: &PublicParam, e: LeafIndex, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start..start + steps).fold(value, |current, from| th(pp, &chain_tweak(e, i, from), &slot(&current)))
}

/// The address of chain `i`'s secret of key `e`.
fn prf_tweak(e: LeafIndex, i: usize) -> Tweak {
    tweak(TWEAK_PRF, i as u32, e)
}

/// The address of the step of chain `i` of key `e` leaving position `from`.
fn chain_tweak(e: LeafIndex, i: usize, from: usize) -> Tweak {
    tweak(TWEAK_CHAIN, i as u32, e).step(from)
}

/// The address of key `e`'s leaf.
fn leaf_tweak(e: LeafIndex) -> Tweak {
    tweak(TWEAK_LEAF, 0, e)
}

/// The Merkle leaf of a one-time key: `Th` over its `v` chain ends, each in its slot.
pub(crate) fn wots_leaf_hash(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &leaf_tweak(e), ends)
}

/// The digest key `e` signs: `Th(P, A, slot(R) | M)`.
pub fn message_digest(pp: &PublicParam, e: LeafIndex, randomizer: &Randomizer, message: &Message) -> Digest {
    keccak256::truncate(
        hasher(pp, &tweak(TWEAK_MSG, 0, e))
            .update(&slot(randomizer))
            .update(message)
            .finalize(),
    )
}

/// Where the randomizer sits in the message digest's input: after `P | A`.
const RANDOMIZER_AT: usize = PUBLIC_PARAM_LEN + ADDRESS_LEN;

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
pub fn codeword(digest: &Digest) -> Option<[u8; V]> {
    is_codeword(&lanes_at(0, digest)).then(|| digits(digest))
}

/// The [`VALUE_LANES`] little-endian lanes that hold `bytes` from byte `shift` on, and zeros elsewhere.
fn lanes_at(shift: usize, bytes: &[u8]) -> [u64; VALUE_LANES] {
    let mut out = [0; 8 * VALUE_LANES];
    out[shift..shift + bytes.len()].copy_from_slice(bytes);
    core::array::from_fn(|j| u64::from_le_bytes(*out[8 * j..].first_chunk().unwrap()))
}

/// The digest's `v` digits, codeword or not: digit `i` is bits `w i` to `w i + w - 1`.
pub fn digits(digest: &Digest) -> [u8; V] {
    core::array::from_fn(|i| (digest[W * i / 8] >> (W * i % 8)) & (CHAIN_LEN as u8 - 1))
}

/// Whether the digest held by the first bytes of `lanes`, little endian, is a codeword: a two-bit digit being its
/// low bit plus twice its high bit, its digits sum to `T`. The bits of `lanes` past the digest do not count.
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

/// The least `c` below `MAX_RANDOMIZER_TRIALS` whose randomizer `base + c`, as the [`RANDOMIZER_LEN`] bytes of
/// `input` from `RANDOMIZER_AT` on, makes its digest a codeword: the least, which keeps one key to one codeword. Those
/// bytes are zero in `input` and lie in [`VALUE_LANES`] lanes of its last block, so the blocks before are absorbed
/// once and a trial costs one permutation.
fn least_trial(input: &[u8], base: &Randomizer) -> Option<u64> {
    let (lane, shift) = (RANDOMIZER_AT % RATE / 8, RANDOMIZER_AT % 8);
    assert!(shift + RANDOMIZER_LEN <= 8 * VALUE_LANES && RANDOMIZER_AT / RATE == input.len() / RATE);
    let template = keccak256::final_state(input);
    let (mut values, mut digests) = ([[0; VALUE_LANES]; GRIND_BATCH], [[0; VALUE_LANES]; GRIND_BATCH]);
    (0..MAX_RANDOMIZER_TRIALS).step_by(GRIND_BATCH).find_map(|first| {
        let n = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
        for (c, value) in (first..).zip(&mut values[..n]) {
            *value = lanes_at(shift, &randomizer_plus(base, c));
        }
        keccak256::digest_lanes_from(&template, lane, &values[..n], &mut digests[..n]);
        digests[..n].iter().position(is_codeword).map(|hit| first + hit as u64)
    })
}

/// `R_0`, the first randomizer key `e` tries for `message`: a hash of the seed and the message.
#[cfg(feature = "std")]
fn first_randomizer(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex, message: &Message) -> Randomizer {
    let mut hasher = hasher(pp, &tweak(TWEAK_RANDOMIZER, 0, e));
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
    seed: &SchemeSeed,
    e: LeafIndex,
    message: &Message,
) -> Option<(Randomizer, [Digest; V])> {
    let base = first_randomizer(pp, seed, e, message);
    let address = address(&tweak(TWEAK_MSG, 0, e));
    let input = [pp.as_slice(), &address, &[0; SLOT_LEN], message].concat();
    let randomizer = randomizer_plus(&base, least_trial(&input, &base)?);
    let x = codeword(&message_digest(pp, e, &randomizer, message))?;
    Some((randomizer, wots_open(pp, seed, e, &x)))
}

/// `Ots.leaf`: the leaf a claimed signature recovers, or `None` if the digest is not a
/// codeword.
pub fn wots_leaf(
    pp: &PublicParam,
    e: LeafIndex,
    message: &Message,
    randomizer: &Randomizer,
    values: &[Digest; V],
) -> Option<Digest> {
    let x = codeword(&message_digest(pp, e, randomizer, message))?;
    Some(wots_leaf_hash(pp, e, &chain_ends(pp, e, &x, values)))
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
        let steps = running.iter().map(|&i| (chain_tweak(e, i, from), [ends[i]]));
        for (&i, end) in running.iter().zip(th_many_digests(pp, steps)) {
            ends[i] = end;
        }
    }
    ends
}

/// The leaves of the `n` keys from `first` on, from the seed: what key generation and a
/// signature's path spend their hashes on. As [`wots_secrets`], [`chain`] and
/// [`wots_leaf_hash`] compute them, each stage one batch over every key: the secrets,
/// each chain step, then the leaves.
#[cfg(feature = "std")]
pub(crate) fn wots_public_leaves(pp: &PublicParam, seed: &SchemeSeed, first: LeafIndex, n: usize) -> Vec<Digest> {
    let key = |k: usize| first + (k / V) as u32;
    // Chain `i` of the `k`th key at `k * V + i`.
    let prf = (0..n * V).map(|k| (prf_tweak(key(k), k % V), [*seed.as_bytes()]));
    let mut values = th_many(pp, prf);
    for from in 0..CHAIN_LEN - 1 {
        let steps = values.iter().enumerate();
        values = th_many_digests(pp, steps.map(|(k, &value)| (chain_tweak(key(k), k % V, from), [value])));
    }
    let ends = values.as_chunks::<V>().0.iter().enumerate();
    th_many_digests(pp, ends.map(|(k, &ends)| (leaf_tweak(first + k as u32), ends)))
}

#[cfg(all(test, feature = "std"))]
pub(crate) mod tests {
    use super::*;

    /// The leaf of key `e`, one hash input at a time.
    pub(crate) fn one_key_leaf(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex) -> Digest {
        let secrets = wots_secrets(pp, seed, e);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0, CHAIN_LEN - 1, secrets[i]));
        wots_leaf_hash(pp, e, &ends)
    }

    /// The first randomizer, counting up from zero, under which the digits of key `e`'s digest of `message` sum to
    /// `sum`, and those digits.
    pub(crate) fn randomizer_of_sum(
        pp: &PublicParam,
        e: LeafIndex,
        message: &Message,
        sum: usize,
    ) -> (Randomizer, [u8; V]) {
        let trials = (0..).map(|c| randomizer_plus(&[0; RANDOMIZER_LEN], c));
        let mut trials = trials.map(|r| (r, digits(&message_digest(pp, e, &r, message))));
        trials
            .find(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum)
            .unwrap()
    }

    /// The signer takes the least admissible trial, for a message whose next admissible trial is in the same batch.
    #[test]
    fn sign_takes_the_least_trial() {
        let seed = scheme_seed(&[7; 32]);
        let pp = public_param(&seed, &(0..=u32::MAX));
        let (e, mut message) = (5, [0; MESSAGE_LEN]);
        message[..4].copy_from_slice(&414u32.to_le_bytes());
        let base = first_randomizer(&pp, &seed, e, &message);
        let randomizer = |c: u64| randomizer_plus(&base, c);
        let admissible = |c: &u64| codeword(&message_digest(&pp, e, &randomizer(*c), &message)).is_some();
        let least = (0..).find(admissible).unwrap();
        let batch_end = (least / GRIND_BATCH as u64 + 1) * GRIND_BATCH as u64;
        assert!(
            (least + 1..batch_end).any(|c| admissible(&c)),
            "two codewords in one batch"
        );
        assert_eq!(wots_sign(&pp, &seed, e, &message).unwrap().0, randomizer(least));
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
