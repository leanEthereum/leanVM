//! The one-time signature, WOTS+C: `v` hash chains of `2^w - 1` steps, and a
//! target-sum code in place of the Winternitz checksum.
//!
//! The message digest is `Th(P, A, M | R)`, read as `v` digits of `w` bits, little
//! endian. It is a codeword when they sum to `T`. The signer grinds the randomizer
//! `R` until it is, one permutation a trial.

use keccak256::RATE;

use crate::*;

/// The starts of the `v` chains of key `e`: one hash of the seed per chain.
pub(crate) fn wots_secrets(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex) -> [Digest; V] {
    core::array::from_fn(|i| th(pp, &prf_tweak(i as u32, e), seed.as_bytes()))
}

/// `steps` steps of chain `i` from position `start`. A step's address carries the
/// position it leaves, and the chain index rides after the value, so the address is
/// the same for every chain of a key.
pub fn chain(pp: &PublicParam, e: LeafIndex, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start..start + steps).fold(value, |current, from| {
        let (tw, payload) = chain_input(e, i, from, current);
        th(pp, &tw, &payload)
    })
}

/// The address of secret hash `i` of key `e`.
fn prf_tweak(i: u32, e: LeafIndex) -> Tweak {
    tweak(TWEAK_PRF, i, e)
}

/// The hash input of the step of chain `i` of key `e` leaving position `from`: the
/// 32-byte zero-padded value followed by `LE_128(i)`.
fn chain_input(e: LeafIndex, i: usize, from: usize, value: Digest) -> (Tweak, [u8; PADDED_LEN + 16]) {
    let tw = tweak(TWEAK_CHAIN, 0, e).step(from);
    let mut payload = [0u8; PADDED_LEN + 16];
    payload[..N].copy_from_slice(&value);
    payload[PADDED_LEN..].copy_from_slice(&(i as u128).to_le_bytes());
    (tw, payload)
}

/// The address of key `e`'s leaf.
fn leaf_tweak(e: LeafIndex) -> Tweak {
    tweak(TWEAK_LEAF, 0, e)
}

/// The Merkle leaf of a one-time key: `Th` over its `v` chain ends.
pub(crate) fn wots_leaf_hash(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &leaf_tweak(e), ends)
}

/// The digest key `e` signs: `Th(P, A, M | pad32(R))`.
pub fn message_digest(pp: &PublicParam, e: LeafIndex, randomizer: &Randomizer, message: &Message) -> Digest {
    keccak256::truncate(
        hasher(pp, &tweak(TWEAK_MSG, 0, e))
            .update(message)
            .update(&pad32(randomizer))
            .finalize(),
    )
}

/// The digest's `v` digits, if it is a codeword.
pub fn codeword(digest: &Digest) -> Option<[u8; V]> {
    is_codeword(digest).then(|| digits(digest))
}

/// The digest's `v` digits, codeword or not.
pub fn digits(digest: &Digest) -> [u8; V] {
    core::array::from_fn(|i| (digest[i / 4] >> (W * (i % 4))) & (CHAIN_LEN as u8 - 1))
}

/// Whether the 160-bit digest `d`, little endian, is a codeword: a two-bit digit being
/// its low bit plus twice its high bit, its digits sum to `T`.
fn is_codeword(d: &Digest) -> bool {
    const _: () = assert!(W == 2 && N == 20 && W * V == 8 * N);
    const LOW128: u128 = u128::MAX / 3;
    const LOW32: u32 = u32::MAX / 3;
    let lo = u128::from_le_bytes(d[..16].try_into().unwrap());
    let hi = u32::from_le_bytes(d[16..].try_into().unwrap());
    let sum = (lo & LOW128).count_ones()
        + 2 * (lo & !LOW128).count_ones()
        + (hi & LOW32).count_ones()
        + 2 * (hi & !LOW32).count_ones();
    sum == TARGET_SUM as u32
}

/// `(LE^-1(base) + c) mod 2^160`, little endian.
fn add_trial(base: &Randomizer, c: u64) -> Randomizer {
    let lo = u128::from_le_bytes(base[..16].try_into().unwrap());
    let hi = u32::from_le_bytes(base[16..].try_into().unwrap());
    let (lo, carry) = lo.overflowing_add(u128::from(c));
    let hi = hi.wrapping_add(u32::from(carry));
    let mut out = [0u8; RANDOMIZER_LEN];
    out[..16].copy_from_slice(&lo.to_le_bytes());
    out[16..].copy_from_slice(&hi.to_le_bytes());
    out
}

/// Trials hashed at once.
const GRIND_BATCH: usize = 64;

/// The least `c` below `MAX_RANDOMIZER_TRIALS` whose randomizer `base + c`, zero-padded
/// to 32 bytes at the end of `input`, makes its digest a codeword: the least, which keeps
/// one key to one codeword. Those bytes are zero in `input` and lie in its last block, so
/// the blocks before are absorbed once and a trial costs one permutation.
fn least_trial(input: &[u8], base: &Randomizer) -> Option<u64> {
    let at = input.len() - PADDED_LEN;
    assert!(at.is_multiple_of(8) && at / RATE == input.len() / RATE);
    let template = keccak256::final_state(input);
    let (mut values, mut digests) = ([[0u8; RANDOMIZER_LEN]; GRIND_BATCH], [[0u8; N]; GRIND_BATCH]);
    (0..MAX_RANDOMIZER_TRIALS).step_by(GRIND_BATCH).find_map(|first| {
        let n = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
        for (c, value) in (first..).zip(&mut values[..n]) {
            *value = add_trial(base, c);
        }
        keccak256::digest_160_from(&template, at % RATE / 8, &values[..n], &mut digests[..n]);
        digests[..n].iter().position(is_codeword).map(|hit| first + hit as u64)
    })
}

/// `R_0`, the first randomizer key `e` tries for `message`: a hash of the seed and the message.
#[cfg(feature = "std")]
fn first_randomizer(pp: &PublicParam, seed: &SchemeSeed, e: LeafIndex, message: &Message) -> Randomizer {
    let mut hasher = hasher(pp, &tweak(TWEAK_RANDOMIZER, 0, e));
    hasher.update(seed.as_bytes()).update(message);
    keccak256::truncate(hasher.finalize())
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
    let pp32 = pad32(pp);
    let address = address(&tweak(TWEAK_MSG, 0, e));
    let input = [pp32.as_slice(), &address, message, &[0; PADDED_LEN]].concat();
    let randomizer = add_trial(&base, least_trial(&input, &base)?);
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
        let steps = running.iter().map(|&i| chain_input(e, i, from, ends[i]));
        for (&i, end) in running.iter().zip(th_bytes_many(pp, steps)) {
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
    let seed = *seed.as_bytes();
    let prf = (0..n * V).map(|k| (prf_tweak((k % V) as u32, first + (k / V) as u32), seed));
    // Chain `i` of the `k`th key at `k * V + i`.
    let mut values: Vec<Digest> = th_bytes_many(pp, prf);
    for from in 0..CHAIN_LEN - 1 {
        let steps = values.iter().enumerate();
        let steps = steps.map(|(k, &value)| chain_input(first + (k / V) as u32, k % V, from, value));
        values = th_bytes_many(pp, steps);
    }
    let ends = values.as_chunks::<V>().0.iter().enumerate();
    th_digests_many(pp, ends.map(|(k, &ends)| (leaf_tweak(first + k as u32), ends)))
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
        let zero = [0u8; RANDOMIZER_LEN];
        let trials = (0u64..).map(|c| add_trial(&zero, c));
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
        message[..4].copy_from_slice(&284u32.to_le_bytes());
        let base = first_randomizer(&pp, &seed, e, &message);
        let randomizer = |c: u64| add_trial(&base, c);
        let admissible = |c: &u64| codeword(&message_digest(&pp, e, &randomizer(*c), &message)).is_some();
        let least = (0..).find(admissible).unwrap();
        let batch_end = (least / GRIND_BATCH as u64 + 1) * GRIND_BATCH as u64;
        assert!(
            (least + 1..batch_end).any(|c| admissible(&c)),
            "two codewords in one batch"
        );
        assert_eq!(wots_sign(&pp, &seed, e, &message).unwrap().0, randomizer(least));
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
