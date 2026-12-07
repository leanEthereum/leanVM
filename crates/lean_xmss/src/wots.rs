//! The one-time signature, WOTS+C: `v` hash chains of `2^w - 1` steps, and a
//! target-sum code in place of the Winternitz checksum.
//!
//! The message digest of key `e` is `Trunc_n(Keccak-256(digest_input))`, read as `v` digits
//! of `w` bits, little endian. It is a codeword when they sum to `T`. The signer grinds the
//! randomizer `R` until it is, one permutation a trial.

use keccak256::RATE;

use crate::*;

/// The signed context.
pub const CONTEXT: [u8; 26] = *b"leanXMSS:n18:h32:w4v72T147";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = keccak256::frame(&CONTEXT);
/// Bytes of the cell-aligned message digest input: 6 cells plus `FRAME`, one Keccak block.
pub const DIGEST_INPUT_LEN: usize = 6 * 16 + FRAME.len();
const _: () = assert!(DIGEST_INPUT_LEN == 124 && DIGEST_INPUT_LEN < RATE);

/// The starts of the `v` chains of key `e`: SHAKE256 of `P | ADRSc(WOTS_PRF, e) | S`, read to `v n` bytes.
pub(crate) fn wots_secrets(pp: &PublicParam, seed: &SecretKey, e: LeafIndex) -> [Digest; V] {
    let mut out = [[0; N]; V];
    secrets(pp, seed, &secret_adrs(ADRS_WOTS_PRF, e, 0, 0), &mut out);
    out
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

/// The cell-aligned digest input of key `e`:
/// - bytes `0..16`: `R[0..16]`
/// - bytes `16..32`: `P[0..16]`
/// - bytes `32..48`: `root[0..16]`
/// - bytes `48..64`: `root[16..18] | P[16..18] | M[32..36] | R[16..18] | LE32(e) | 0^2`
/// - bytes `64..96`: `M[0..32]`
/// - bytes `96..124`: `FRAME`
pub fn digest_input(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0u8; DIGEST_INPUT_LEN];
    out[0..16].copy_from_slice(&randomizer[..16]);
    out[16..32].copy_from_slice(&pp[..16]);
    out[32..48].copy_from_slice(&root[..16]);
    out[48..50].copy_from_slice(&root[16..18]);
    out[50..52].copy_from_slice(&pp[16..18]);
    out[52..56].copy_from_slice(&message[32..36]);
    out[56..58].copy_from_slice(&randomizer[16..18]);
    out[58..62].copy_from_slice(&e.to_le_bytes());
    out[64..80].copy_from_slice(&message[0..16]);
    out[80..96].copy_from_slice(&message[16..32]);
    out[96..124].copy_from_slice(&FRAME);
    out
}

/// The digest key `e` signs: `Trunc_n(Keccak-256(digest_input))`.
pub fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> Digest {
    keccak256::truncate(keccak256::hash(&digest_input(randomizer, pp, root, e, message)))
}

/// The digest's `v` digits, if it is a codeword.
pub fn codeword(digest: &Digest) -> Option<[u8; V]> {
    is_codeword(digest).then(|| digits(digest))
}

/// The digest's `v` digits, codeword or not.
pub fn digits(digest: &Digest) -> [u8; V] {
    core::array::from_fn(|i| (digest[i / 4] >> (W * (i % 4))) & (CHAIN_LEN as u8 - 1))
}

/// Whether the 144-bit digest `d`, little endian, is a codeword: a two-bit digit being
/// its low bit plus twice its high bit, its digits sum to `T`.
fn is_codeword(d: &Digest) -> bool {
    const _: () = assert!(W == 2 && N == 18 && W * V == 8 * N);
    const LOW128: u128 = u128::MAX / 3;
    const LOW16: u16 = u16::MAX / 3;
    let lo = u128::from_le_bytes(d[..16].try_into().unwrap());
    let hi = u16::from_le_bytes(d[16..].try_into().unwrap());
    let sum = (lo & LOW128).count_ones()
        + 2 * (lo & !LOW128).count_ones()
        + (hi & LOW16).count_ones()
        + 2 * (hi & !LOW16).count_ones();
    sum == TARGET_SUM as u32
}

/// `(LE^-1(base) + c) mod 2^144`, little endian.
fn add_trial(base: &Randomizer, c: u64) -> Randomizer {
    let lo = u128::from_le_bytes(base[..16].try_into().unwrap());
    let hi = u16::from_le_bytes(base[16..].try_into().unwrap());
    let (lo, carry) = lo.overflowing_add(u128::from(c));
    let hi = hi.wrapping_add(u16::from(carry));
    let mut out = [0u8; RANDOMIZER_LEN];
    out[..16].copy_from_slice(&lo.to_le_bytes());
    out[16..].copy_from_slice(&hi.to_le_bytes());
    out
}

/// Trials hashed at once.
const GRIND_BATCH: usize = 64;

/// The least `c` below `MAX_RANDOMIZER_TRIALS` whose randomizer `base + c`, placed in lanes `0..2`
/// (low 16 bytes) and the low 16 bits of lane `7` (high 2 bytes) of `input`, makes its digest a
/// codeword. Those bytes are zero in `input`, which fits in one Keccak block, so a trial costs one
/// permutation.
fn least_trial(input: &[u8; DIGEST_INPUT_LEN], base: &Randomizer) -> Option<u64> {
    let template = keccak256::final_state(input);
    let (mut values, mut digests) = ([[0u8; RANDOMIZER_LEN]; GRIND_BATCH], [[0u8; N]; GRIND_BATCH]);
    (0..MAX_RANDOMIZER_TRIALS).step_by(GRIND_BATCH).find_map(|first| {
        let n = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
        for (c, value) in (first..).zip(&mut values[..n]) {
            *value = add_trial(base, c);
        }
        keccak256::digest_144_from(&template, 0, 7, &values[..n], &mut digests[..n]);
        digests[..n].iter().position(is_codeword).map(|hit| first + hit as u64)
    })
}

/// The value of each chain of key `e` at its digit's position.
#[cfg(feature = "std")]
pub(crate) fn wots_open(pp: &PublicParam, seed: &SecretKey, e: LeafIndex, x: &[u8; V]) -> [Digest; V] {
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
    sk_prf: &SkPrf,
    seed: &SecretKey,
    e: LeafIndex,
    message: &Message,
) -> Option<(Randomizer, [Digest; V])> {
    let base = first_randomizer(sk_prf, pp, e, message);
    let input = digest_input(&[0; RANDOMIZER_LEN], pp, root, e, message);
    let randomizer = add_trial(&base, least_trial(&input, &base)?);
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
pub(crate) fn wots_public_leaves(pp: &PublicParam, seed: &SecretKey, first: LeafIndex, n: usize) -> Vec<Digest> {
    // Chain `i` of the `k`th key at `k * V + i`.
    let mut values = Vec::with_capacity(n * V);
    for k in 0..n {
        values.extend_from_slice(&wots_secrets(pp, seed, first + k as u32));
    }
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
    pub(crate) fn one_key_leaf(pp: &PublicParam, seed: &SecretKey, e: LeafIndex) -> Digest {
        let secrets = wots_secrets(pp, seed, e);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0, CHAIN_LEN - 1, secrets[i]));
        wots_leaf_hash(pp, e, &ends)
    }

    /// The first randomizer, counting up from zero, under which the digits of key `e`'s digest of `message` sum to
    /// `sum`, and those digits.
    pub(crate) fn randomizer_of_sum(
        pp: &PublicParam,
        root: &Digest,
        e: LeafIndex,
        message: &Message,
        sum: usize,
    ) -> (Randomizer, [u8; V]) {
        let zero = [0u8; RANDOMIZER_LEN];
        let trials = (0u64..).map(|c| add_trial(&zero, c));
        let mut trials = trials.map(|r| (r, digits(&message_digest(&r, pp, root, e, message))));
        trials
            .find(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum)
            .unwrap()
    }

    /// The signer takes the least admissible trial, for a message whose next admissible trial is in the same batch.
    #[test]
    fn sign_takes_the_least_trial() {
        let seed = [7; SECRET_KEY_LEN];
        let (pp, sk_prf) = key_values(&seed, &(0..=u32::MAX));
        let root = [9; N];
        let (e, mut message) = (5, [0; MESSAGE_LEN]);
        message[..4].copy_from_slice(&4273u32.to_le_bytes());
        let base = first_randomizer(&sk_prf, &pp, e, &message);
        let randomizer = |c: u64| add_trial(&base, c);
        let admissible = |c: &u64| codeword(&message_digest(&randomizer(*c), &pp, &root, e, &message)).is_some();
        let least = (0..).find(admissible).unwrap();
        let batch_end = (least / GRIND_BATCH as u64 + 1) * GRIND_BATCH as u64;
        assert!(
            (least + 1..batch_end).any(|c| admissible(&c)),
            "two codewords in one batch"
        );
        assert_eq!(
            wots_sign(&pp, &root, &sk_prf, &seed, e, &message).unwrap().0,
            randomizer(least)
        );
    }

    /// Batched leaves equal the one-key computation: from a first key that is not aligned, for counts that are not a
    /// whole number of lanes, and up to the last key index.
    #[test]
    fn batched_leaves_match_one_key() {
        let seed = [7; SECRET_KEY_LEN];
        let (pp, _) = key_values(&seed, &(0..=u32::MAX));
        for (first, n) in [(3, 1), (0x1_0005, 18), (u32::MAX - 4, 5)] {
            let leaves = wots_public_leaves(&pp, &seed, first, n);
            assert_eq!(leaves.len(), n);
            for (e, leaf) in (0..n).map(|k| first + k as u32).zip(&leaves) {
                assert_eq!(*leaf, one_key_leaf(&pp, &seed, e), "key {e}");
            }
        }
    }
}
