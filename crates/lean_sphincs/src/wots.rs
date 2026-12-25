//! The one-time signature: `v` hash chains of `w - 1` steps, and the target-sum code that replaces the Winternitz
//! checksum (WOTS+C), hashed as FIPS 205's WOTS+ is (§5).
//!
//! A codeword is `v` digits summing to `T`. Two distinct words of equal sum cannot be ordered componentwise, so
//! revealing chain position `x_i` on every chain gives a forger nothing: any other codeword needs a position below one
//! of the revealed ones, a preimage of a chain step. The price is that most messages do not encode into the code at
//! all, hence the counter the signer searches for and the signature carries.

use crate::*;

/// A one-time key of the hypertree: its layer, counted from the bottom, its tree
/// on that layer, and its leaf in that tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OtsKey {
    pub layer: usize,
    pub tree: u64,
    pub leaf: u32,
}

impl OtsKey {
    /// The key of `layer` on the way from bottom leaf `idx` up: the bits below
    /// the layer dropped, the rest split into a tree and a leaf.
    pub fn of_index(layer: usize, idx: u64) -> Self {
        let height = LAYER_HEIGHTS[layer];
        let e = idx >> LAYER_HEIGHTS[..layer].iter().sum::<usize>();
        Self {
            layer,
            tree: e >> height,
            leaf: (e & ((1 << height) - 1)) as u32,
        }
    }

    /// `ADRSc(layer, tree, typ, leaf, word2, word3)`.
    pub fn adrs(&self, typ: u8, word2: u32, word3: u32) -> Adrs {
        adrs(self.layer, self.tree, typ, self.leaf, word2, word3)
    }
}

/// The starts of the `v` chains of a one-time key, into `out`: SHAKE256 of `P | ADRSc(layer, tree, WOTS_PRF, leaf) |
/// SK.seed`, read to `v n` bytes. Into the caller's buffer, which the caller wipes: an array returned by value can
/// leave a second copy on the stack.
fn wots_secrets(sk: &ExpandedKey, key: &OtsKey, out: &mut [Digest; V]) {
    secrets(&sk.pk_seed, &sk.sk_seed, &key.adrs(ADRS_WOTS_PRF, 0, 0), out);
}

/// One step of chain `i`, from position `j` to `j + 1`: `Th(P, ADRSc(layer, tree, CHAIN, leaf, i, j), value)`.
pub fn chain_step(pk_seed: &PkSeed, key: &OtsKey, i: usize, j: usize, value: &Digest) -> Digest {
    th(pk_seed, &key.adrs(ADRS_CHAIN, i as u32, j as u32), value)
}

/// `steps` steps of chain `i` from position `start`.
pub fn chain(pk_seed: &PkSeed, key: &OtsKey, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start..start + steps).fold(value, |current, j| chain_step(pk_seed, key, i, j, &current))
}

/// The one-time public key, the Merkle leaf: `Th(P, ADRSc(layer, tree, WOTS_PK, leaf), e_0 | ... | e_{v-1})`.
pub fn wots_pk(pk_seed: &PkSeed, key: &OtsKey, ends: &[Digest; V]) -> Digest {
    th_digests(pk_seed, &key.adrs(ADRS_WOTS_PK, 0, 0), ends)
}

/// Bytes of the encoding's input `P | ADRSc(layer, tree, ENCODING, leaf) | M | counter`.
pub const ENCODING_INPUT_LEN: usize = PREFIX_LEN + N + COUNTER_LEN;
const _: () = assert!(ENCODING_INPUT_LEN == 66);

/// The encoding's input, the counter big endian.
pub fn encoding_input(pk_seed: &PkSeed, key: &OtsKey, message: &Digest, counter: u32) -> [u8; ENCODING_INPUT_LEN] {
    let mut out = [0; ENCODING_INPUT_LEN];
    out[..N].copy_from_slice(pk_seed);
    out[N..PREFIX_LEN].copy_from_slice(&key.adrs(ADRS_ENCODING, 0, 0));
    out[PREFIX_LEN..PREFIX_LEN + N].copy_from_slice(message);
    out[PREFIX_LEN + N..].copy_from_slice(&counter.to_be_bytes());
    out
}

/// The encoding, `Keccak-256` of [`encoding_input`], all 32 bytes.
pub fn encoding(pk_seed: &PkSeed, key: &OtsKey, message: &Digest, counter: u32) -> keccak256::Hash {
    keccak256::hash(&encoding_input(pk_seed, key, message, counter))
}

/// The `v` digits of the first `n` bytes, codeword or not, most significant first: digit `2 b + k` is
/// `(byte_b >> (4 - 4 k)) & 15`.
pub fn digits(encoding: &keccak256::Hash) -> [u8; V] {
    const _: () = assert!(W == 4 && 2 * N == V);
    core::array::from_fn(|i| (encoding[i / 2] >> (4 - 4 * (i % 2))) & 15)
}

/// The digits, if they sum to `T`.
pub fn codeword(encoding: &keccak256::Hash) -> Option<[u8; V]> {
    let x = digits(encoding);
    (x.iter().map(|&d| usize::from(d)).sum::<usize>() == TARGET_SUM).then_some(x)
}

/// Counters hashed at once.
#[cfg(feature = "std")]
const SEARCH_BATCH: usize = 64;
#[cfg(feature = "std")]
const _: () = assert!(MAX_ATTEMPTS.is_multiple_of(SEARCH_BATCH as u64));

/// `Wots.sign`: the LEAST admissible counter, and the chain value each digit opens. Deterministic in its inputs, which
/// is what keeps one key to one codeword per message: a resumed or randomized search would leak two incomparable
/// codewords.
#[cfg(feature = "std")]
pub(crate) fn wots_sign(sk: &ExpandedKey, key: &OtsKey, message: &Digest) -> Option<(u32, [Digest; V])> {
    let pk_seed = &sk.pk_seed;
    let mut inputs = [encoding_input(pk_seed, key, message, 0); SEARCH_BATCH];
    let mut encodings = [[0; keccak256::OUT_LEN]; SEARCH_BATCH];
    let (c, x) = (0..MAX_ATTEMPTS).step_by(SEARCH_BATCH).find_map(|first| {
        for (c, input) in (first..).zip(&mut inputs) {
            input[PREFIX_LEN + N..].copy_from_slice(&(c as u32).to_be_bytes());
        }
        keccak256::hash_many(inputs.as_flattened(), ENCODING_INPUT_LEN, encodings.as_flattened_mut());
        (first..)
            .zip(&encodings)
            .find_map(|(c, e)| Some((c as u32, codeword(e)?)))
    })?;
    Some((c, wots_open(sk, key, &x)))
}

/// `Wots.leaf`: the one-time public key a claimed signature recovers, and the codeword it opens at, or `None` if its
/// counter is not admissible for the message.
pub fn wots_leaf(
    pk_seed: &PkSeed,
    key: &OtsKey,
    message: &Digest,
    c: u32,
    signature: &[Digest; V],
) -> Option<([u8; V], Digest)> {
    let x = codeword(&encoding(pk_seed, key, message, c))?;
    Some((x, wots_pk(pk_seed, key, &chain_ends(pk_seed, key, &x, signature))))
}

/// Each chain's end, from the value at its digit's position.
pub(crate) fn chain_ends(pk_seed: &PkSeed, key: &OtsKey, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    core::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pk_seed, key, i, start, CHAIN_LEN - 1 - start, values[i])
    })
}

/// `wots_pkGen` of the keys at `leaves` of `key`'s tree, what building a tree spends its hashes on. Each key's calls
/// are the specification's, in its order: its secrets, its chains one after the other, its public key. The keys'
/// chains are walked in lockstep, the same step of every chain at once, and their public keys hashed together: calls
/// of different keys or chains do not depend on each other.
#[cfg(feature = "std")]
pub(crate) fn wots_public_leaves(sk: &ExpandedKey, key: &OtsKey, leaves: core::ops::Range<u32>) -> Vec<Digest> {
    let keys: Vec<OtsKey> = leaves.map(|leaf| OtsKey { leaf, ..*key }).collect();
    let mut values: Vec<Digest> = Vec::with_capacity(keys.len() * V);
    let mut starts = [[0; N]; V];
    for key in &keys {
        wots_secrets(sk, key, &mut starts);
        values.extend_from_slice(&starts);
    }
    wipe(starts.as_flattened_mut());
    for j in 0..CHAIN_LEN - 1 {
        let steps = values.iter().enumerate().map(|(k, value)| {
            let key = &keys[k / V];
            (key.adrs(ADRS_CHAIN, (k % V) as u32, j as u32), value.as_slice())
        });
        let next = th_many(&sk.pk_seed, N, steps);
        wipe(values.as_flattened_mut());
        values = next;
    }
    let ends = keys.iter().zip(values.as_flattened().chunks(V * N));
    let leaves = th_many(
        &sk.pk_seed,
        V * N,
        ends.map(|(key, ends)| (key.adrs(ADRS_WOTS_PK, 0, 0), ends)),
    );
    wipe(values.as_flattened_mut());
    leaves
}

/// The value of each chain at its digit's position, for any digits: publish only a codeword's opening.
#[cfg(feature = "std")]
pub fn wots_open(sk: &ExpandedKey, key: &OtsKey, x: &[u8; V]) -> [Digest; V] {
    let mut secrets = [[0; N]; V];
    wots_secrets(sk, key, &mut secrets);
    let opened = core::array::from_fn(|i| chain(&sk.pk_seed, key, i, 0, x[i] as usize, secrets[i]));
    wipe(secrets.as_flattened_mut());
    opened
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// The signer takes the least admissible counter, for a message whose next admissible counter is in the same batch.
    #[test]
    fn sign_takes_the_least_counter() {
        let sk = ExpandedKey::new(&[7; 32]);
        let key = OtsKey {
            layer: 0,
            tree: 0,
            leaf: 0,
        };
        let message: Digest = core::array::from_fn(|k| if k == 0 { 10 } else { 5 });
        let trial = |c: u32| codeword(&encoding(&sk.pk_seed, &key, &message, c));
        let (least, opened) = wots_sign(&sk, &key, &message).unwrap();
        let x = trial(least).expect("the counter gives a codeword");
        assert_eq!(opened, wots_open(&sk, &key, &x));
        assert!((0..least).all(|c| trial(c).is_none()));
        let batch_end = (least / SEARCH_BATCH as u32 + 1) * SEARCH_BATCH as u32;
        assert!(
            (least + 1..batch_end).any(|c| trial(c).is_some()),
            "two codewords in one batch"
        );
    }
}
