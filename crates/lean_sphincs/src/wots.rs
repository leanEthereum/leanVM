//! The one-time signature: `v` hash chains of `2^w - 1` steps, and the
//! target-sum code that replaces the Winternitz checksum (WOTS+C), hashed as
//! FIPS 205's WOTS+ is (§5).
//!
//! A codeword is `v` chunks summing to `T`. Two distinct words of equal sum
//! cannot be ordered componentwise, so revealing chain position `x_i` on every
//! chain gives a forger nothing: any other codeword needs a position below one
//! of the revealed ones, a preimage of a chain step. The price is that most
//! messages do not encode into the code at all, hence the counter the signer
//! searches for and the signature carries.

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

    /// The address of the key's tree, type `WOTS_HASH`.
    pub fn tree_adrs(&self) -> Adrs {
        Adrs::new(self.layer as u32, self.tree)
    }

    /// The key's address of type `t`: its tree's, with its leaf as the key pair.
    pub fn adrs(&self, t: u32) -> Adrs {
        self.tree_adrs().with_type(t).with_key_pair(self.leaf)
    }
}

/// The starts of the chains of consecutive one-time keys.
#[cfg(feature = "std")]
fn wots_secrets(sk: &ExpandedKey, key: &OtsKey, out: &mut [Digest]) {
    let base = key.tree_adrs().with_type(WOTS_PRF);
    let seed: [Digest; 2] = *sk.sk_seed.as_chunks::<N>().0.as_array().unwrap();
    let inputs = (0..out.len()).map(|k| {
        let adrs = base.with_key_pair(key.leaf + (k / V) as u32).with_chain((k % V) as u32);
        (adrs, seed)
    });
    th_short_many(&sk.pk_seed, base, inputs, out);
}

/// `chain`: `steps` steps of chain `i` from position `start`; a step's hash
/// address is the position it leaves.
fn chain(pk_seed: &PkSeed, key: &OtsKey, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    let adrs = key.adrs(WOTS_HASH).with_chain(i as u32);
    (start..start + steps).fold(value, |current, from| {
        th(pk_seed, &adrs.with_hash(from as u32), &current)
    })
}

/// The Merkle leaf of a one-time key, its public key: `T_v` over its chain ends.
fn wots_leaf_hash(pk_seed: &PkSeed, key: &OtsKey, ends: &[Digest; V]) -> Digest {
    th_digests(pk_seed, &key.adrs(WOTS_PK), ends)
}

/// The hash of `Enc(K, M, c)` before its counter: `PK.seed | ADRS_enc(K) | M`.
fn encoder(pk_seed: &PkSeed, key: &OtsKey, message: &Digest) -> keccak256::Hasher {
    let mut hasher = hasher(pk_seed, &key.adrs(WOTS_ENC));
    hasher.update(message);
    hasher
}

/// `Enc(K, M, c)`: `Trunc_n(H(PK.seed | ADRS_enc(K) | M | BE_32(c)))` as a codeword,
/// or `None` if this counter's digest is not one.
fn encode(encoder: &keccak256::Hasher, c: u32) -> Option<[u8; V]> {
    codeword(&keccak256::truncate(
        encoder.clone().update(&c.to_be_bytes()).finalize(),
    ))
}

/// `base_2b(D, w, v)` (FIPS 205 Algorithm 4): the digest as `v` chunks of `w` bits,
/// most significant first; a codeword if they sum to `T`.
fn codeword(digest: &Digest) -> Option<[u8; V]> {
    let d = u128::from_be_bytes(*digest);
    is_codeword(d).then(|| core::array::from_fn(|i| ((d >> (W * (V - 1 - i))) & (CHAIN_LEN as u128 - 1)) as u8))
}

/// Each two-bit digit contributes its low bit and twice its high bit.
/// Count those bits across the digest before extracting the digits.
fn is_codeword(d: u128) -> bool {
    const _: () = assert!(W == 2);
    const LOW: u128 = u128::MAX / 3;
    (d & LOW).count_ones() + 2 * (d & !LOW).count_ones() == TARGET_SUM as u32
}

#[cfg(feature = "std")]
fn least_counter(pk_seed: &PkSeed, key: &OtsKey, message: &Digest) -> Option<(u32, [u8; V])> {
    const COUNTER_OFFSET: usize = PREFIX_LEN + N;
    const BATCH: usize = 64;
    const _: () = assert!(COUNTER_OFFSET.is_multiple_of(8) && COUNTER_OFFSET + COUNTER_LEN < keccak256::RATE);
    let mut image = [0; COUNTER_OFFSET + COUNTER_LEN];
    image[..N].copy_from_slice(pk_seed);
    image[N..PREFIX_LEN].copy_from_slice(key.adrs(WOTS_ENC).as_bytes());
    image[PREFIX_LEN..COUNTER_OFFSET].copy_from_slice(message);
    let template = keccak256::final_state(&image);
    let (mut counters, mut digests) = ([0; BATCH], [0; BATCH]);
    for first in (0..MAX_ENCODING_ATTEMPTS).step_by(BATCH) {
        let n = (MAX_ENCODING_ATTEMPTS - first).min(BATCH as u64) as usize;
        for (c, word) in (first..).zip(&mut counters[..n]) {
            // The encoding stores the counter big-endian inside a little-endian Keccak lane.
            *word = u128::from((c as u32).swap_bytes());
        }
        keccak256::digest_halves_from(&template, COUNTER_OFFSET / 8, &counters[..n], &mut digests[..n]);
        if let Some((offset, digits)) = digests[..n]
            .iter()
            .enumerate()
            .find_map(|(i, d)| codeword(&d.to_le_bytes()).map(|digits| (i, digits)))
        {
            return Some(((first + offset as u64) as u32, digits));
        }
    }
    None
}

/// `Wots.sign` in the leanSPHINCS specification, `sec:ots`.
/// The least valid counter gives the same chain positions each time a key signs a message.
/// A different valid counter can reveal lower positions on some of the same chains.
#[cfg(feature = "std")]
pub(crate) fn wots_sign(sk: &ExpandedKey, key: &OtsKey, message: &Digest) -> Option<(u32, [Digest; V])> {
    let (c, x) = least_counter(&sk.pk_seed, key, message)?;
    let mut signature = [[0; N]; V];
    wots_secrets(sk, key, &mut signature);
    let mut indices = [0; V];
    let mut out = [[0; N]; V];
    for step in 0..CHAIN_LEN - 1 {
        // Collect the chains that still need this step. The signature keeps chain order.
        let adrs = key.adrs(WOTS_HASH).with_hash(step as u32);
        let mut n = 0;
        for (i, &digit) in x.iter().enumerate() {
            if usize::from(digit) > step {
                indices[n] = i;
                n += 1;
            }
        }
        let inputs = indices[..n]
            .iter()
            .map(|&i| (adrs.with_chain(i as u32), [signature[i]]));
        th_short_many(&sk.pk_seed, adrs, inputs, &mut out[..n]);
        for (&i, &value) in indices[..n].iter().zip(&out) {
            signature[i] = value;
        }
    }
    Some((c, signature))
}

/// `Wots.leaf`: the leaf a claimed signature recovers, and the codeword it opens
/// at, or `None` if its counter is not admissible for the message.
pub fn wots_leaf(
    pk_seed: &PkSeed,
    key: &OtsKey,
    message: &Digest,
    c: u32,
    signature: &[Digest; V],
) -> Option<([u8; V], Digest)> {
    let x = encode(&encoder(pk_seed, key, message), c)?;
    let ends = core::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pk_seed, key, i, start, CHAIN_LEN - 1 - start, signature[i])
    });
    Some((x, wots_leaf_hash(pk_seed, key, &ends)))
}

/// A tree's WOTS public leaves. Advance all chains together to fill batches before hashing the endpoints of each key.
#[cfg(feature = "std")]
pub(crate) fn wots_public_leaves(sk: &ExpandedKey, key: &OtsKey, n: usize) -> Vec<Digest> {
    let mut values = vec![[0; N]; n * V];
    wots_secrets(sk, key, &mut values);
    let mut next = vec![[0; N]; values.len()];
    for step in 0..CHAIN_LEN - 1 {
        let base = key.tree_adrs().with_type(WOTS_HASH).with_hash(step as u32);
        let inputs = values.iter().enumerate().map(|(k, &value)| {
            let adrs = base.with_key_pair(key.leaf + (k / V) as u32).with_chain((k % V) as u32);
            (adrs, [value])
        });
        th_short_many(&sk.pk_seed, base, inputs, &mut next);
        core::mem::swap(&mut values, &mut next);
    }
    drop(next);

    const IMAGE_LEN: usize = PREFIX_LEN + V * N;
    const BATCH: usize = 64;
    let mut images = vec![[0; IMAGE_LEN]; BATCH];
    let mut digests = [[0; keccak256::OUT_LEN]; BATCH];
    let mut leaves = vec![[0; N]; n];
    let end_groups = values.as_chunks::<V>().0.chunks(BATCH);
    let base = key.tree_adrs().with_type(WOTS_PK);
    for (group, (ends, leaves)) in end_groups.zip(leaves.chunks_mut(BATCH)).enumerate() {
        for (i, (image, ends)) in images.iter_mut().zip(ends).enumerate() {
            let adrs = base.with_key_pair(key.leaf + (group * BATCH + i) as u32);
            image[..N].copy_from_slice(&sk.pk_seed);
            image[N..PREFIX_LEN].copy_from_slice(adrs.as_bytes());
            image[PREFIX_LEN..].copy_from_slice(ends.as_flattened());
        }
        let n = leaves.len();
        keccak256::hash_many(images[..n].as_flattened(), IMAGE_LEN, digests[..n].as_flattened_mut());
        for (leaf, &digest) in leaves.iter_mut().zip(&digests) {
            *leaf = keccak256::truncate(digest);
        }
    }
    leaves
}
