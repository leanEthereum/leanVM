//! The address and the hash functions of FIPS 205, on Keccak-256.
//!
//! FIPS 205's SHAKE instances lay out `F`, `H`, `T_l` and `PRF` alike, as
//! `PK.seed | ADRS | M` truncated to `n` bytes, so here they are one function,
//! [`th`], `PRF` being [`th`] of `SK.seed`.

use keccak256::Hasher;

use crate::*;

pub type PkSeed = [u8; N];

/// FIPS 205's address: 32 bytes, eight big-endian words.
pub const ADRS_LEN: usize = 32;
/// The bytes before a payload: `PK.seed | ADRS`.
pub const PREFIX_LEN: usize = N + ADRS_LEN;

// Address types (FIPS 205 §4.2), and WOTS+C's encoding, which FIPS 205 has none of.
pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const TREE: u32 = 2;
pub const FORS_TREE: u32 = 3;
pub const FORS_ROOTS: u32 = 4;
pub const WOTS_PRF: u32 = 5;
pub const FORS_PRF: u32 = 6;
pub const WOTS_ENC: u32 = 7;

/// `ADRS`: the layer address (bytes 0..4), the tree address (4..16), the type
/// (16..20), then three words whose meaning the type gives: the key pair
/// address, the chain address or tree height, and the hash address or tree
/// index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Adrs([u8; ADRS_LEN]);

impl Adrs {
    /// The address of tree `tree` of hypertree layer `layer`, type `WOTS_HASH`.
    pub fn new(layer: u32, tree: u64) -> Self {
        let mut out = [0; ADRS_LEN];
        out[..4].copy_from_slice(&layer.to_be_bytes());
        out[8..16].copy_from_slice(&tree.to_be_bytes());
        Self(out)
    }

    fn word(mut self, at: usize, value: u32) -> Self {
        self.0[at..at + 4].copy_from_slice(&value.to_be_bytes());
        self
    }

    /// `setTypeAndClear`: type `t`, the last three words zero.
    pub fn with_type(mut self, t: u32) -> Self {
        self.0[20..].fill(0);
        self.word(16, t)
    }

    pub fn with_key_pair(self, i: u32) -> Self {
        self.word(20, i)
    }

    pub fn with_chain(self, i: u32) -> Self {
        self.word(24, i)
    }

    pub fn with_tree_height(self, z: u32) -> Self {
        self.word(24, z)
    }

    pub fn with_hash(self, j: u32) -> Self {
        self.word(28, j)
    }

    pub fn with_tree_index(self, j: u32) -> Self {
        self.word(28, j)
    }

    pub fn as_bytes(&self) -> &[u8; ADRS_LEN] {
        &self.0
    }
}

/// A hasher that has absorbed `PK.seed | ADRS`.
pub fn hasher(pk_seed: &PkSeed, adrs: &Adrs) -> Hasher {
    keccak256::prefixed_hasher(pk_seed, adrs.as_bytes())
}

/// `F`, `H` and `T_l`: `Trunc_n(H(PK.seed | ADRS | M))`.
pub fn th(pk_seed: &PkSeed, adrs: &Adrs, m: &[u8]) -> Digest {
    keccak256::truncate(hasher(pk_seed, adrs).update(m).finalize())
}

/// [`th`] over a concatenation of values: a node, a one-time key or a FORS key.
pub fn th_digests(pk_seed: &PkSeed, adrs: &Adrs, values: &[Digest]) -> Digest {
    th(pk_seed, adrs, values.as_flattened())
}

/// `PRF(PK.seed, SK.seed, ADRS)`.
pub fn prf(pk_seed: &PkSeed, sk_seed: &SecretKey, adrs: &Adrs) -> Digest {
    th(pk_seed, adrs, sk_seed)
}

#[cfg(feature = "std")]
const HASH_BATCH: usize = 64;

/// Hash single-block inputs of `Th` (leanSPHINCS specification, `sec:parameters`).
///
/// Every input shares the public seed and the first half of the address, which holds the layer and tree.
/// The other address words and the payload vary per input.
#[cfg(feature = "std")]
pub(crate) fn th_short_many<const K: usize>(
    pk_seed: &PkSeed,
    adrs: Adrs,
    inputs: impl Iterator<Item = (Adrs, [Digest; K])>,
    out: &mut [Digest],
) {
    let mut image = [0; PREFIX_LEN + 2 * N];
    image[..N].copy_from_slice(pk_seed);
    image[N..2 * N].copy_from_slice(&adrs.as_bytes()[..N]);
    let template = keccak256::final_state(&image[..PREFIX_LEN + K * N]);

    let address_suffix = |addr: Adrs| {
        debug_assert_eq!(addr.as_bytes()[..N], adrs.as_bytes()[..N]);
        u128::from_le_bytes(*addr.as_bytes().last_chunk().unwrap())
    };
    match K {
        1 => hash_from_template(
            &template,
            inputs.map(|(addr, data)| [address_suffix(addr), u128::from_le_bytes(data[0])]),
            out,
        ),
        2 => hash_from_template(
            &template,
            inputs.map(|(addr, data)| {
                [
                    address_suffix(addr),
                    u128::from_le_bytes(data[0]),
                    u128::from_le_bytes(data[1]),
                ]
            }),
            out,
        ),
        _ => unreachable!("short hashes have one or two payload words"),
    }
}

#[cfg(feature = "std")]
fn hash_from_template<const K: usize>(
    template: &[u64; keccak256::STATE_LANES],
    mut inputs: impl Iterator<Item = [u128; K]>,
    out: &mut [Digest],
) {
    let mut words = [[0; K]; HASH_BATCH];
    let mut digests = [0; HASH_BATCH];
    for group in out.chunks_mut(HASH_BATCH) {
        let n = group.len();
        words[..n].fill_with(|| inputs.next().expect("one hash input per output"));
        keccak256::__digest_halves_from(template, 2 * N / 8, &words[..n], &mut digests[..n]);
        for (out, digest) in group.iter_mut().zip(&digests) {
            *out = digest.to_le_bytes();
        }
    }
    debug_assert!(inputs.next().is_none());
}

/// The scheme tag used to frame the signer's message in `PRF_msg`. It affects the
/// signature's randomizer. Verification reads the randomizer without recomputing `PRF_msg`.
pub const CONTEXT: &[u8] = SEED_TAG;
/// The length of `M'`.
const FRAMED_LEN: usize = 2 + CONTEXT.len() + MESSAGE_LEN;

/// `M' = 0x00 | len(ctx) | ctx | M`, pure SLH-DSA's framing (FIPS 205 Algorithms 22
/// and 24), which `PRF_msg` hashes.
fn framed(m: &Message) -> [u8; FRAMED_LEN] {
    let mut out = [0; FRAMED_LEN];
    out[1] = CONTEXT.len() as u8;
    out[2..2 + CONTEXT.len()].copy_from_slice(CONTEXT);
    out[2 + CONTEXT.len()..].copy_from_slice(m);
    out
}

/// `PRF_msg(SK.prf, opt_rand, M') = Trunc_n(H(SK.prf | opt_rand | M'))`.
pub fn prf_msg(sk_prf: &[u8; 32], opt_rand: &[u8; N], m: &Message) -> Digest {
    keccak256::truncate(
        Hasher::new()
            .update(sk_prf)
            .update(opt_rand)
            .update(&framed(m))
            .finalize(),
    )
}

/// `H_msg(R, PK.seed, PK.root, M)` in counter mode: the calls `H(Z | BE_32(i))`,
/// `Z = R | PK.seed | PK.root | M`, one block each, whole, of which the first
/// [`DIGEST_BYTES`] are `H_msg`. Unlike `PRF_msg`, it takes the 32-byte message
/// unframed, so the message stays on 16-byte boundaries.
pub fn h_msg(r: &Digest, pk_seed: &PkSeed, pk_root: &Digest, m: &Message) -> [u8; 32 * DIGEST_CALLS] {
    let mut z = Hasher::new();
    z.update(r).update(pk_seed).update(pk_root).update(m);
    let mut out = [0; 32 * DIGEST_CALLS];
    for (i, call) in out.as_chunks_mut::<32>().0.iter_mut().enumerate() {
        *call = z.clone().update(&(i as u32).to_be_bytes()).finalize();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn address_layout() {
        let adrs = Adrs::new(2, 0x0102_0304_0506)
            .with_type(FORS_TREE)
            .with_key_pair(0x0708_090a)
            .with_tree_height(0x0b0c_0d0e)
            .with_tree_index(0x0f10_1112);
        let bytes: Vec<u8> = [
            [0, 0, 0, 2],
            [0, 0, 0, 0],
            [0, 0, 1, 2],
            [3, 4, 5, 6],
            [0, 0, 0, 3],
            [7, 8, 9, 10],
            [11, 12, 13, 14],
            [15, 16, 17, 18],
        ]
        .concat();
        assert_eq!(adrs.as_bytes()[..], bytes[..]);
        assert_eq!(adrs.with_type(WOTS_PK).as_bytes()[20..], [0; 12]);
    }
}
