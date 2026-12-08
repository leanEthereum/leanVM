//! The address and the hash functions, on Keccak-256.
//!
//! FIPS 205's SHAKE instances lay out `F`, `H`, `T_l` and `PRF` alike, as `PK.seed | ADRS | M` truncated to `n`
//! bytes, so here they are one function, [`th`], `PRF` being [`th`] of `SK.seed`. The address is 14 bytes rather
//! than FIPS 205's 32, so `PK.seed | ADRS` is 32 bytes, and every `n`-byte value in `M` sits in a 32-byte slot
//! ([`slot`]): its bytes, then zeros.
//!
//! # The address
//!
//! `ADRS = [lo:4 | mid:2 | hi:3 | sub:1 | t + 32 step:1 | 0:3]`, the fields little endian ([`Adrs::to_bytes`]). The
//! type `t` says what the other fields hold:
//!
//! | type | `lo` | `mid` | `hi` | `sub` | `step` |
//! | ---- | ---- | ----- | ---- | ----- | ------ |
//! | `WOTS_HASH` | key `e` | layer | chain `i` | 0 | the position the step leaves |
//! | `WOTS_PK`, `WOTS_ENC` | key `e` | layer | 0 | 0 | 0 |
//! | `WOTS_PRF` | key `e` | layer | chain `i` | 0 | 0 |
//! | `TREE` | node `j` above its window | layer | height `z` | `j` inside its window | 0 |
//! | `FORS_TREE` | instance `idx` | node `j` above its window | `z + 256 c` | `j` inside its window | 0 |
//! | `FORS_ROOTS` | instance `idx` | 0 | 0 | 0 | 0 |
//! | `FORS_PRF` | instance `idx` | leaf `s` | `256 c` | 0 | 0 |
//!
//! A key's `e` is its index on its layer, its tree's index then its leaf's ([`OtsKey::index`]); a node `j` at height
//! `z` is its index on its layer (`e >> z` for a key `e` below it), or in FORS tree `c` (`s >> z` for a leaf `s`).
//! The window splits `j` at a fixed point per height ([`split`]), so `(lo, sub)` or `(mid, sub)` gives `j` back.
//!
//! Every field stays inside its bytes (`e`, `idx < 2^26`, `s < 2^10`, `i < 72`, `z <= 10`, `c < 28`, `step < 3`,
//! `t < 8`), so the 14 bytes give back the type and the fields, and the fields of each type give back the
//! hash call: the layer, the key (its tree and leaf) and the chain and step of a chain hash, the layer, height and
//! node of a tree node, the instance, tree, height and node of a FORS node. So distinct hash calls of one key have
//! distinct `(type, address)`, and with `PK.seed` first, distinct inputs. `H_msg`'s and `PRF_msg`'s inputs are
//! [`HMSG_LEN`] and 95 bytes, a length no [`th`] input has.

use keccak256::Hasher;

use crate::*;

pub type PkSeed = [u8; N];

pub const ADDRESS_LEN: usize = 14;
/// Bytes of a value's slot in a hash input: the value, then zeros.
pub const SLOT_LEN: usize = 32;
/// The bytes before a payload: `PK.seed | ADRS`.
pub const PREFIX_LEN: usize = N + ADDRESS_LEN;
const _: () = assert!(PREFIX_LEN == SLOT_LEN && N <= SLOT_LEN);

// Address types (FIPS 205 §4.2), and WOTS+C's encoding, which FIPS 205 has none of.
pub const WOTS_HASH: u8 = 0;
pub const WOTS_PK: u8 = 1;
pub const TREE: u8 = 2;
pub const FORS_TREE: u8 = 3;
pub const FORS_ROOTS: u8 = 4;
pub const WOTS_PRF: u8 = 5;
pub const FORS_PRF: u8 = 6;
pub const WOTS_ENC: u8 = 7;

/// Heights a hypertree node's address splits its index at.
pub const TREE_WINDOW: usize = 8;
/// Heights a FORS node's address splits its index at.
pub const FORS_WINDOW: usize = 5;

/// Node `j` at height `z` split at `window`: `j` above the window holding `z`, and its bits inside it. The bits inside
/// are `window * max(1, ceil(z / window)) - z`, fixed by `z`, so the pair gives `j` back.
pub fn split(window: usize, z: usize, j: u32) -> (u32, u8) {
    let shift = window * z.div_ceil(window).max(1) - z;
    (j >> shift, (j & ((1 << shift) - 1)) as u8)
}

/// An address: its type, a chain step, and the fields `lo`, `mid`, `hi < 2^24` and `sub`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Adrs {
    t: u8,
    step: u8,
    hi: u32,
    sub: u8,
    mid: u16,
    lo: u32,
}

impl Adrs {
    /// Key `e` of layer `layer`, type `t`.
    pub fn key(layer: usize, e: u32, t: u8) -> Self {
        Self {
            t,
            step: 0,
            hi: 0,
            sub: 0,
            mid: layer as u16,
            lo: e,
        }
    }

    /// Node `j` at height `z >= 1` of layer `layer`.
    pub fn tree_node(layer: usize, z: usize, j: u32) -> Self {
        let (lo, sub) = split(TREE_WINDOW, z, j);
        Self {
            hi: z as u32,
            sub,
            ..Self::key(layer, lo, TREE)
        }
    }

    /// Node `j` at height `z` of FORS tree `c` of instance `idx`, height 0 the leaves.
    pub fn fors_node(idx: u32, c: usize, z: usize, j: u32) -> Self {
        let (mid, sub) = split(FORS_WINDOW, z, j);
        Self {
            hi: (z + 256 * c) as u32,
            sub,
            mid: mid as u16,
            ..Self::key(0, idx, FORS_TREE)
        }
    }

    /// The secret of leaf `s` of FORS tree `c` of instance `idx`.
    pub fn fors_prf(idx: u32, c: usize, s: u32) -> Self {
        Self {
            hi: (256 * c) as u32,
            mid: s as u16,
            ..Self::key(0, idx, FORS_PRF)
        }
    }

    /// The FORS public key of instance `idx`.
    pub fn fors_roots(idx: u32) -> Self {
        Self::key(0, idx, FORS_ROOTS)
    }

    /// Chain `i`.
    pub fn with_chain(self, i: usize) -> Self {
        Self { hi: i as u32, ..self }
    }

    /// The step leaving chain position `step`.
    pub fn with_step(self, step: usize) -> Self {
        Self {
            step: step as u8,
            ..self
        }
    }

    /// `[lo:4 | mid:2 | hi:3 | sub:1 | t + 32 step:1 | 0:3]`, the fields little endian.
    pub fn to_bytes(&self) -> [u8; ADDRESS_LEN] {
        debug_assert!(self.t < 32 && self.step < 8 && self.hi < 1 << 24);
        let mut out = [0; ADDRESS_LEN];
        out[..4].copy_from_slice(&self.lo.to_le_bytes());
        out[4..6].copy_from_slice(&self.mid.to_le_bytes());
        out[6..9].copy_from_slice(&self.hi.to_le_bytes()[..3]);
        out[9] = self.sub;
        out[10] = self.t | self.step << 5;
        out
    }
}

/// A value's slot in a hash input: its `n` bytes, then zeros to [`SLOT_LEN`].
pub fn slot(value: &Digest) -> [u8; SLOT_LEN] {
    let mut out = [0; SLOT_LEN];
    out[..N].copy_from_slice(value);
    out
}

/// A hasher that has absorbed `PK.seed | ADRS`.
pub fn hasher(pk_seed: &PkSeed, adrs: &Adrs) -> Hasher {
    keccak256::prefixed_hasher(pk_seed, &adrs.to_bytes())
}

/// `F`, `H` and `T_l`: `Trunc_n(H(PK.seed | ADRS | M))`.
pub fn th(pk_seed: &PkSeed, adrs: &Adrs, m: &[u8]) -> Digest {
    keccak256::truncate(hasher(pk_seed, adrs).update(m).finalize())
}

/// [`th`] over values, each in its slot: a chain step, a node, a one-time key or a FORS key.
pub fn th_digests<const K: usize>(pk_seed: &PkSeed, adrs: &Adrs, values: &[Digest; K]) -> Digest {
    th(pk_seed, adrs, values.each_ref().map(slot).as_flattened())
}

/// `PRF(PK.seed, SK.seed, ADRS)`.
pub fn prf(pk_seed: &PkSeed, sk_seed: &SecretKey, adrs: &Adrs) -> Digest {
    th(pk_seed, adrs, sk_seed)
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

/// The length of an `H_msg` call's input.
pub const HMSG_LEN: usize = 3 * SLOT_LEN + MESSAGE_LEN + 4;
const _: () = assert!(32 + N + FRAMED_LEN == 95 && HMSG_LEN == 132);

/// `H_msg(R, PK.seed, PK.root, M)` in counter mode: the calls `H(Z | BE_32(i))`,
/// `Z = slot(R) | slot(PK.seed) | slot(PK.root) | M`, one block each, whole, of which the first
/// [`DIGEST_BYTES`] are `H_msg`. Unlike `PRF_msg`, it takes the 32-byte message unframed.
pub fn h_msg(r: &Digest, pk_seed: &PkSeed, pk_root: &Digest, m: &Message) -> [u8; 32 * DIGEST_CALLS] {
    let mut z = Hasher::new();
    z.update(&slot(r))
        .update(&slot(pk_seed))
        .update(&slot(pk_root))
        .update(m);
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
        let adrs = Adrs::key(2, 0x0102_0304, WOTS_HASH).with_chain(0x05_0607).with_step(2);
        assert_eq!(adrs.to_bytes(), [4, 3, 2, 1, 2, 0, 7, 6, 5, 0, 64, 0, 0, 0]);
        // Node 365 at height 3 of layer 1: 11 above its window, 13 in its five bits inside it.
        let node = Adrs::tree_node(1, 3, 365);
        assert_eq!(node.to_bytes(), [11, 0, 0, 0, 1, 0, 3, 0, 0, 13, TREE, 0, 0, 0]);
        // A FORS leaf splits at five bits, height 10 has none inside.
        assert_eq!(split(FORS_WINDOW, 0, 0b11_0110_1011), (0b1_1011, 0b0_1011));
        assert_eq!(split(FORS_WINDOW, 7, 0b101), (0, 0b101));
        assert_eq!(split(TREE_WINDOW, 9, 1), (0, 1));
        let fors = Adrs::fors_node(0x0302_0100, 27, 10, 0);
        assert_eq!(fors.to_bytes(), [0, 1, 2, 3, 0, 0, 10, 27, 0, 0, FORS_TREE, 0, 0, 0]);
    }
}
