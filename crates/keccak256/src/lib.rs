//! Ethereum's Keccak-256 (FIPS 202's 256-bit sponge with Keccak's original padding): what the signature schemes
//! hash with, and the prover's Keccak.
//! Depends on no prover crate.
//!
//! - [`keccak_f`], the Keccak-f\[1600\] permutation, which the VM's `KECCAK` opcode computes and `keccak_gkr`
//!   proves, and [`keccak_f_many`], its batched form; [`first_nonce`], the prover's proof-of-work search over it.
//! - [`hash`] / [`Hasher`], Keccak-256 over bytes, [`hash_many`], its batched form over equal-length inputs, and
//!   [`pad`], a message as its blocks hold it.
//! - [`shake256`], FIPS 202's SHAKE256 (the schemes' secrets), [`shake256_many`], over one-block inputs,
//!   [`shake256_320_hash_many`] and its `_uninit` form over public inputs, and [`hash_secret`], Keccak-256 of a secret.
//! - [`positions`], the permutation one bit position at a time, as `keccak_gkr` proves it.
//! - [`th`], the tweakable hash of leanXMSS and leanSPHINCS, keyed by FIPS 205's compressed address [`adrs`], and
//!   [`frame`], FIPS 205's pure framing of a context.
//!
//! The batched forms permute [`lanes()`] states at once (AVX-512, AVX2, or NEON with one more state in the integer
//! registers, the only architecture-specific code here) and are byte-identical to the one-input forms.
//!
//! The state is 25 little-endian 64-bit lanes, lane `x + 5y` holding `A[x, y]`. The first `RATE / 8` lanes are the
//! rate: a message block is XORed into them before each permutation, and the digest is read off the first
//! `OUT_LEN / 8` of them after the last one.

#![cfg_attr(not(any(test, feature = "std")), no_std)]

/// Digest length in bytes. Keccak-256 throughout.
pub const OUT_LEN: usize = 32;
/// A digest, a Merkle node.
pub type Hash = [u8; OUT_LEN];
/// Sponge rate in bytes: `1600 - 2·256` bits.
pub const RATE: usize = 136;
/// Sponge rate in lanes.
const RATE_LANES: usize = RATE / 8;

/// Permutations Keccak-256 spends on an input of `len` bytes: one per block, the last
/// holding the padding.
pub const fn permutations(len: usize) -> usize {
    len / RATE + 1
}

/// Lanes in the state.
pub const STATE_LANES: usize = 25;
/// Rounds per permutation.
pub const ROUNDS: usize = 24;

/// The first bit of Keccak's `10*1` padding, as the byte XORed right after the
/// message. It is the only difference from FIPS 202's 256-bit hash, whose suffix makes it `0x06`.
pub const PAD_FIRST: u8 = 0x01;
/// The last bit of the `10*1` padding, XORed into the rate's last byte.
pub const PAD_LAST: u8 = 0x80;

/// The ι round constants.
pub const RC: [u64; ROUNDS] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808A,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808B,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008A,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000A,
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// The ρ rotation (left) of lane `x + 5y`.
pub const RHO: [u32; STATE_LANES] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// Where π sends lane `x + 5y`: to lane `y + 5·((2x + 3y) mod 5)`.
pub const PI: [usize; STATE_LANES] = {
    let mut p = [0usize; STATE_LANES];
    let mut i = 0;
    while i < STATE_LANES {
        let (x, y) = (i % 5, i / 5);
        p[i] = y + 5 * ((2 * x + 3 * y) % 5);
        i += 1;
    }
    p
};

/// SHAKE256's domain bits `1111` and the padding's first bit, as the byte XORed right after the message.
const SHAKE_PAD_FIRST: u8 = 0x1F;

/// The padding's last bit as it sits in lane 16, the rate's last lane.
pub const END_BIT: u64 = (PAD_LAST as u64) << 56;

mod lanes;
pub mod positions;

pub use lanes::{first_nonce, hash_many, hash_many_uninit, keccak_f_many, lanes};

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
mod single_avx512;

/// The Keccak-f\[1600\] permutation, in place: 24 rounds of θ, ρ, π, χ and ι. On AVX-512, one state in five vectors.
#[inline]
pub fn keccak_f(a: &mut [u64; STATE_LANES]) {
    cfg_select! {
        all(target_arch = "x86_64", target_feature = "avx512f") => single_avx512::permute(a),
        _ => lanes::permute(a),
    }
}

/// One sponge step: XOR the rate block `block` into `state` and permute.
#[inline]
fn absorb(state: &mut [u64; STATE_LANES], block: &[u64; RATE_LANES]) {
    for (s, b) in state.iter_mut().zip(block) {
        *s ^= b;
    }
    keccak_f(state);
}

/// A full block of message bytes, as rate lanes.
#[inline]
fn block_of(bytes: &[u8; RATE]) -> [u64; RATE_LANES] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

/// The final block: the last `tail.len() < RATE` message bytes, then the padding starting with `first`, as rate
/// lanes.
#[inline]
fn final_block(tail: &[u8], first: u8) -> [u64; RATE_LANES] {
    assert!(tail.len() < RATE, "a final block holds fewer than RATE message bytes");
    let mut bytes = [0u8; RATE];
    bytes[..tail.len()].copy_from_slice(tail);
    bytes[tail.len()] ^= first;
    bytes[RATE - 1] ^= PAD_LAST;
    block_of(&bytes)
}

/// The digest: the first [`OUT_LEN`] bytes of the state.
#[inline]
pub fn digest_of(state: &[u64; STATE_LANES]) -> [u8; OUT_LEN] {
    let mut out = [0u8; OUT_LEN];
    for (chunk, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(state) {
        *chunk = lane.to_le_bytes();
    }
    out
}

/// Streaming [`hash`].
#[derive(Clone)]
pub struct Hasher {
    state: [u64; STATE_LANES],
    buf: [u8; RATE],
    /// Bytes currently in `buf`, in `0..RATE`.
    buf_len: usize,
}

impl Hasher {
    pub fn new() -> Self {
        Self {
            state: [0; STATE_LANES],
            buf: [0; RATE],
            buf_len: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            let take = (RATE - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == RATE {
                absorb(&mut self.state, &block_of(&self.buf));
                self.buf_len = 0;
            }
        }
        self
    }

    pub fn finalize(&self) -> [u8; OUT_LEN] {
        let mut state = self.state;
        absorb(&mut state, &final_block(&self.buf[..self.buf_len], PAD_FIRST));
        digest_of(&state)
    }
}

/// Overwrites `items` with their defaults before the memory is dropped: a seed, a PRF key, or what is derived from
/// them. `black_box` takes the slice as read afterwards, so that the optimizer keeps the fill: the current compiler
/// does (checked in the assembly), but neither `black_box` nor the fence guarantees it. Best effort, too: copies
/// elsewhere on the stack are not reached. `T: Copy`, as nothing is dropped.
pub fn wipe<T: Copy + Default>(items: &mut [T]) {
    items.fill(T::default());
    core::hint::black_box(&mut *items);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// SHAKE256 (FIPS 202) of `parts` concatenated, read to `out.len()` bytes: the sponge over Keccak-f\[1600\] at rate
/// [`RATE`], the byte XORed right after the message `0x1F` in place of Keccak-256's [`PAD_FIRST`]. For secret input:
/// the sponge's buffer and state are wiped after use. Only an input shorter than [`RATE`] bytes is absorbed without an
/// unwiped copy: [`Hasher::update`] copies each full block of a longer one and does not wipe the copy.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut state = absorb_secret(parts, SHAKE_PAD_FIRST);
    let mut blocks = out.chunks_mut(RATE).peekable();
    while let Some(block) = blocks.next() {
        squeeze(&state, block);
        if blocks.peek().is_some() {
            keccak_f(&mut state);
        }
    }
    wipe(&mut state);
}

/// [`hash`] of `parts` concatenated, for secret input: the sponge's buffer and state are wiped after use. Only an input
/// shorter than [`RATE`] bytes is absorbed without an unwiped copy: [`Hasher::update`] copies each full block of a
/// longer one and does not wipe the copy.
// `#[inline]` here and `#[inline(always)]` below keep the secret-input functions out of the crate's symbols, which the
// labels of the pinned verifier assembly hash (`formal/Bridge/rustc/build.sh --check`).
#[inline]
pub fn hash_secret(parts: &[&[u8]]) -> Hash {
    let mut state = absorb_secret(parts, PAD_FIRST);
    let digest = digest_of(&state);
    wipe(&mut state);
    digest
}

/// The state after absorbing `parts` concatenated and the padding starting with `first`. The sponge's buffer is
/// XORed into the state in place, with no padded copy, and wiped.
#[inline(always)]
fn absorb_secret(parts: &[&[u8]], first: u8) -> [u64; STATE_LANES] {
    let mut hasher = Hasher::new();
    for part in parts {
        hasher.update(part);
    }
    let mut state = hasher.state;
    xor_final_block(&mut state, &hasher.buf[..hasher.buf_len], first);
    wipe(&mut hasher.state);
    wipe(&mut hasher.buf);
    keccak_f(&mut state);
    state
}

/// XORs the final block into `state`'s rate: the last `tail.len() < RATE` message bytes, then the padding starting
/// with `first`. Byte by byte, as [`final_block`]'s padded copy would hold a secret `tail`.
#[inline(always)]
fn xor_final_block(state: &mut [u64; STATE_LANES], tail: &[u8], first: u8) {
    assert!(tail.len() < RATE, "a final block holds fewer than RATE message bytes");
    for (k, byte) in (0..RATE).zip(tail.iter().chain([&first])) {
        state[k / 8] ^= u64::from(*byte) << (8 * (k % 8));
    }
    state[RATE_LANES - 1] ^= END_BIT;
}

/// States [`shake256_many`] permutes at once: a multiple of every backend's lanes, few enough to stay in cache.
const SHAKE_GROUP: usize = 64;

/// [`shake256`] of each `len`-byte input of `data`, `len < RATE`, read to `out_len` bytes each into `out`, in order:
/// `SHAKE_GROUP` states at a time, squeezed in lockstep through [`keccak_f_many`]. For secret input: the states are
/// wiped after use. Writes nothing if `out_len` is 0.
///
/// # Panics
///
/// If `len` is `RATE` or more, or `data` and `out` do not hold the same number of inputs.
pub fn shake256_many(data: &[u8], len: usize, out: &mut [u8], out_len: usize) {
    if out_len == 0 {
        return;
    }
    let n = out.len() / out_len;
    assert_eq!((data.len(), out.len()), (n * len, n * out_len));
    let mut states = [[0; STATE_LANES]; SHAKE_GROUP];
    for (g, out) in out.chunks_mut(SHAKE_GROUP * out_len).enumerate() {
        let states = &mut states[..out.len() / out_len];
        for (i, state) in states.iter_mut().enumerate() {
            *state = [0; STATE_LANES];
            xor_final_block(state, &data[(g * SHAKE_GROUP + i) * len..][..len], SHAKE_PAD_FIRST);
        }
        for at in (0..out_len).step_by(RATE) {
            keccak_f_many(states);
            for (state, out) in states.iter().zip(out.chunks_mut(out_len)) {
                squeeze(state, &mut out[at..out_len.min(at + RATE)]);
            }
        }
    }
    wipe(states.as_flattened_mut());
}

/// The first `block.len() <= RATE` bytes of `state`'s rate, into `block`.
fn squeeze(state: &[u64; STATE_LANES], block: &mut [u8]) {
    let lanes = state.iter().flat_map(|lane| lane.to_le_bytes());
    for (byte, from) in block.iter_mut().zip(lanes) {
        *byte = from;
    }
}

impl Default for Hasher {
    fn default() -> Self {
        Self::new()
    }
}

/// Bytes of FIPS 205's compressed address `ADRSc`, the tweak of [`th`].
pub const ADRS_LEN: usize = 22;
/// A compressed address.
pub type Adrs = [u8; ADRS_LEN];

// Address types both schemes use, FIPS 205's numbering.
pub const ADRS_CHAIN: u8 = 0;
pub const ADRS_WOTS_PK: u8 = 1;
pub const ADRS_TREE: u8 = 2;
/// A chain's secret start.
pub const ADRS_WOTS_PRF: u8 = 5;
/// The key derivation's, past FIPS 205's types and each scheme's own.
pub const ADRS_KEYS: u8 = 9;

/// `ADRSc = layer (1) | tree (8) | type (1) | keypair (4) | word2 (4) | word3 (4)`, big endian.
pub fn adrs(layer: usize, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut out = [0; ADRS_LEN];
    out[0] = layer as u8;
    out[1..9].copy_from_slice(&tree.to_be_bytes());
    out[9] = typ;
    out[10..14].copy_from_slice(&keypair.to_be_bytes());
    out[14..18].copy_from_slice(&word2.to_be_bytes());
    out[18..22].copy_from_slice(&word3.to_be_bytes());
    out
}

/// The tweakable hash of leanXMSS and leanSPHINCS, `Th(P, A, x) = Truncate_N(Keccak-256(P | A | x))`: `P` the key's
/// `N`-byte public parameter (`PK.seed`), `A` a compressed address and `x` the values concatenated, no padding.
pub fn th<const N: usize>(p: &[u8; N], a: &Adrs, x: &[u8]) -> [u8; N] {
    truncate(Hasher::new().update(p).update(a).update(x).finalize())
}

/// [`th`] over `K` values, concatenated.
pub fn th_digests<const N: usize, const K: usize>(p: &[u8; N], a: &Adrs, values: &[[u8; N]; K]) -> [u8; N] {
    th(p, a, values.as_flattened())
}

/// FIPS 205's pure framing of `context`, `0 | len(context) | context`, in `F = len(context) + 2` bytes.
pub const fn frame<const F: usize>(context: &[u8]) -> [u8; F] {
    assert!(F == context.len() + 2 && context.len() < 256);
    let mut out = [0; F];
    out[1] = context.len() as u8;
    let mut k = 0;
    while k < context.len() {
        out[2 + k] = context[k];
        k += 1;
    }
    out
}

/// `Truncate_N`: an `N`-byte hash value from a Keccak-256 output.
pub fn truncate<const N: usize>(output: [u8; OUT_LEN]) -> [u8; N] {
    output[..N].try_into().unwrap()
}

/// The root that `leaf`, at index `e`, and its authentication `path` reach, `node(z, j, children)` hashing node `j`
/// at height `z`.
pub fn path_fold<const N: usize>(
    leaf: [u8; N],
    e: usize,
    path: &[[u8; N]],
    node: impl Fn(usize, usize, &[[u8; N]; 2]) -> [u8; N],
) -> [u8; N] {
    path.iter().enumerate().fold(leaf, |current, (z, &sibling)| {
        // Bit `z` of `e` says whether the node is the right child.
        let children = if (e >> z) & 1 == 0 {
            [current, sibling]
        } else {
            [sibling, current]
        };
        // Two shifts: `z + 1` can be the width of `e`.
        node(z + 1, (e >> z) >> 1, &children)
    })
}

/// Keccak-256 of `data`, Ethereum's `keccak256`: FIPS 202's sponge over Keccak-f\[1600\] with
/// rate [`RATE`] and Keccak's original padding.
pub fn hash(data: &[u8]) -> [u8; OUT_LEN] {
    let mut state = [0; STATE_LANES];
    let (blocks, tail) = data.as_chunks::<RATE>();
    for block in blocks {
        absorb(&mut state, &block_of(block));
    }
    absorb(&mut state, &final_block(tail, PAD_FIRST));
    digest_of(&state)
}

/// `message` padded as [`hash`] pads it: its bytes, then the padding to the end of the last block.
pub fn pad(message: &[u8]) -> impl Iterator<Item = u8> {
    let (blocks, tail) = message.as_chunks::<RATE>();
    let last = final_block(tail, PAD_FIRST).into_iter().flat_map(u64::to_le_bytes);
    blocks.as_flattened().iter().copied().chain(last)
}

/// A binary Merkle tree's node: the [`hash`] of its two children's digests, left then right.
pub fn hash_pair(left: &[u8; OUT_LEN], right: &[u8; OUT_LEN]) -> [u8; OUT_LEN] {
    let mut pair = [0; 2 * OUT_LEN];
    pair[..OUT_LEN].copy_from_slice(left);
    pair[OUT_LEN..].copy_from_slice(right);
    hash(&pair)
}

// Below the code that the pinned verifier assembly compiles, whose panic locations carry its line numbers.
pub use lanes::{hash_many_from_state_uninit, shake256_320_hash_many_from_state_uninit};
pub use lanes::{shake256_320_hash_many, shake256_320_hash_many_uninit};

/// The state after absorbing `n_blocks` all-zero blocks.
///
/// Inputs that start with the same whole blocks of zeros are hashed from this state, computed once
/// ([`hash_many_from_state_uninit`], [`shake256_320_hash_many_from_state_uninit`]). The digests do not change: the
/// permutations of a prefix depend on nothing after it.
// `#[inline]` keeps it out of the crate's symbols, as the secret-input functions are (`hash_secret`).
#[inline]
pub fn zero_prefix_state(n_blocks: usize) -> [u64; STATE_LANES] {
    let mut state = [0; STATE_LANES];
    for _ in 0..n_blocks {
        keccak_f(&mut state);
    }
    state
}

/// [`hash`] of `data` continued from `state`, which has absorbed whole blocks (see [`zero_prefix_state`]).
#[inline]
fn hash_from_state(data: &[u8], state: &[u64; STATE_LANES]) -> [u8; OUT_LEN] {
    let mut state = *state;
    let (blocks, tail) = data.as_chunks::<RATE>();
    for block in blocks {
        absorb(&mut state, &block_of(block));
    }
    absorb(&mut state, &final_block(tail, PAD_FIRST));
    digest_of(&state)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::mem::MaybeUninit;
    use lanes::MAX_WIDTH;

    /// `wipe` leaves zeros in the buffer it is given, whatever the buffer's type.
    #[test]
    fn wipe_zeroes() {
        let mut bytes = pattern(300);
        wipe(&mut bytes);
        assert!(bytes.iter().all(|&b| b == 0));
        let mut lanes = [[u64::MAX; STATE_LANES]; 3];
        wipe(&mut lanes);
        assert!(lanes.as_flattened().iter().all(|&l| l == 0));
    }

    fn pattern(n: usize) -> Vec<u8> {
        (0..n).map(|i| ((i * 7 + 3) & 0xff) as u8).collect()
    }

    /// Ethereum's `keccak256`, as an independent implementation computes it, across both sides of every block
    /// boundary up to five blocks, one-shot, streamed in pieces of several sizes, and as `hash_secret` of parts.
    #[test]
    fn matches_ethereum_keccak256() {
        use sha3::Digest;
        for n in (0..700).chain([1023, 1024, 1025, 4096]) {
            let data = pattern(n);
            let want = sha3::Keccak256::digest(&data);
            assert_eq!(&hash(&data)[..], &want[..], "{n} bytes");
            let (a, b) = data.split_at(n / 3);
            assert_eq!(&hash_secret(&[a, &[], b])[..], &want[..], "{n} bytes in parts, secret");
            let padded: Vec<u8> = pad(&data).collect();
            let (blocks, rest) = padded.as_chunks::<RATE>();
            let mut state = [0; STATE_LANES];
            blocks.iter().for_each(|block| absorb(&mut state, &block_of(block)));
            assert!(rest.is_empty() && digest_of(&state)[..] == want[..], "{n} bytes padded");
            for split in [1, 37, 136, 137] {
                let mut h = Hasher::new();
                data.chunks(split).for_each(|chunk| {
                    h.update(chunk);
                });
                assert_eq!(&h.finalize()[..], &want[..], "{n} bytes in {split}-byte updates");
            }
        }
    }

    /// SHAKE256 as an independent implementation computes it, across both sides of every input block boundary up to
    /// three blocks, read to lengths around the output's block boundaries, from one part and from several.
    #[test]
    fn matches_shake256() {
        use sha3::digest::ExtendableOutput;
        for n in (0..420).chain([1023, 1024, 1025]) {
            let data = pattern(n);
            for len in [0, 1, 18, 50, 135, 136, 137, 272, 1296, 18432] {
                let mut want = vec![0; len];
                sha3::Shake256::digest_xof(&data, &mut want);
                let mut got = vec![0; len];
                shake256(&[&data], &mut got);
                assert_eq!(got, want, "{n} bytes to {len}");
                let (a, b) = data.split_at(n / 3);
                shake256(&[a, &[], b], &mut got);
                assert_eq!(got, want, "{n} bytes in parts to {len}");
            }
        }
    }

    /// The batched SHAKE256, whole groups and the remainder, to lengths around the output's block boundaries, against
    /// the one-input form.
    #[test]
    fn batched_shake_matches_one_shot() {
        for len in [0, 50, 135] {
            for out_len in [1, 36, 136, 137, 300] {
                for n in [0, 1, SHAKE_GROUP + 1, 2 * SHAKE_GROUP] {
                    let data = pattern(n * len);
                    let mut got = vec![0; n * out_len];
                    shake256_many(&data, len, &mut got, out_len);
                    for (i, got) in got.chunks(out_len).enumerate() {
                        let mut want = vec![0; out_len];
                        shake256(&[&data[i * len..][..len]], &mut want);
                        assert_eq!(got, want, "{len} {out_len} {n}");
                    }
                }
            }
        }
    }

    /// The batched SHAKE256-320 of public inputs, whole groups and the remainder, at lengths on each side of a block
    /// boundary, against the one-input form.
    #[test]
    fn batched_shake_hash_matches_one_shot() {
        for len in [0usize, 8, 80, 135, 136, 137, 384, 408, 512] {
            for n in [0, 1, MAX_WIDTH, 2 * MAX_WIDTH + 1] {
                let data = pattern(n * len);
                let mut got = vec![MaybeUninit::uninit(); n * 40];
                shake256_320_hash_many_uninit(&data, len, &mut got);
                // SAFETY: the hash writes every byte of its output.
                let got = unsafe { got.assume_init_ref() };
                for (i, got) in got.chunks(40).enumerate() {
                    let mut want = [0; 40];
                    shake256(&[&data[i * len..][..len]], &mut want);
                    assert_eq!(got, want, "{len} {n}");
                }
            }
        }
    }

    /// The batched hash, whole groups and the remainder, against the one-input form.
    #[test]
    fn batched_hash_matches_one_shot() {
        for len in [0usize, 8, 64, 135, 136, 137, 200, 408, 512] {
            for n in [1, MAX_WIDTH, 2 * MAX_WIDTH + 1] {
                let data = pattern(n * len);
                let mut got = vec![0u8; n * OUT_LEN];
                hash_many(&data, len, &mut got);
                for (i, got) in got.chunks(OUT_LEN).enumerate() {
                    assert_eq!(got, &hash(&data[i * len..][..len])[..], "{len} {n}");
                }
            }
        }
    }

    /// The batched hashes from the state after whole blocks of zeros, whole groups and the remainder, against the
    /// one-input forms of the inputs with those zeros first.
    #[test]
    fn batched_hashes_from_a_zero_prefix_match_one_shot() {
        for zero_blocks in [1, 3] {
            let state = zero_prefix_state(zero_blocks);
            for len in [0usize, 8, 135, 136, 137, 408] {
                for n in [1, MAX_WIDTH, 2 * MAX_WIDTH + 1] {
                    let data = pattern(n * len);
                    let mut digests = vec![MaybeUninit::uninit(); n * OUT_LEN];
                    let mut shakes = vec![MaybeUninit::uninit(); n * 40];
                    hash_many_from_state_uninit(&data, len, &state, &mut digests);
                    shake256_320_hash_many_from_state_uninit(&data, len, &state, &mut shakes);
                    // SAFETY: the hashes write every byte of their outputs.
                    let (digests, shakes) = unsafe { (digests.assume_init_ref(), shakes.assume_init_ref()) };
                    for i in 0..n {
                        let whole = [&vec![0; zero_blocks * RATE][..], &data[i * len..][..len]].concat();
                        let mut shake = [0; 40];
                        shake256(&[&whole], &mut shake);
                        assert_eq!(
                            digests[i * OUT_LEN..][..OUT_LEN],
                            hash(&whole),
                            "{zero_blocks} {len} {n}"
                        );
                        assert_eq!(shakes[i * 40..][..40], shake, "{zero_blocks} {len} {n}");
                    }
                }
            }
        }
    }

    /// The batched permutation, whole groups and the remainder, against the scalar one.
    #[test]
    fn keccak_f_many_matches_keccak_f() {
        let states: Vec<[u64; STATE_LANES]> = (0..2 * MAX_WIDTH as u64 + 1)
            .map(|l| core::array::from_fn(|i| (l << 32) ^ (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)))
            .collect();
        let mut got = states.clone();
        keccak_f_many(&mut got);
        for (mut want, got) in states.into_iter().zip(got) {
            keccak_f(&mut want);
            assert_eq!(got, want);
        }
    }

    /// The nonce search against permuting each candidate, at every nonce lane a grind uses and the lane its proof of
    /// work reads: a first hit at every offset of a batch, ranges ending inside one, and a range up to `u64::MAX`, not
    /// of whole batches, with no hit.
    #[test]
    fn first_nonce_matches_keccak_f() {
        let template: [u64; STATE_LANES] = core::array::from_fn(|i| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let lanes = MAX_WIDTH as u64;
        for at in [0, 4, 8, 12] {
            let pass = |nonce: u64, mask: u64| {
                let mut state = template;
                state[at] ^= nonce;
                keccak_f(&mut state);
                state[3] & mask == 0
            };
            let mut offsets = [false; MAX_WIDTH];
            for start in 0..256 {
                for end in start..start + 3 * lanes {
                    let want = (start..end).find(|&nonce| pass(nonce, 0xf));
                    assert_eq!(
                        first_nonce(&template, at, start..end, 3, 0xf),
                        want,
                        "{at} {start}..{end}"
                    );
                    if let Some(hit) = want {
                        offsets[((hit - start) % lanes) as usize] = true;
                    }
                }
            }
            assert!(offsets.iter().all(|&hit| hit), "a first hit at every offset of a batch");
            let top = u64::MAX - 3 * lanes - 1..u64::MAX;
            assert_eq!(top.clone().find(|&nonce| pass(nonce, 0xffff)), None);
            assert_eq!(first_nonce(&template, at, top, 3, 0xffff), None);
        }
    }

    /// A path as long as the index is wide ends at node 0 of its top level.
    #[test]
    fn path_fold_ends_at_node_zero() {
        let path = [0usize.to_le_bytes(); usize::BITS as usize];
        // A node holds its own index.
        let top = path_fold(usize::MAX.to_le_bytes(), usize::MAX, &path, |_, j, _| j.to_le_bytes());
        assert_eq!(usize::from_le_bytes(top), 0);
    }
}

// A CPU tier's copy links the crate it copies (`crates/tiers/generate.sh`). Last, so that no line above moves: the
// assembly `formal/Bridge` pins holds their numbers.
#[cfg(leanvm_tier)]
extern crate base as _;
