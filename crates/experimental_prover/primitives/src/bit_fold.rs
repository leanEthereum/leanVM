//! Weighted sums of packed bit rows, the fold that turns witness bits into F192 values.
//!
//! A row is `8 * CHUNKS` bits and every bit carries a fixed F192 weight:
//!
//! ```text
//!     fold(row) = sum_{s : bit s of row is set} w_s
//! ```
//!
//! The map is GF(2)-linear in the row's bits, so it splits into one 8-bit piece per byte.
//!
//! - Portable: a 256-entry subset-sum table per byte, one lookup per byte.
//! - GFNI: an 8x8 bit matrix per (input byte, output byte), applied to 64 rows by one instruction.
//! - AVX2 without GFNI, and NEON: each of those matrices as two 16-entry nibble tables, one byte shuffle each per
//!   32 or 16 rows.

use crate::field::F192;

/// Rows folded per call.
pub const BLOCK: usize = 64;

#[cfg(any(
    test,
    not(all(
        target_arch = "x86_64",
        target_feature = "gfni",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi"
    ))
))]
/// A byte's subset-sum table: 256 entries, then a cache line of padding.
type Table = [F192; 256 + 3];

/// The weights of every bit of a row, prepared for folding.
#[derive(Clone, Debug)]
pub struct BitFold {
    /// Bytes per row.
    n_chunks: usize,
    /// The target's fold kernel data.
    imp: Imp,
}

impl BitFold {
    /// Prepare `weights`, one per bit of a row.
    ///
    /// # Panics
    ///
    /// Panics unless a row is 8, 16, 32, 64 or 128 bytes.
    pub fn new(weights: &[F192]) -> Self {
        let n_chunks = weights.len() / 8;
        assert!(
            weights.len() == 8 * n_chunks && n_chunks.is_power_of_two() && (8..=128).contains(&n_chunks),
            "a row is 8 to 128 bytes, a power of two"
        );
        Self {
            n_chunks,
            imp: Imp::new(weights),
        }
    }

    /// Fold up to 64 rows split in two runs of bytes: `self` weighs the `A` bytes of `head_rows`, `tail` the `B` of `tail_rows`.
    /// Rows past the input fold to zero.
    ///
    /// The sums are added before the output transpose, so a row of 24 bytes costs 24 input bytes, not 32.
    #[inline]
    pub fn fold_block_pair<const A: usize, const B: usize>(
        &self,
        tail: &Self,
        head_rows: &[[u8; A]],
        tail_rows: &[[u8; B]],
        out: &mut [F192; BLOCK],
    ) {
        debug_assert!(A == self.n_chunks && B == tail.n_chunks);
        assert!(head_rows.len() <= BLOCK && head_rows.len() == tail_rows.len());
        self.imp.fold_block_pair(&tail.imp, head_rows, tail_rows, out);
    }

    /// Fold 64 rows given as byte columns: `cols[j][p]` is byte `j` of row `p`.
    ///
    /// This is the form [`crate::bits::bit_transpose_64bytes`] leaves a block of words in, and the GFNI fold's own
    /// intermediate, so it skips the fold's input transpose.
    #[inline]
    pub fn fold_columns<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS], out: &mut [F192; BLOCK]) {
        assert_eq!(CHUNKS, self.n_chunks);
        self.imp.fold_columns(cols, out);
    }
}

/// The most set bits a word may average for [`fold_set_bits`] to beat [`BitFold::fold_columns`] and its transpose.
/// The GFNI fold costs a few instructions per 64 rows whatever the bits, so there it never does.
pub const SPARSE_BITS: usize = if cfg!(all(
    target_arch = "x86_64",
    target_feature = "gfni",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi"
)) {
    0
} else if cfg!(target_arch = "aarch64") {
    4
} else {
    12
};

/// [`BitFold::fold_columns`] of `words` before their transpose, with `weights` the fold's weights: `out[p]` sums the
/// weights of the words whose bit `p` is set, one addition per set bit. Cheaper than the byte tables when the words
/// have few bits set, as one-hot words do.
pub fn fold_set_bits(weights: &[F192], words: &[u64], out: &mut [F192; BLOCK]) {
    assert_eq!(weights.len(), words.len(), "a weight per word");
    add_set_bits(words.iter().copied().zip(weights.iter().copied()), out);
}

/// [`fold_set_bits`] from the suffix sums of the weights, `suffix[x] = sum_{y >= x} weights[y]`. Bit `p` of word `x`
/// is the sum of bit `p` of the differences `words[y] + words[y - 1]` for `y <= x` (with `words[-1] = 0`), so
/// `out[p]` sums `suffix[y]` over the differences whose bit `p` is set: one addition per bit that differs from the word
/// before. Cheaper than [`fold_set_bits`] for words that change slowly, such as counters.
pub fn fold_changed_bits(suffix: &[F192], words: &[u64], out: &mut [F192; BLOCK]) {
    assert_eq!(suffix.len(), words.len(), "a weight per word");
    let diffs = words.iter().scan(0, |prev, &w| Some(w ^ std::mem::replace(prev, w)));
    add_set_bits(diffs.zip(suffix.iter().copied()), out);
}

/// [`fold_set_bits`] by whichever of set bits and changed bits the words have fewer of, the suffix sums for the
/// changed bits summed as it goes.
pub fn fold_sparse_bits(weights: &[F192], words: &[u64], out: &mut [F192; BLOCK]) {
    assert_eq!(weights.len(), words.len(), "a weight per word");
    let (set, changed) = bit_counts(words);
    if set <= changed {
        return add_set_bits(words.iter().copied().zip(weights.iter().copied()), out);
    }
    // From the last word down, so the running sum of the weights is the suffix sum.
    let diffs = (0..words.len())
        .rev()
        .map(|x| words[x] ^ x.checked_sub(1).map_or(0, |y| words[y]));
    let suffix = weights.iter().rev().scan(F192::ZERO, |sum, &w| {
        *sum += w;
        Some(*sum)
    });
    add_set_bits(diffs.zip(suffix), out);
}

/// The words' set bits and the bits each changes from the word before (the first from zero), each summed.
pub fn bit_counts(words: &[u64]) -> (usize, usize) {
    let (mut set, mut changed, mut prev) = (0, 0, 0);
    for &w in words {
        set += w.count_ones() as usize;
        changed += (w ^ prev).count_ones() as usize;
        prev = w;
    }
    (set, changed)
}

/// `out[p]` sums the weights of the words whose bit `p` is set, over the `(word, weight)` pairs.
#[inline(always)]
fn add_set_bits(words: impl Iterator<Item = (u64, F192)>, out: &mut [F192; BLOCK]) {
    // Two banks, so neighbouring words that set the same bit do not wait on each other's addition.
    let mut banks = [[F192::ZERO; BLOCK]; 2];
    for (x, (word, w)) in words.enumerate() {
        let bank = &mut banks[x & 1];
        let mut bits = word;
        while bits != 0 {
            bank[bits.trailing_zeros() as usize] += w;
            bits &= bits - 1;
        }
    }
    for ((o, &a), &b) in out.iter_mut().zip(&banks[0]).zip(&banks[1]) {
        *o = a + b;
    }
}

#[cfg(any(
    test,
    not(all(
        target_arch = "x86_64",
        target_feature = "gfni",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi"
    ))
))]
/// One 256-entry subset-sum table per byte of a row: entry `[j][v]` sums the weights of the set bits of `v` at byte `j`.
///
/// A table is a cache line longer than its entries, so one entry of every table does not fall in one cache set: rows of
/// mostly zero bytes would otherwise evict each other's lines.
fn lookup_tables(weights: &[F192]) -> Vec<Table> {
    weights
        .as_chunks::<8>()
        .0
        .iter()
        .map(|w| {
            let mut sums: Table = [F192::ZERO; _];
            // Each entry adds its lowest set bit's weight to an entry already built.
            for v in 1..256usize {
                let low = v.isolate_lowest_one();
                sums[v] = sums[v ^ low] + w[low.trailing_zeros() as usize];
            }
            sums
        })
        .collect()
}

#[cfg(any(
    test,
    not(all(
        target_arch = "x86_64",
        target_feature = "gfni",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi"
    ))
))]
/// The fold of one row through the byte tables: one lookup and one XOR per byte.
#[inline(always)]
fn fold_row_lookup<const CHUNKS: usize>(tables: &[Table], row: &[u8; CHUNKS]) -> F192 {
    let tables: &[Table; CHUNKS] = tables.try_into().expect("one table per byte");
    row.iter().zip(tables).map(|(&v, sums)| sums[usize::from(v)]).sum()
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni")))]
use portable::Imp;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni",
    not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))
))]
use gfni256::Imp;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "gfni",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi"
))]
use gfni::Imp;

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "gfni",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi"
)))]
mod portable {
    use super::{BLOCK, F192, Table, fold_row_lookup, lookup_tables};

    /// The byte tables.
    #[derive(Clone, Debug)]
    pub(super) struct Imp {
        /// One subset-sum table per byte of a row.
        tables: Vec<Table>,
        /// The nibble tables of `avx2::fold_columns`.
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "gfni")))]
        nibbles: Vec<super::avx2::Nibbles>,
        /// The nibble tables of `neon::fold_columns`.
        #[cfg(target_arch = "aarch64")]
        nibbles: Vec<super::neon::Nibbles>,
    }

    impl Imp {
        pub(super) fn new(weights: &[F192]) -> Self {
            Self {
                tables: lookup_tables(weights),
                #[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "gfni")))]
                nibbles: super::nibble_tables(weights),
                #[cfg(target_arch = "aarch64")]
                nibbles: super::nibble_tables(weights),
            }
        }

        #[inline]
        pub(super) fn fold_block_pair<const A: usize, const B: usize>(
            &self,
            tail: &Self,
            head_rows: &[[u8; A]],
            tail_rows: &[[u8; B]],
            out: &mut [F192; BLOCK],
        ) {
            for ((o, head), tail_row) in out.iter_mut().zip(head_rows).zip(tail_rows) {
                *o = fold_row_lookup(&self.tables, head) + fold_row_lookup(&tail.tables, tail_row);
            }
            out[head_rows.len()..].fill(F192::ZERO);
        }

        // With AVX2 and GFNI the columns go through `gfni256`, which keeps these tables for rows only.
        #[cfg_attr(
            all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"),
            allow(dead_code)
        )]
        #[inline]
        pub(super) fn fold_columns<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS], out: &mut [F192; BLOCK]) {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "gfni")))]
            // SAFETY: AVX2 is enabled at compile time.
            return unsafe { super::avx2::fold_columns(&self.nibbles, cols, out) };
            #[cfg(target_arch = "aarch64")]
            // SAFETY: NEON is part of aarch64.
            return unsafe { super::neon::fold_columns(&self.nibbles, cols, out) };
            #[cfg(not(any(
                all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "gfni")),
                target_arch = "aarch64"
            )))]
            for (p, o) in out.iter_mut().enumerate() {
                *o = cols
                    .iter()
                    .zip(&self.tables)
                    .map(|(col, sums)| sums[usize::from(col[p])])
                    .sum();
            }
        }
    }
}

/// Entry `24 j + o`: the images of the low and the high nibble of input byte `j` in output byte `o`, each 16-entry
/// table repeated to fill `W` bytes.
#[cfg(any(
    all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "gfni")),
    target_arch = "aarch64"
))]
fn nibble_tables<const W: usize>(weights: &[F192]) -> Vec<[[u8; W]; 2]> {
    let byte = |w: &F192, o: usize| (w.to_limbs()[o / 8] >> (8 * (o % 8))) as u8;
    let mut out = Vec::with_capacity(3 * weights.len());
    for w in weights.as_chunks::<8>().0 {
        for o in 0..24 {
            out.push(std::array::from_fn(|half| {
                std::array::from_fn(|i| {
                    (0..4)
                        .filter(|t| (i % 16) >> t & 1 == 1)
                        .fold(0, |acc, t| acc ^ byte(&w[4 * half + t], o))
                })
            }));
        }
    }
    out
}

/// The GFNI fold's byte-matrix products as nibble lookups, for AVX2 without GFNI.
///
/// Output byte `o` of a row is `XOR_j A[j][o] * byte j`. A byte matrix applied to a byte is the sum of its
/// two nibbles' images, each one in-lane byte shuffle of a 16-entry table, 32 rows to a register.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "gfni")))]
mod avx2 {
    use core::arch::x86_64::*;

    use super::{BLOCK, F192};
    use crate::{load_at, store_at};

    /// [`super::nibble_tables`], each table in both 128-bit lanes.
    pub(super) type Nibbles = [[u8; 32]; 2];

    /// [`super::BitFold::fold_columns`]: per 32 rows and coefficient, eight output bytes summed over the
    /// input bytes, then transposed into words.
    #[inline]
    #[target_feature(enable = "avx2")]
    pub(super) fn fold_columns<const CHUNKS: usize>(
        tables: &[Nibbles],
        cols: &[[u8; BLOCK]; CHUNKS],
        out: &mut [F192; BLOCK],
    ) {
        assert_eq!(tables.len(), 24 * CHUNKS);
        let mask = _mm256_set1_epi8(0x0f);
        let mut words = [[0u64; BLOCK]; 3];
        for (k, words) in words.iter_mut().enumerate() {
            for h in 0..2 {
                let mut acc = [_mm256_setzero_si256(); 8];
                for (j, col) in cols.iter().enumerate() {
                    let v: __m256i = load_at(col, 32 * h);
                    let (lo, hi) = (
                        _mm256_and_si256(v, mask),
                        _mm256_and_si256(_mm256_srli_epi16::<4>(v), mask),
                    );
                    for (i, acc) in acc.iter_mut().enumerate() {
                        let t = &tables[24 * j + 8 * k + i];
                        let (tl, th): (__m256i, __m256i) = (load_at(&t[0], 0), load_at(&t[1], 0));
                        let image = _mm256_xor_si256(_mm256_shuffle_epi8(tl, lo), _mm256_shuffle_epi8(th, hi));
                        *acc = _mm256_xor_si256(*acc, image);
                    }
                }
                // Byte `p` of `acc[i]` is byte `i` of row `32 h + p`: three unpack stages make words.
                let pairs = |a: __m256i, b: __m256i| (_mm256_unpacklo_epi8(a, b), _mm256_unpackhi_epi8(a, b));
                let (l01, h01) = pairs(acc[0], acc[1]);
                let (l23, h23) = pairs(acc[2], acc[3]);
                let (l45, h45) = pairs(acc[4], acc[5]);
                let (l67, h67) = pairs(acc[6], acc[7]);
                // Lane 0 of a stage-one register holds rows `base..base + 8`, lane 1 the same rows plus 16.
                for (base, (a, b, c, d)) in [(0, (l01, l23, l45, l67)), (8, (h01, h23, h45, h67))] {
                    let quads = [
                        (base, _mm256_unpacklo_epi16(a, b), _mm256_unpacklo_epi16(c, d)),
                        (base + 4, _mm256_unpackhi_epi16(a, b), _mm256_unpackhi_epi16(c, d)),
                    ];
                    for (base, x, y) in quads {
                        for (base, w) in [
                            (base, _mm256_unpacklo_epi32(x, y)),
                            (base + 2, _mm256_unpackhi_epi32(x, y)),
                        ] {
                            let row = 32 * h + base;
                            store_at(words, row, _mm256_castsi256_si128(w));
                            store_at(words, row + 16, _mm256_extracti128_si256::<1>(w));
                        }
                    }
                }
            }
        }
        for (p, o) in out.iter_mut().enumerate() {
            *o = F192::new(words[0][p], words[1][p], words[2][p]);
        }
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "gfni",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi"
))]
mod gfni {
    //! The GFNI fold of 64 rows at a time.
    //!
    //! ```text
    //!     1. transpose   64 rows x CHUNKS bytes  ->  CHUNKS registers, register j = byte j of the 64 rows
    //!     2. multiply    out byte o += A[j][o] * (register j), one affine instruction for all 64 rows
    //!     3. transpose   24 registers of output bytes  ->  64 F192 values
    //! ```
    //!
    //! Both transposes are butterflies of two-register byte permutes.
    //!
    //! A stage swaps one bit of the byte offset inside a register with one bit of the register index.

    use core::arch::x86_64::*;
    use std::mem::MaybeUninit;
    use std::sync::LazyLock;

    use super::{BLOCK, F192};
    use crate::simd::{self, from_words, xor};

    /// Bytes of an F192.
    pub const OUT_BYTES: usize = 24;

    /// One butterfly stage: registers `z` and `z | zbit` exchange bytes through two permutes.
    ///
    /// The register bit `zbit` is a call argument, so a caller's constant loop unrolls into registers.
    #[derive(Clone, Copy, Debug)]
    struct Stage {
        /// Byte sources of the low register of each pair; bit 6 picks the high one.
        lo: [u8; 64],
        /// Byte sources of the high register of each pair.
        hi: [u8; 64],
    }

    impl Stage {
        /// Swap byte-offset bit `fbit` with the register bit, then permute each output by `sigma`.
        ///
        /// Output offset `f` takes the byte the plain swap leaves at offset `sigma(f)`.
        fn swap(fbit: usize, sigma: impl Fn(usize) -> usize) -> Self {
            // The plain swap: a byte keeps its offset except bit `fbit`, which trades places with the register bit.
            let lo = |f: usize| if f & fbit == 0 { f } else { 64 | (f ^ fbit) };
            let hi = |f: usize| if f & fbit == 0 { f | fbit } else { 64 | f };
            Self {
                lo: std::array::from_fn(|f| lo(sigma(f)) as u8),
                hi: std::array::from_fn(|f| hi(sigma(f)) as u8),
            }
        }

        #[inline]
        #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
        fn apply<const N: usize>(&self, zbit: usize, regs: &mut [__m512i; N]) {
            let (lo, hi) = (simd::load(&self.lo, 0), simd::load(&self.hi, 0));
            for z in (0..N).filter(|z| z & zbit == 0) {
                let (u, w) = (regs[z], regs[z | zbit]);
                regs[z] = _mm512_permutex2var_epi8(u, lo, w);
                regs[z | zbit] = _mm512_permutex2var_epi8(u, hi, w);
            }
        }
    }

    /// The input byte that register `r` holds after the input stages, for rows of `2^c` bytes: its bits are the
    /// register's bits from `c - 6` on, then those below.
    const fn byte_of_reg(c: usize, r: usize) -> usize {
        let skew = c.saturating_sub(6);
        (r >> skew) | ((r & ((1 << skew) - 1)) << (c - skew))
    }

    /// The value in qword `l` of output register `r`.
    const fn lane_value(r: usize, l: usize) -> usize {
        l | (r << 3)
    }

    /// Stages taking eight registers of one output coefficient, register = byte `o` and offset = value `p`, to qwords.
    ///
    /// Stage `s` swaps register bit `s` with the value bit that [`lane_value`] gives register bit `s`.
    /// The last stage then orders each register's offsets as qword = lane, byte = `o`.
    ///
    /// So register `r`, qword `l` is the coefficient of value `lane_value(r, l)`.
    static OUTPUT_STAGES: LazyLock<[Stage; 3]> = LazyLock::new(|| {
        [0, 1, 2].map(|s| {
            Stage::swap(lane_value(1 << s, 0), |f| {
                if s == 2 { lane_value(f & 7, f >> 3) } else { f }
            })
        })
    });

    /// The coefficient registers of 24 registers of output bytes, register `o` holding byte `o` of 64 values.
    ///
    /// Per coefficient, register `r` and qword `l` hold the coefficient of value `lane_value(r, l)`.
    #[inline(always)]
    fn coefficients(acc: &[__m512i; OUT_BYTES]) -> [[__m512i; 8]; 3] {
        let mut c: [[__m512i; 8]; 3] = std::array::from_fn(|i| std::array::from_fn(|o| acc[8 * i + o]));
        for (s, stage) in OUTPUT_STAGES.iter().enumerate() {
            // SAFETY: the module is compiled only with these target features enabled.
            c.iter_mut().for_each(|c| unsafe { stage.apply(1 << s, c) });
        }
        c
    }

    /// Store 24 registers of output bytes, register `o` holding byte `o` of 64 values, as those 64 values.
    ///
    /// # Safety
    ///
    /// The CPU must have the target features this function enables.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    pub fn store_f192(acc: &[__m512i; OUT_BYTES], out: &mut [F192; BLOCK]) {
        let [c0, c1, c2] = coefficients(acc);

        // Interleave the three coefficients of values 8k..8k+8 into 24 consecutive qwords.
        //
        //     zmm 0   c0 c1 c2 | c0 c1 c2 | c0 c1        values 0, 1, 2
        //     zmm 1   c2 | c0 c1 c2 | c0 c1 c2 | c0      values 2, 3, 4, 5
        //     zmm 2   c1 c2 | c0 c1 c2 | c0 c1 c2        values 5, 6, 7
        //
        // Indices 0..8 pick c0, 8..16 pick c1; the masked permute then drops c2 into its slots.
        let idx01 = [
            _mm512_setr_epi64(0, 8, 0, 1, 9, 0, 2, 10),
            _mm512_setr_epi64(0, 3, 11, 0, 4, 12, 0, 5),
            _mm512_setr_epi64(13, 0, 6, 14, 0, 7, 15, 0),
        ];
        let idx2 = [
            _mm512_setr_epi64(0, 0, 0, 0, 0, 1, 0, 0),
            _mm512_setr_epi64(2, 0, 0, 3, 0, 0, 4, 0),
            _mm512_setr_epi64(0, 5, 0, 0, 6, 0, 0, 7),
        ];
        let mask2: [__mmask8; 3] = [0b0010_0100, 0b0100_1001, 0b1001_0010];
        for (k, group) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            for i in 0..3 {
                let v = _mm512_permutex2var_epi64(c0[k], idx01[i], c1[k]);
                let v = _mm512_mask_permutexvar_epi64(v, mask2[i], idx2[i], c2[k]);
                simd::store(group, i, v);
            }
        }
    }

    /// Byte sources gathering byte `o` of eight weights into qword `o`, in reverse weight order.
    ///
    /// Output register `g`, qword `l`, byte `7 - s` takes byte `8g + l` of weight `s`, input byte `24 s + 8g + l`.
    ///
    /// Returns the two-register sources, the third-register sources, and the mask of bytes from the third.
    const fn gather_index(g: usize) -> ([u8; 64], [u8; 64], u64) {
        let (mut lo, mut hi, mut mask) = ([0u8; 64], [0u8; 64], 0u64);
        let mut p = 0;
        while p < 64 {
            let (l, s) = (p / 8, 7 - p % 8);
            let src = 24 * s + 8 * g + l;
            if src < 128 {
                lo[p] = src as u8;
            } else {
                hi[p] = (src - 128) as u8;
                mask |= 1 << p;
            }
            p += 1;
        }
        (lo, hi, mask)
    }

    /// The gathers of the three output registers.
    const GATHER: [([u8; 64], [u8; 64], u64); 3] = [gather_index(0), gather_index(1), gather_index(2)];

    /// The GFNI matrices of eight weights, one per output byte.
    ///
    /// Matrix `o` maps an input byte `x` to byte `o` of `sum_{s : bit s of x} w_s`.
    ///
    /// The affine instruction computes result bit `k` as the parity of `x` against matrix byte `7 - k`.
    /// So matrix byte `7 - k` has bit `s` set when bit `k` of byte `o` of `w_s` is set.
    ///
    /// ```text
    ///     1. gather     qword o  =  byte o of w_7, ..., w_0        (a byte transpose)
    ///     2. transpose  each qword as an 8x8 bit matrix           (an affine against the reversed identity)
    /// ```
    ///
    /// # Safety
    ///
    /// The CPU must have the target features this function enables.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    pub fn weight_matrices(w: &[F192; 8]) -> [u64; OUT_BYTES] {
        let v: [__m512i; 3] = std::array::from_fn(|i| simd::load(w, i));
        // Byte t of each qword is the unit vector 1 << (7 - t).
        let reversed_identity = _mm512_set1_epi64(0x0102_0408_1020_4080);
        let mut out = [0u64; OUT_BYTES];
        for (g, (lo, hi, mask)) in GATHER.iter().enumerate() {
            let q = _mm512_permutex2var_epi8(v[0], simd::load(lo, 0), v[1]);
            let q = _mm512_mask_permutexvar_epi8(q, *mask, simd::load(hi, 0), v[2]);
            simd::store(&mut out, g, _mm512_gf2p8affine_epi64_epi8::<0>(reversed_identity, q));
        }
        out
    }

    /// The stages `first..first + log2(TILE)` of the input transpose of `CHUNKS`-byte rows, one tile of `TILE` registers
    /// at a time: register `r` is read through `load` and written back to `regs`.
    ///
    /// A stage swaps offset bit `s` with register bit `s + skew`, so a group of stages exchanges within the tiles
    /// of registers that differ only in that group's register bits.
    #[inline(always)]
    fn stages<const CHUNKS: usize, const TILE: usize>(
        input: &[Stage],
        first: usize,
        load: impl Fn(usize) -> __m512i,
        dst: *mut __m512i,
    ) {
        let skew = CHUNKS.trailing_zeros().saturating_sub(6) as usize;
        let (low, bits) = (first + skew, TILE.trailing_zeros() as usize);
        for t in 0..CHUNKS / TILE {
            // The tile's register `k` is register `base | k << low`.
            let base = ((t >> low) << (low + bits)) | (t & ((1 << low) - 1));
            let mut tile: [__m512i; TILE] = std::array::from_fn(|k| load(base | k << low));
            for i in 0..bits {
                // SAFETY: the module is compiled only with these target features enabled.
                unsafe { input[first + i].apply(1 << i, &mut tile) };
            }
            for (k, r) in tile.into_iter().enumerate() {
                // SAFETY: every register index is below CHUNKS, and `dst` holds CHUNKS registers.
                unsafe { dst.add(base | k << low).write(r) };
            }
        }
    }

    /// Phase 2, from one register per input byte: every output byte accumulates one affine product per input register.
    ///
    /// With `PREFETCH`, `next` is the block that follows, and its cache lines load two per input register pair.
    /// The pass is affine-bound, so the next block's fetch hides behind it, where a burst before the pass stalled.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    fn accumulate_into<const N: usize, const PREFETCH: bool>(
        acc: &mut [__m512i; OUT_BYTES],
        regs: &[__m512i; N],
        matrices: &[[u64; OUT_BYTES]; N],
        next: *const u8,
    ) {
        for (i, (pair, m)) in regs
            .as_chunks::<2>()
            .0
            .iter()
            .zip(matrices.as_chunks::<2>().0)
            .enumerate()
        {
            if PREFETCH {
                // A prefetch past the end of the data is harmless.
                _mm_prefetch::<_MM_HINT_T0>(next.wrapping_add(128 * i).cast());
                _mm_prefetch::<_MM_HINT_T0>(next.wrapping_add(128 * i + 64).cast());
            }
            for o in 0..OUT_BYTES {
                let g0 = _mm512_gf2p8affine_epi64_epi8::<0>(pair[0], _mm512_set1_epi64(m[0][o] as i64));
                let g1 = _mm512_gf2p8affine_epi64_epi8::<0>(pair[1], _mm512_set1_epi64(m[1][o] as i64));
                acc[o] = _mm512_ternarylogic_epi64::<0x96>(acc[o], g0, g1);
            }
        }
    }

    /// Stages taking row-major rows of `2^c` bytes, 64 of them, to one register per input byte.
    fn input_stages(c: usize) -> Vec<Stage> {
        // Input address of a byte: bits 0..c are its byte j in the row, bits c..c+6 its row p.
        //
        //     in a register        offset = address bits 0..6     register = address bits 6..c+6
        //     after the stages     offset = p                     register = j, rotated when c > 6
        //
        // Stage s swaps offset bit s with register bit s + (c - 6 when c > 6).
        let n_stages = c.min(6);
        // Without a rotation, a short row leaves offset = (p high bits, then p low bits).
        let plain = |p: usize| {
            if c >= 6 {
                p
            } else {
                (p >> (6 - c)) | ((p & ((1 << (6 - c)) - 1)) << c)
            }
        };
        (0..n_stages)
            .map(|s| {
                let last = s + 1 == n_stages;
                Stage::swap(1 << s, |f| if last { plain(f) } else { f })
            })
            .collect()
    }

    /// The GFNI matrices and the input transpose.
    #[derive(Clone, Debug)]
    pub(super) struct Imp {
        /// `matrices[24 r + o]` maps register `r` of the input transpose to output byte `o`.
        matrices: Vec<u64>,
        /// Stages taking row-major bytes to one register per input byte.
        input: Vec<Stage>,
    }

    impl Imp {
        pub(super) fn new(weights: &[F192]) -> Self {
            let n_chunks = weights.len() / 8;
            let c = n_chunks.trailing_zeros() as usize;

            let bytes: &[[F192; 8]] = weights.as_chunks().0;
            // SAFETY: the module is compiled only with these target features enabled.
            let matrices = (0..n_chunks)
                .flat_map(|r| unsafe { weight_matrices(&bytes[byte_of_reg(c, r)]) })
                .collect();
            Self {
                matrices,
                input: input_stages(c),
            }
        }

        #[inline]
        pub(super) fn fold_block_pair<const A: usize, const B: usize>(
            &self,
            tail: &Self,
            head_rows: &[[u8; A]],
            tail_rows: &[[u8; B]],
            out: &mut [F192; BLOCK],
        ) {
            let (mut acc, tail_acc) = (self.accumulate_rows(head_rows), tail.accumulate_rows(tail_rows));
            acc.iter_mut().zip(&tail_acc).for_each(|(a, t)| *a = xor(*a, *t));
            // SAFETY: the module is compiled only with these target features enabled.
            unsafe { store_f192(&acc, out) };
        }

        /// Phases 1 and 2 of up to 64 rows: 24 registers of output bytes.
        #[inline(always)]
        fn accumulate_rows<const CHUNKS: usize>(&self, rows: &[[u8; CHUNKS]]) -> [__m512i; OUT_BYTES] {
            // The block that follows, for the prefetch.
            let next = rows.as_ptr().wrapping_add(BLOCK).cast();
            // A short block folds from a zero-padded copy.
            if rows.len() < BLOCK {
                let mut padded = [[0u8; CHUNKS]; BLOCK];
                padded[..rows.len()].copy_from_slice(rows);
                return self.fold_full::<CHUNKS>(&padded, next);
            }
            self.fold_full::<CHUNKS>(rows.try_into().expect("a full block"), next)
        }

        #[inline(always)]
        fn fold_full<const CHUNKS: usize>(
            &self,
            rows: &[[u8; CHUNKS]; BLOCK],
            next: *const u8,
        ) -> [__m512i; OUT_BYTES] {
            // Every register is written below only when at least one stage runs.
            const { assert!(CHUNKS.is_power_of_two() && CHUNKS >= 8, "a row is 8 to 128 bytes") };
            // Phase 1: CHUNKS registers of 64 bytes, row-major, then one register per input byte.
            let mut regs = MaybeUninit::<[__m512i; CHUNKS]>::uninit();
            let dst = regs.as_mut_ptr().cast::<__m512i>();
            let c = CHUNKS.trailing_zeros() as usize;
            // Stages run in groups of up to three, each group on tiles of registers that stay in registers.
            // The first group reads the rows, the next ones the registers the previous group wrote.
            let mut from = rows.as_ptr().cast::<__m512i>();
            for first in (0..c.min(6)).step_by(3) {
                // SAFETY: `from` holds CHUNKS registers, the rows or what the previous group wrote.
                let load = |r: usize| unsafe { from.add(r).read_unaligned() };
                match c.min(6) - first {
                    1 => stages::<CHUNKS, 2>(&self.input, first, load, dst),
                    2 => stages::<CHUNKS, 4>(&self.input, first, load, dst),
                    _ => stages::<CHUNKS, 8>(&self.input, first, load, dst),
                }
                from = dst;
            }
            // SAFETY: the first group wrote every register.
            self.accumulate::<CHUNKS, true>(unsafe { regs.assume_init_ref() }, next)
        }

        #[inline]
        pub(super) fn fold_columns<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS], out: &mut [F192; BLOCK]) {
            // SAFETY: the module is compiled only with these target features enabled.
            unsafe { store_f192(&self.fold_columns_full::<CHUNKS>(cols), out) }
        }

        #[inline]
        #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
        fn fold_columns_full<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS]) -> [__m512i; OUT_BYTES] {
            let c = CHUNKS.trailing_zeros() as usize;
            let regs: [__m512i; CHUNKS] = std::array::from_fn(|r| simd::load(&cols[byte_of_reg(c, r)], 0));
            self.accumulate::<CHUNKS, false>(&regs, std::ptr::null())
        }

        /// Phase 2 of the block, from one register per input byte: 24 registers of output bytes.
        ///
        /// With `PREFETCH`, `next` is the block that follows (see [`accumulate_into`]).
        #[inline(always)]
        fn accumulate<const CHUNKS: usize, const PREFETCH: bool>(
            &self,
            regs: &[__m512i; CHUNKS],
            next: *const u8,
        ) -> [__m512i; OUT_BYTES] {
            let mut acc = [from_words([0; 8]); OUT_BYTES];
            let matrices = self.matrices.as_chunks::<OUT_BYTES>().0;
            // SAFETY: the module is compiled only with these target features enabled.
            unsafe {
                accumulate_into::<CHUNKS, PREFETCH>(
                    &mut acc,
                    regs,
                    matrices.try_into().expect("a matrix per register"),
                    next,
                );
            }
            acc
        }
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni",
    not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))
))]
mod gfni256 {
    //! The GFNI fold on 256-bit registers (AVX2 and GFNI, without the AVX-512 kernel's byte permutes), for
    //! [`super::BitFold::fold_columns`], whose rows already come as byte columns:
    //!
    //! ```text
    //!     per 32 rows:  out byte o  +=  A[j][o] * (column j),  one affine instruction per column and output byte
    //!                   then a byte transpose of the 24 output-byte registers into 32 F192 values
    //! ```
    //!
    //! Sixteen registers hold eight accumulators at a time, so the columns are read three times. The row-major
    //! [`super::BitFold::fold_block_pair`] keeps the byte tables.

    use core::arch::x86_64::*;

    use super::{BLOCK, F192};

    /// Bytes of an F192.
    const OUT_BYTES: usize = 24;

    /// The GFNI matrices, and the byte tables for the row-major fold.
    #[derive(Clone, Debug)]
    pub(super) struct Imp {
        /// `matrices[j][o]` maps byte `j` of a row to byte `o` of its weights' sum.
        matrices: Vec<[u64; OUT_BYTES]>,
        /// The byte tables of the row-major fold.
        lookup: super::portable::Imp,
    }

    /// Byte `o` of a weight.
    fn byte(w: F192, o: usize) -> u8 {
        (w.to_limbs()[o / 8] >> (8 * (o % 8))) as u8
    }

    /// The four words of a register.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn words(v: __m256i) -> [u64; 4] {
        let mut out = [0u64; 4];
        crate::store_at(&mut out, 0, v);
        out
    }

    impl Imp {
        pub(super) fn new(weights: &[F192]) -> Self {
            // The affine instruction reads result bit `k` off matrix byte `7 - k`: its bit `s` is bit `k` of byte `o`
            // of the weight of bit `s` of the input byte.
            let matrices = weights
                .as_chunks::<8>()
                .0
                .iter()
                .map(|w| {
                    std::array::from_fn(|o| {
                        (0..8).fold(0u64, |m, k| {
                            let row = (0..8).fold(0u8, |row, s| row | (byte(w[s], o) >> k & 1) << s);
                            m | u64::from(row) << (8 * (7 - k))
                        })
                    })
                })
                .collect();
            Self {
                matrices,
                lookup: super::portable::Imp::new(weights),
            }
        }

        #[inline]
        pub(super) fn fold_block_pair<const A: usize, const B: usize>(
            &self,
            tail: &Self,
            head_rows: &[[u8; A]],
            tail_rows: &[[u8; B]],
            out: &mut [F192; BLOCK],
        ) {
            self.lookup.fold_block_pair(&tail.lookup, head_rows, tail_rows, out);
        }

        #[inline]
        pub(super) fn fold_columns<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS], out: &mut [F192; BLOCK]) {
            assert_eq!(self.matrices.len(), CHUNKS);
            // SAFETY: AVX2 and GFNI are enabled at compile time (the module's cfg).
            unsafe { self.fold_columns_avx2(cols, out) }
        }

        #[target_feature(enable = "avx2", enable = "gfni")]
        fn fold_columns_avx2<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS], out: &mut [F192; BLOCK]) {
            let mats: &[[u64; OUT_BYTES]; CHUNKS] = self.matrices.as_slice().try_into().expect("one per byte");
            for half in 0..2 {
                // Column `j`'s bytes of rows `32 half ..`.
                let col = |j: usize| -> __m256i { crate::load_at(&cols[j], 32 * half) };
                let mut acc = [_mm256_setzero_si256(); OUT_BYTES];
                for o0 in (0..OUT_BYTES).step_by(8) {
                    let mut a8 = [_mm256_setzero_si256(); 8];
                    for (j, m) in mats.iter().enumerate() {
                        let x = col(j);
                        for (o, a) in a8.iter_mut().enumerate() {
                            let g = _mm256_gf2p8affine_epi64_epi8::<0>(x, _mm256_set1_epi64x(m[o0 + o] as i64));
                            *a = _mm256_xor_si256(*a, g);
                        }
                    }
                    acc[o0..o0 + 8].copy_from_slice(&a8);
                }
                // acc[o] byte 16 l + p is byte o of row 32 half + 16 l + p.
                let mut lo: [__m256i; 16] = std::array::from_fn(|o| acc[o]);
                let mut hi: [__m256i; 16] =
                    std::array::from_fn(|o| if o < 8 { acc[16 + o] } else { _mm256_setzero_si256() });
                crate::bits::transpose_bytes16x16_per_lane256(&mut lo);
                crate::bits::transpose_bytes16x16_per_lane256(&mut hi);
                for k in 0..16 {
                    for l in 0..2 {
                        let (v, w) = (words(lo[k]), words(hi[k]));
                        out[32 * half + 16 * l + k] = F192::new(v[2 * l], v[2 * l + 1], w[2 * l]);
                    }
                }
            }
        }
    }
}

/// The GFNI fold's byte-matrix products as nibble lookups on NEON, as `avx2` does them.
#[cfg(target_arch = "aarch64")]
mod neon {
    use core::arch::aarch64::*;

    use super::{BLOCK, F192};

    /// An entry of [`super::nibble_tables`].
    pub(super) type Nibbles = [[u8; 16]; 2];

    /// [`super::BitFold::fold_columns`]: per 32 rows and coefficient, eight output bytes summed over the input bytes,
    /// sixteen rows to a register, then gathered into words.
    ///
    /// # Safety
    /// NEON must be available, as it is on every aarch64 target.
    #[inline]
    pub(super) unsafe fn fold_columns<const CHUNKS: usize>(
        tables: &[Nibbles],
        cols: &[[u8; BLOCK]; CHUNKS],
        out: &mut [F192; BLOCK],
    ) {
        assert_eq!(tables.len(), 24 * CHUNKS);
        // `bytes[o][p]`: byte `o` of row `p`'s sum.
        let mut bytes = [[0u8; BLOCK]; 24];
        // SAFETY: NEON is available (the contract), and every load and store stays inside its 16- or 64-byte array.
        unsafe {
            let mask = vdupq_n_u8(0x0f);
            for k in 0..3 {
                for h in 0..2 {
                    let mut acc = [[vdupq_n_u8(0); 2]; 8];
                    for (col, tables) in cols.iter().zip(tables.as_chunks::<24>().0) {
                        let v = [vld1q_u8(col[32 * h..].as_ptr()), vld1q_u8(col[32 * h + 16..].as_ptr())];
                        let (lo, hi) = (v.map(|v| vandq_u8(v, mask)), v.map(|v| vshrq_n_u8::<4>(v)));
                        for (acc, t) in acc.iter_mut().zip(&tables[8 * k..8 * k + 8]) {
                            let (tl, th) = (vld1q_u8(t[0].as_ptr()), vld1q_u8(t[1].as_ptr()));
                            for ((acc, &lo), &hi) in acc.iter_mut().zip(&lo).zip(&hi) {
                                *acc = veorq_u8(*acc, veorq_u8(vqtbl1q_u8(tl, lo), vqtbl1q_u8(th, hi)));
                            }
                        }
                    }
                    for (i, acc) in acc.iter().enumerate() {
                        let row = &mut bytes[8 * k + i][32 * h..];
                        vst1q_u8(row.as_mut_ptr(), acc[0]);
                        vst1q_u8(row[16..].as_mut_ptr(), acc[1]);
                    }
                }
            }
        }
        for (p, o) in out.iter_mut().enumerate() {
            let limb = |k: usize| u64::from_le_bytes(std::array::from_fn(|i| bytes[8 * k + i][p]));
            *o = F192::new(limb(0), limb(1), limb(2));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// Every row width against the byte-table fold, the rows given as byte columns.
    #[test]
    fn fold_columns_matches_lookup() {
        fn check<const CHUNKS: usize>(rng: &mut impl Rng) {
            let weights: Vec<F192> = (0..8 * CHUNKS).map(|_| rng.random()).collect();
            let (fold, tables) = (BitFold::new(&weights), lookup_tables(&weights));
            let rows: Vec<[u8; CHUNKS]> = (0..BLOCK).map(|_| rng.random()).collect();
            let cols: [[u8; BLOCK]; CHUNKS] = std::array::from_fn(|j| std::array::from_fn(|p| rows[p][j]));
            let mut out = [F192::ZERO; BLOCK];
            fold.fold_columns(&cols, &mut out);
            for (p, row) in rows.iter().enumerate() {
                assert_eq!(out[p], fold_row_lookup(&tables, row), "CHUNKS={CHUNKS}, row {p}");
            }
        }
        let mut rng = StdRng::seed_from_u64(0xB17_F01D);
        check::<8>(&mut rng);
        check::<16>(&mut rng);
        check::<32>(&mut rng);
        check::<64>(&mut rng);
        check::<128>(&mut rng);
    }

    /// The set-bit fold of words against the table fold of their transpose, for sparse and dense words.
    #[test]
    fn fold_set_bits_matches_fold_columns() {
        let mut rng = StdRng::seed_from_u64(0x5E7_B175);
        let weights: Vec<F192> = (0..1024).map(|_| rng.random()).collect();
        let fold = BitFold::new(&weights);
        for dense in [false, true] {
            let words: Vec<u64> = (0..1024)
                .map(|_| match dense {
                    true => rng.random::<u64>(),
                    false => (0..7).fold(0, |w, i| w | 1 << (8 * i + rng.random::<u32>() % 8)),
                })
                .collect();
            let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let cols: [[u8; BLOCK]; 128] = std::array::from_fn(|j| {
                let mut col = [0u8; BLOCK];
                crate::bits::bit_transpose_64bytes(bytes[64 * j..][..64].try_into().unwrap(), &mut col);
                col
            });
            let (mut want, mut got) = ([F192::ZERO; BLOCK], [F192::ZERO; BLOCK]);
            fold.fold_columns(&cols, &mut want);
            fold_set_bits(&weights, &words, &mut got);
            assert_eq!(got, want, "dense {dense}");
            let suffix: Vec<F192> = weights
                .iter()
                .rev()
                .scan(F192::ZERO, |sum, &w| {
                    *sum += w;
                    Some(*sum)
                })
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect();
            fold_changed_bits(&suffix, &words, &mut got);
            assert_eq!(got, want, "changed bits, dense {dense}");
            fold_sparse_bits(&weights, &words, &mut got);
            assert_eq!(got, want, "sparse bits, dense {dense}");
            // A counter changes few bits per word, so the changed bits win.
            let counter: Vec<u64> = (0..1024u64).map(|x| x + 77).collect();
            assert!(bit_counts(&counter).1 < bit_counts(&counter).0);
            fold_set_bits(&weights, &counter, &mut want);
            fold_sparse_bits(&weights, &counter, &mut got);
            assert_eq!(got, want, "sparse bits of a counter");
        }
    }

    /// Two runs of bytes against the byte-table folds of each, full and short blocks.
    #[test]
    fn fold_block_pair_matches_lookup() {
        let mut rng = StdRng::seed_from_u64(0x0009_A12B);
        let weights: Vec<F192> = (0..192).map(|_| rng.random()).collect();
        let (head, tail) = (BitFold::new(&weights[..128]), BitFold::new(&weights[128..]));
        let (head_tables, tail_tables) = (lookup_tables(&weights[..128]), lookup_tables(&weights[128..]));
        for len in [BLOCK, 5] {
            let head_rows: Vec<[u8; 16]> = (0..len).map(|_| rng.random()).collect();
            let tail_rows: Vec<[u8; 8]> = (0..len).map(|_| rng.random()).collect();
            let mut out = [F192::ZERO; BLOCK];
            head.fold_block_pair(&tail, &head_rows, &tail_rows, &mut out);
            for p in 0..len {
                let want = fold_row_lookup(&head_tables, &head_rows[p]) + fold_row_lookup(&tail_tables, &tail_rows[p]);
                assert_eq!(out[p], want, "len={len}, row {p}");
            }
        }
    }

    /// The byte tables against the definition: the sum of the weights of the set bits.
    #[test]
    fn lookup_matches_definition() {
        let mut rng = StdRng::seed_from_u64(0x5E7_B175);
        let weights: Vec<F192> = (0..64).map(|_| rng.random()).collect();
        let tables = lookup_tables(&weights);
        for _ in 0..64 {
            let row: [u8; 8] = rng.random();
            // Bit s of the row is bit s % 8 of byte s / 8.
            let direct = (0..64)
                .filter(|s| (row[s / 8] >> (s % 8)) & 1 == 1)
                .map(|s| weights[s])
                .sum();
            assert_eq!(fold_row_lookup(&tables, &row), direct, "row={row:02x?}");
        }
    }
}
