//! The register kernels on NEON with PMULL: the AVX2 ones at 128 bits, two lanes a vector.
//!
//! - A row group's rows are loaded once a chunk, and its butterflies run on registers.
//! - The two products of a vector share one reduction (see [`mul_xor`]).

use core::arch::aarch64::*;

use primitives::field::F64;
use primitives::field::gf2_64::R64;
use primitives::field::gf2_64::aarch64::{pmull_hi_asm, pmull_lo_asm};
use primitives::field::neon::xor3_u64;
use primitives::{load_at, store_at};

use crate::ntt::kernels::fused_rows;

/// Two-lane vectors of every row that a register kernel keeps in flight: a radix-8 group holds 16 of the 32 vector
/// registers, the products' temporaries the rest.
const LANE_VECTORS: usize = 2;

/// A broadcast twiddle, and whether it is zero: the butterfly is then `v' = v + u`, with no product.
pub(super) type Twiddle = (uint64x2_t, bool);

/// The vectors of `N` rows held in registers: `v[row][k]` is vector `k` of the row.
pub(super) type RowVectors<const N: usize> = [[uint64x2_t; LANE_VECTORS]; N];

#[inline(always)]
fn xor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
    // SAFETY: NEON is in the aarch64 baseline, and `xor3_u64` takes EOR3 only where the build enables sha3.
    unsafe { xor3_u64(a, b, c) }
}

/// `u ^ v * tw` in both lanes: two PMULLs, then one reduction of both products, by shifts on Apple silicon and by a
/// table lookup elsewhere ([`reduce_pair_tbl`]).
///
/// The products `p0 = v0 * t`, `p1 = v1 * t` are 128 bits: low words `L`, high words `H` (degree at most 62).
/// With `x^64 = x^4 + x^3 + x + 1`, `H x^64 = H + H x + H x^3 + H x^4` overflows by `O = (H >> 60) ^ (H >> 61)`
/// (degree at most 2), whose own fold fits a word: so `H x^64 = trunc(G * 0x1B)` with `G = H ^ O`, and
///
/// ```text
///     v * t = L ^ G ^ (G << 1) ^ (G << 3) ^ (G << 4),   G = H ^ (H >> 60) ^ (H >> 61)
/// ```
#[inline]
#[target_feature(enable = "neon,aes")]
pub(super) fn mul_xor(u: uint64x2_t, v: uint64x2_t, tw: uint64x2_t) -> uint64x2_t {
    // SAFETY: the function carries the aes target feature.
    let (p0, p1) = unsafe { (pmull_lo_asm(v, tw), pmull_hi_asm(v, tw)) };
    if !cfg!(target_vendor = "apple") {
        let (low, over) = reduce_pair_tbl(p0, p1);
        return xor3(u, low, over);
    }
    let (l, h) = (vzip1q_u64(p0, p1), vzip2q_u64(p0, p1));
    let g = xor3(h, vshrq_n_u64::<60>(h), vshrq_n_u64::<61>(h));
    let r = xor3(u, l, g);
    let r = xor3(r, vshlq_n_u64::<1>(g), vshlq_n_u64::<3>(g));
    veorq_u64(r, vshlq_n_u64::<4>(g))
}

/// `[reduce(p0), reduce(p1)]` of two 128-bit products `p_i = H_i x^64 + L_i` (`H_i` of degree at most 62), as two
/// vectors to add, in seven instructions:
///
/// ```text
///     q_i = H_i * 0x1B = O_i x^64 + M_i     PMULL2 reads the high lanes: no zip before it; O_i < 8
///     reduce(p_i) = L_i ^ M_i ^ O_i * 0x1B   O_i * 0x1B < 2^7, one byte: a TBL lookup
/// ```
#[inline]
#[target_feature(enable = "neon,aes")]
fn reduce_pair_tbl(p0: uint64x2_t, p1: uint64x2_t) -> (uint64x2_t, uint64x2_t) {
    /// `x * 0x1B` carry-less, for `x < 8`, and zero past them, so the zero bytes of `O` look up zero.
    const TIMES_R: [u8; 16] = [0x00, 0x1B, 0x36, 0x2D, 0x6C, 0x77, 0x5A, 0x41, 0, 0, 0, 0, 0, 0, 0, 0];
    let r = vdupq_n_u64(R64);
    // SAFETY: the function carries the aes target feature.
    let (q0, q1) = unsafe { (pmull_hi_asm(p0, r), pmull_hi_asm(p1, r)) };
    let low = vzip1q_u64(veorq_u64(p0, q0), veorq_u64(p1, q1));
    let over = vreinterpretq_u8_u64(vzip2q_u64(q0, q1));
    // SAFETY: the table is 16 readable bytes.
    let table = unsafe { vld1q_u8(TIMES_R.as_ptr()) };
    (low, vreinterpretq_u64_u8(vqtbl1q_u8(table, over)))
}

/// Butterfly rows `top` and `bot` of every vector in flight.
#[inline]
#[target_feature(enable = "neon,aes")]
pub(super) fn butterfly_regs<const N: usize>(v: &mut RowVectors<N>, top: usize, bot: usize, (tw, zero): Twiddle) {
    for k in 0..LANE_VECTORS {
        let (u, w) = (v[top][k], v[bot][k]);
        let new_u = if zero { u } else { mul_xor(u, w, tw) };
        v[top][k] = new_u;
        v[bot][k] = veorq_u64(w, new_u);
    }
}

/// The sweep of [`fused_rows`] with `kernel` on registers, [`LANE_VECTORS`] two-lane vectors of every row at a time.
/// The lanes past the last whole chunk go to `tail`, on the rows' ends.
#[inline]
#[target_feature(enable = "neon,aes")]
pub(super) fn fused_sweep<const N: usize, const T: usize>(
    block: &mut [F64],
    src: Option<&[F64]>,
    stride_rows: usize,
    num_ntts: usize,
    zero: u64,
    twiddles: &[F64; T],
    kernel: impl Fn(&mut RowVectors<N>, &[Twiddle; T]),
    tail: impl Fn(Option<[&[F64]; N]>, &mut [&mut [F64]; N]),
) {
    const CHUNK: usize = 2 * LANE_VECTORS;
    const ONES: u64 = (1 << CHUNK) - 1;
    let tw = twiddles.map(|t| (vdupq_n_u64(t.0), t == F64::ZERO));
    let whole = num_ntts / CHUNK * CHUNK;
    fused_rows::<N>(block, src, stride_rows, num_ntts, |src, rows| {
        for lane in (0..whole).step_by(CHUNK) {
            // The chunk of every row, as arrays: the loads and stores below need no bounds check of their own.
            let chunks: [&mut [F64; CHUNK]; N] = rows
                .each_mut()
                .map(|row| (&mut row[lane..lane + CHUNK]).try_into().unwrap());
            // Words known zero stay zero: left alone in place, written as zeros over a copy.
            if lane + CHUNK <= 64 && (zero >> lane) & ONES == ONES {
                if src.is_some() {
                    for chunk in chunks {
                        for k in 0..LANE_VECTORS {
                            store_at(chunk, 2 * k, vdupq_n_u64(0));
                        }
                    }
                }
                continue;
            }
            let mut v: RowVectors<N> = match &src {
                Some(src) => std::array::from_fn(|i| {
                    let from: &[F64; CHUNK] = src[i][lane..lane + CHUNK].try_into().unwrap();
                    std::array::from_fn(|k| load_at(from, 2 * k))
                }),
                None => std::array::from_fn(|i| std::array::from_fn(|k| load_at(&*chunks[i], 2 * k))),
            };
            kernel(&mut v, &tw);
            for i in 0..N {
                for k in 0..LANE_VECTORS {
                    store_at(chunks[i], 2 * k, v[i][k]);
                }
            }
        }
        if whole < num_ntts {
            let mut ends = rows.each_mut().map(|row| &mut row[whole..]);
            tail(src.map(|src| src.map(|row| &row[whole..])), &mut ends);
        }
    });
}
