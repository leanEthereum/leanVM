//! The lane-major message: its transpose, and the stage a gathered first pass fills from it.

use std::mem::MaybeUninit;
use std::ops::Range;

use primitives::field::F64;
use primitives::stream::Stream;

use super::scratch::with_scratch;
use super::scratch::{PREFETCH_ROWS, prefetch};
use super::source::Lanes;
use super::window::STREAM_MIN_WORDS;

/// Transpose a lane-major message into the row-major order the encodes read.
///
/// # Layout
///
/// ```text
///     input, lane-major:   [ block 0 | block 1 | ... | block n-1 ]   each 2^log_rows words
///     output, row-major:   row x = [ block 0 word x, ..., block n-1 word x, 0, ..., 0 ]
/// ```
///
/// - A row is `row_words >= n` words: the last `row_words - n` lanes are zero padding.
/// - Any lane count works: a commitment encodes only the lanes that carry data, and a caller pads
///   the row to the vector width.
///
/// # Performance
///
/// - Rows are handled one tile at a time.
/// - Each lane adds a contiguous burst of words to an L1-resident tile.
/// - The finished tile goes out as one contiguous run.
/// - That keeps an n-way gather at a `2^log_rows` stride near memory bandwidth.
pub(super) fn transpose_lane_major(out: &mut [MaybeUninit<F64>], lanes: &Lanes<'_>, row_words: usize, log_rows: usize) {
    let (rows, n_lanes) = (1usize << log_rows, lanes.n_lanes);
    assert!(n_lanes > 0, "a commitment needs at least one lane");
    assert!(n_lanes <= row_words, "a row holds its lanes");
    assert_eq!(lanes.rows, rows, "lane blocks of 2^log_rows words");
    assert_eq!(out.len(), row_words * rows, "the output is whole padded rows");

    /// Words per cache-resident row tile.
    const TILE_WORDS: usize = 4096;
    assert!(row_words <= TILE_WORDS, "a codeword row must fit the transpose tile");
    // Largest power-of-two row count whose tile fits: both it and `rows` are then
    // powers of two, so the tiles cover every row. They have to: this is the sole
    // initializer of an uninitialized codeword's message region, and a truncating
    // tile count would leave the tail reading the previous phase's plausible bytes,
    // whose symptom is a proof that stops verifying rather than a crash.
    let tile_rows = (1usize << (TILE_WORDS / row_words).ilog2()).min(rows);
    assert_eq!(rows % tile_rows, 0, "row tiles must cover every row");

    // Nothing reads the output back before a buffer this large is evicted.
    let stream = out.len() >= STREAM_MIN_WORDS;
    parallel::chunks_mut(out, tile_rows * row_words, |t, out_tile| {
        with_scratch(out_tile.len(), |tile| {
            // First message row this tile covers.
            let r0 = t * tile_rows;
            // Fill the tile column by column: lane `lane` takes every `row_words`-th word.
            for lane in 0..row_words {
                let slots = tile[lane..].iter_mut().step_by(row_words);
                if lane >= n_lanes {
                    slots.for_each(|slot| *slot = F64::ZERO);
                } else {
                    let src = &lanes.words[lanes.start(lane) + r0..][..tile_rows];
                    for (slot, &word) in slots.zip(src) {
                        *slot = word;
                    }
                }
            }
            // Write the finished tile out as one contiguous run.
            if stream {
                // SAFETY: the region drops at the end of this statement, before anything else accesses what it copies.
                unsafe { Stream::new() }.copy(out_tile, tile);
            } else {
                out_tile.write_copy_of_slice(tile);
            }
        });
    });
}

/// Residues a lane-major first pass takes at once, as a log: one cache line of a lane block.
pub(super) const LOG_BATCH: usize = 3;
pub(super) const BATCH: usize = 1 << LOG_BATCH;

/// Whether a task of a pass over a lane-major message takes one octet of lanes of a batch of residues, not every
/// octet: on aarch64, where small tasks let the last ones end together on cores of unequal speeds.
const SPLIT_OCTETS: bool = cfg!(target_arch = "aarch64");

/// The tasks of a pass over `batches` batches of residues of a lane-major message, of `octets` octets of lanes each.
pub(super) fn octet_tasks(batches: usize, octets: usize) -> usize {
    if SPLIT_OCTETS { batches * octets } else { batches }
}

/// The octets and batches of tasks `lo..hi` of [`octet_tasks`] in two nested loops: each value of the outer loop
/// with its range of the inner loop. The outer loop takes the batches if `batches_outer`, else the octets.
///
/// - Without [`SPLIT_OCTETS`], task `k` is batch `k` with every octet.
/// - With it, task `k` is octet `k / batches` of batch `k % batches`, and the tasks come in order: with the batches
///   outer, each value of the outer loop has a range of one octet.
pub(super) fn octet_runs(
    lo: usize,
    hi: usize,
    batches: usize,
    octets: usize,
    batches_outer: bool,
) -> impl Iterator<Item = (usize, Range<usize>)> {
    let outer = match (SPLIT_OCTETS, batches_outer) {
        (_, true) => lo..hi,
        (true, false) => lo / batches..hi.div_ceil(batches),
        (false, false) => 0..octets,
    };
    outer.map(move |o| match (SPLIT_OCTETS, batches_outer) {
        (true, true) => (o % batches, o / batches..o / batches + 1),
        (true, false) => (o, lo.saturating_sub(o * batches)..batches.min(hi - o * batches)),
        (false, true) => (o, 0..octets),
        (false, false) => (o, lo..hi),
    })
}

/// The transpose of a lane-major message through a stage, for one gathered pass.
///
/// - It owns the message and the geometry of the fill: the step and the message rows.
/// - [`Stage::fill`] moves one octet of lanes of a batch of residues into a stage buffer.
/// - A task fills the stage, then each block of the pass transforms a copy of it.
pub(super) struct Stage<'a> {
    lanes: Lanes<'a>,
    log_step: usize,
    msg_rows: usize,
}

impl<'a> Stage<'a> {
    /// The stage of a pass whose groups are `2^log_step` rows apart, over `lanes` of `msg_rows` rows each.
    pub(super) fn new(lanes: Lanes<'a>, log_step: usize, msg_rows: usize) -> Self {
        Self {
            lanes,
            log_step,
            msg_rows,
        }
    }

    /// Whether [`Stage::fill`] of these residues and octet would write only zeros, by the lanes' shapes.
    pub(super) fn zero(&self, t0: usize, octet: usize) -> bool {
        let Lanes { n_lanes, shapes, .. } = self.lanes;
        !shapes.is_empty()
            && (8 * octet..8 * octet + 8)
                .all(|w| w >= n_lanes || !shapes[w].allows_residues(t0, BATCH, 1 << self.log_step, self.msg_rows))
    }

    /// Transpose one octet of lanes of a batch of [`BATCH`] consecutive residues from `t0` into `stage`.
    ///
    /// - Message row `j` is `msg_rows` words apart per lane block, and word `w` of a row is lane block `w` of the
    ///   message, or zero past the last one.
    /// - Residue `t0 + s` takes rows `t0 + s + i * step` for `i < rows`, `step = 2^log_step`.
    /// - The octet is lanes `8 * octet..8 * octet + 8`. Together with the residues, they are 64 lanes of one transform.
    /// - `stage` has `rows` rows of 64 words.
    ///   Lane `8 * octet + k` of row `t0 + s + i * step` is word `(i * BATCH + s) * 8 + k`.
    /// - One tile is 8 words of 8 lane blocks, so each 64 byte line of a lane block is read once, whole.
    #[inline]
    pub(super) fn fill(&self, stage: &mut [F64], t0: usize, octet: usize) {
        let Self {
            lanes,
            log_step,
            msg_rows,
        } = *self;
        // SAFETY: AVX-512F is enabled at compile time.
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        unsafe {
            fill_stage_tiles(stage, &lanes, t0, log_step, msg_rows, octet)
        }
        // SAFETY: AVX2 is enabled at compile time.
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f")))]
        unsafe {
            fill_stage_tiles(stage, &lanes, t0, log_step, msg_rows, octet)
        }
        #[cfg(not(any(
            all(target_arch = "x86_64", target_feature = "avx512f"),
            all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f"))
        )))]
        fill_stage_tiles(stage, &lanes, t0, log_step, msg_rows, octet);
    }
}

/// [`Stage::fill`], a target-feature function where AVX-512 or AVX2 is enabled, so its tiles move through registers.
#[cfg_attr(
    all(target_arch = "x86_64", target_feature = "avx512f"),
    target_feature(enable = "avx512f"),
    inline
)]
#[cfg_attr(
    all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f")),
    target_feature(enable = "avx2"),
    inline
)]
fn fill_stage_tiles(stage: &mut [F64], lanes: &Lanes<'_>, t0: usize, log_step: usize, msg_rows: usize, octet: usize) {
    let rows = stage.len() / (BATCH * 8);
    if rows == 0 {
        return;
    }
    let n_lanes = lanes.n_lanes;
    assert_eq!(stage.len(), rows * BATCH * 8);
    assert!(t0 + ((rows - 1) << log_step) + 8 <= msg_rows && msg_rows <= lanes.rows);

    // The lines of a tile that are padding lanes.
    let pad_lines = (0..8).filter(|k| 8 * octet + k >= n_lanes).fold(0u8, |m, k| m | 1 << k);
    // Base pointer of each lane block at residue `t0` (padding lanes are never dereferenced).
    let bases: [*const F64; 8] = std::array::from_fn(|k| {
        if pad_lines >> k & 1 == 1 {
            core::ptr::null()
        } else {
            let block = 8 * octet + k;
            // SAFETY: `block < n_lanes`, so its `lanes.rows` words lie inside `lanes.words` (`Lanes`), and
            // `t0 + ((rows - 1) << log_step) + 8 <= msg_rows <= lanes.rows`.
            unsafe { lanes.words.as_ptr().add(lanes.start(block) + t0) }
        }
    });
    let step = 1usize << log_step;
    let dst = stage.as_mut_ptr();
    if pad_lines == 0 {
        for i in 0..rows {
            prefetch_ahead(&bases, i, rows, step, 0);
            // SAFETY: bounds checked above for every `i < rows` and `pad_lines == 0`.
            unsafe { fill_tile::<false>(dst.add(i * BATCH * 8), &bases, i * step, 0) };
        }
    } else {
        for i in 0..rows {
            prefetch_ahead(&bases, i, rows, step, pad_lines);
            // SAFETY: bounds checked above for every `i < rows`, and zero lanes are masked by `pad_lines`.
            unsafe { fill_tile::<true>(dst.add(i * BATCH * 8), &bases, i * step, pad_lines) };
        }
    }
}

/// Prefetch the lines row `i + PREFETCH_ROWS` of a fill reads: its eight lines a row are `2^log_step` words apart in
/// each lane block.
#[inline(always)]
fn prefetch_ahead(bases: &[*const F64; 8], i: usize, rows: usize, step: usize, zeros: u8) {
    if i + PREFETCH_ROWS < rows {
        for (k, base) in bases.iter().enumerate() {
            if zeros >> k & 1 == 0 {
                prefetch(base.wrapping_add((i + PREFETCH_ROWS) * step), 8);
            }
        }
    }
}

/// Write `stage[s * 8 + k] = bases[k][off + s]` for the 8 x 8 words of eight lines, a line in `zeros` being zeros.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn fill_tile<const HAS_ZEROS: bool>(stage: *mut F64, bases: &[*const F64; 8], off: usize, zeros: u8) {
    use core::arch::x86_64::*;
    use primitives::simd::transpose8;
    let r: [__m512i; 8] = std::array::from_fn(|k| {
        if HAS_ZEROS && (zeros >> k & 1 == 1) {
            _mm512_setzero_si512()
        } else {
            // SAFETY: caller verified `bases[k].add(off)` has 8 readable F64s.
            unsafe { _mm512_loadu_si512(bases[k].add(off).cast()) }
        }
    });
    let cols = transpose8(r);
    for (s, col) in cols.into_iter().enumerate() {
        // SAFETY: caller verified `stage` has `BATCH * 8` writable F64s.
        unsafe { _mm512_storeu_si512(stage.add(s * 8).cast(), col) };
    }
}

/// [`fill_tile`] as four 4x4 YMM transposes, one quadrant of four lines at a time so nothing spills.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f")))]
#[inline]
#[target_feature(enable = "avx2")]
unsafe fn fill_tile<const HAS_ZEROS: bool>(stage: *mut F64, bases: &[*const F64; 8], off: usize, zeros: u8) {
    use core::arch::x86_64::*;
    // Residue `s` is word `s` of every line: lines 0..4 in its first half (`q = 0`), 4..8 in its second (`q = 1`).
    for q in 0..2 {
        for h in 0..2 {
            let t: [__m256i; 4] = std::array::from_fn(|k| {
                let line = 4 * q + k;
                if HAS_ZEROS && (zeros >> line & 1 == 1) {
                    _mm256_setzero_si256()
                } else {
                    // SAFETY: caller verified `bases[line].add(off + 4 * h)` has 4 readable F64s.
                    unsafe { _mm256_loadu_si256(bases[line].add(off + 4 * h).cast()) }
                }
            });
            let (a0, a1) = (_mm256_unpacklo_epi64(t[0], t[1]), _mm256_unpackhi_epi64(t[0], t[1]));
            let (a2, a3) = (_mm256_unpacklo_epi64(t[2], t[3]), _mm256_unpackhi_epi64(t[2], t[3]));
            let cols = [
                _mm256_permute2x128_si256::<0x20>(a0, a2),
                _mm256_permute2x128_si256::<0x20>(a1, a3),
                _mm256_permute2x128_si256::<0x31>(a0, a2),
                _mm256_permute2x128_si256::<0x31>(a1, a3),
            ];
            for (i, col) in cols.into_iter().enumerate() {
                // SAFETY: caller verified `stage` has `BATCH * 8` writable F64s.
                unsafe { _mm256_storeu_si256(stage.add((4 * h + i) * 8 + 4 * q).cast(), col) };
            }
        }
    }
}

/// [`fill_tile`] on NEON: two lines at a time, each loaded whole, their words zipped in pairs into the tile's rows.
#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn fill_tile<const HAS_ZEROS: bool>(stage: *mut F64, bases: &[*const F64; 8], off: usize, zeros: u8) {
    use core::arch::aarch64::*;
    let stage = stage.cast::<u64>();
    for k in (0..8).step_by(2) {
        let line = |k: usize| -> [uint64x2_t; 4] {
            if HAS_ZEROS && (zeros >> k & 1 == 1) {
                // SAFETY: NEON is baseline on aarch64.
                [unsafe { vdupq_n_u64(0) }; 4]
            } else {
                // SAFETY: caller verified `bases[k].add(off)` has 8 readable F64s.
                let x = unsafe { vld1q_u64_x4(bases[k].add(off).cast()) };
                [x.0, x.1, x.2, x.3]
            }
        };
        let (a, b) = (line(k), line(k + 1));
        for j in 0..4 {
            // SAFETY: caller verified `stage` has `BATCH * 8` writable F64s.
            unsafe {
                vst1q_u64(stage.add(2 * j * 8 + k), vzip1q_u64(a[j], b[j]));
                vst1q_u64(stage.add((2 * j + 1) * 8 + k), vzip2q_u64(a[j], b[j]));
            }
        }
    }
}

/// [`fill_tile`] word by word.
#[cfg(not(any(
    target_arch = "aarch64",
    all(target_arch = "x86_64", target_feature = "avx512f"),
    all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f"))
)))]
#[inline(always)]
unsafe fn fill_tile<const HAS_ZEROS: bool>(stage: *mut F64, bases: &[*const F64; 8], off: usize, zeros: u8) {
    for s in 0..8 {
        for k in 0..8 {
            let v = if HAS_ZEROS && (zeros >> k & 1 == 1) {
                F64::ZERO
            } else {
                // SAFETY: caller verified `bases[k].add(off + s)` is readable.
                unsafe { *bases[k].add(off + s) }
            };
            // SAFETY: caller verified `stage` has `BATCH * 8` writable F64s.
            unsafe { *stage.add(s * 8 + k) = v };
        }
    }
}
