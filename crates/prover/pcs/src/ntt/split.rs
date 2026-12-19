//! Zero and sparse lanes split off a lane-major encode: their codeword comes from their few nonzero words.
//!
//! A lane zero except at the rows `j` with `j % 2^p == x` keeps its zeros through the layers that pair rows `2^p` or
//! more apart. Those act on each residue mod `2^p` alone and by one map, since a twiddle reads only the bits of a row
//! above its pair bit. After them the lane holds one word in each tile of `2^p` rows, at row `x` of the tile, and those
//! words are the far layers run on the tiles alone: a domain of `2^(log_d - p)` rows on the same twiddles.
//!
//! The near layers then act within a tile on its one word `v` at `x`. A butterfly `(u, w) -> (u + t w, w + u + t w)`
//! takes `(v, 0)` to `(v, v)` and `(0, v)` to `(t v, v + t v)`, `t` the twiddle of the block. So each layer leaves one
//! word in each of its blocks, at `x`'s place in it, and needs a product only in the blocks where `x`'s bit is set. The
//! split runs these pruned layers down to blocks of eight rows, then the last three layers in one sweep of the engine.

use std::cell::RefCell;

use primitives::field::F64;
use primitives::log2_strict_usize;

use super::source::{LaneShape, Lanes};
use super::twiddles::AdditiveNttF64;

/// Words of the rows the split hands over at once, and of the rows it fills at once.
const BLOCK_WORDS: usize = 1 << 16;
const PART_WORDS: usize = 1 << 13;

/// The layers a sweep of the engine runs on the sparse lanes' blocks, as a log of their rows: one radix-8 sweep.
const SWEPT: usize = 3;

/// The lanes of an encode split into the dense ones, which the engine encodes, and the zero and sparse ones, which
/// fill their words of each row as the engine hands the rows over.
pub(crate) struct Split {
    /// The message blocks the dense encode takes: its lane block `b` is block `dense[b]`.
    dense: Vec<usize>,
    dense_shapes: Vec<LaneShape>,
    rows: usize,
    /// Words of a row of the dense encode, and of a whole codeword row.
    pub(crate) dense_words: usize,
    row_words: usize,
    /// The words a whole row copies from the dense row: `(at, from, len)`.
    runs: Vec<(usize, usize, usize)>,
    sparse: Vec<Sparse>,
    far: Vec<Far>,
    /// The sparse lanes by the layers the engine sweeps for them.
    groups: Vec<Group>,
}

/// A sparse lane of the split.
struct Sparse {
    /// The word of a codeword row it is.
    word: usize,
    log_period: usize,
    offset: usize,
    /// Its word of the far layers' tiles: `far[i]`'s word `k` of each row.
    tiles: (usize, usize),
}

/// The far layers of the sparse lanes of one period: a row of `width` words for each of their tiles.
struct Far {
    width: usize,
    tiles: Vec<F64>,
}

/// Sparse lanes whose last `swept` layers run as one sweep, `width` words a row, lane `i` at word `i`.
struct Group {
    swept: usize,
    lanes: Vec<usize>,
    width: usize,
    /// The words a whole row copies from the group's row: `(at, from, len)`.
    runs: Vec<(usize, usize, usize)>,
}

/// The runs `(at, from, len)` of `(at, from)` pairs, in order of `at`, that rise together.
fn runs(pairs: impl Iterator<Item = (usize, usize)>) -> Vec<(usize, usize, usize)> {
    let mut runs: Vec<(usize, usize, usize)> = Vec::new();
    for (at, from) in pairs {
        match runs.last_mut() {
            Some((a, f, len)) if *a + *len == at && *f + *len == from => *len += 1,
            _ => runs.push((at, from, 1)),
        }
    }
    runs
}

/// Copies the runs of `from`'s rows into `to`'s, rows of `from_words` and `to_words`.
fn copy_runs(runs: &[(usize, usize, usize)], from: &[F64], from_words: usize, to: &mut [F64], to_words: usize) {
    for (row, from) in to.chunks_exact_mut(to_words).zip(from.chunks_exact(from_words)) {
        for &(at, f, len) in runs {
            row[at..at + len].copy_from_slice(&from[f..f + len]);
        }
    }
}

impl Split {
    /// The split of `lanes`, encoded at `2^-log_inv_rate` in rows of `row_words` words, or `None` if no lane is zero or
    /// sparse.
    pub(crate) fn new(ntt: &AdditiveNttF64, lanes: Lanes<'_>, row_words: usize, log_inv_rate: usize) -> Option<Self> {
        let (rows, n_lanes) = (lanes.rows, lanes.n_lanes);
        if lanes.shapes.is_empty() {
            return None;
        }
        let log_rows = log2_strict_usize(rows);
        // Each block is dense (`None`), zero (`Some(None)`), or sparse at `(log_period, offset)`.
        let mut kinds: Vec<Option<Option<(usize, usize)>>> = lanes
            .shapes
            .iter()
            .map(|&shape| match shape {
                LaneShape::Dense => None,
                LaneShape::Zero => Some(None),
                LaneShape::Sparse { log_period, offset } => {
                    assert!(offset < 1 << log_period, "an offset inside its period");
                    // A period past the lane leaves at most the row `offset`, and a period of one row is no zero.
                    let p = (log_period as usize).min(log_rows);
                    match (offset < rows, p) {
                        (false, _) => Some(None),
                        (true, 0) => None,
                        (true, p) => Some(Some((p, offset))),
                    }
                }
            })
            .collect();
        let mut dense: Vec<usize> = (0..n_lanes).filter(|&b| kinds[b].is_none()).collect();
        if dense.len() == n_lanes {
            return None;
        }
        // The engine hands the rows over, so it encodes at least one lane.
        if dense.is_empty() {
            kinds[0] = None;
            dense = vec![0];
        }
        let dense_words = dense.len().next_multiple_of(8);
        let dense_shapes = dense.iter().map(|&b| lanes.shapes[b]).collect();
        // Word `w` of a row is block `row_words - 1 - w`, and word `w` of a dense row dense block `dense_words - 1 - w`.
        let dense_runs = runs(
            dense
                .iter()
                .enumerate()
                .rev()
                .map(|(i, &b)| (row_words - 1 - b, dense_words - 1 - i)),
        );
        let found: Vec<(usize, usize, usize)> = (0..n_lanes)
            .filter_map(|b| kinds[b].flatten().map(|(p, x)| (b, p, x)))
            .collect();
        let (far, tiles) = far_layers(ntt, &lanes, &found, log_inv_rate);
        let sparse: Vec<Sparse> = found
            .into_iter()
            .zip(tiles)
            .map(|((b, log_period, offset), tiles)| Sparse {
                word: row_words - 1 - b,
                log_period,
                offset,
                tiles,
            })
            .collect();
        let mut groups: Vec<Group> = Vec::new();
        for (i, lane) in sparse.iter().enumerate().rev() {
            let swept = lane.log_period.min(SWEPT);
            match groups.iter_mut().find(|g| g.swept == swept) {
                Some(group) => group.lanes.push(i),
                None => groups.push(Group {
                    swept,
                    lanes: vec![i],
                    width: 0,
                    runs: Vec::new(),
                }),
            }
        }
        for group in &mut groups {
            group.width = group.lanes.len().next_multiple_of(8);
            group.runs = runs(group.lanes.iter().enumerate().map(|(k, &i)| (sparse[i].word, k)));
        }
        Some(Self {
            dense,
            dense_shapes,
            rows,
            dense_words,
            row_words,
            runs: dense_runs,
            sparse,
            far,
            groups,
        })
    }

    /// The dense lanes of `words`, the message the split was made from.
    pub(crate) fn dense_lanes<'a>(&'a self, words: &'a [F64]) -> Lanes<'a> {
        Lanes::mapped(words, self.rows, &self.dense, &self.dense_shapes)
    }

    /// Hands `sink` the whole rows from `first_row` on, built from the dense encode's `dense` rows, a block of a fixed
    /// size at a time while it is in cache: `sink(row, rows)` takes the rows from `row` on.
    pub(crate) fn with_rows(
        &self,
        ntt: &AdditiveNttF64,
        first_row: usize,
        dense: &[F64],
        sink: impl Fn(usize, &[F64]),
    ) {
        thread_local! {
            static ROWS: RefCell<(Vec<F64>, Vec<F64>)> = const { RefCell::new((Vec::new(), Vec::new())) };
        }
        let n = dense.len() / self.dense_words;
        // Whole rows of a cache budget.
        let rows_of = |words: usize| 1usize << (words / self.row_words).max(1).ilog2();
        let (block, part) = (n.min(rows_of(BLOCK_WORDS)), n.min(rows_of(PART_WORDS)));
        ROWS.with_borrow_mut(|(rows, sweep)| {
            rows.resize(rows.len().max(block * self.row_words), F64::ZERO);
            let out = &mut rows[..block * self.row_words];
            for (b, dense) in dense.chunks_exact(block * self.dense_words).enumerate() {
                let first = first_row + b * block;
                let parts = out
                    .chunks_exact_mut(part * self.row_words)
                    .zip(dense.chunks_exact(part * self.dense_words));
                for (k, (out, dense)) in parts.enumerate() {
                    out.fill(F64::ZERO);
                    copy_runs(&self.runs, dense, self.dense_words, out, self.row_words);
                    self.fill_sparse(ntt, first + k * part, part, out, sweep);
                }
                sink(first, out);
            }
        });
    }

    /// Writes the sparse lanes' words of the `n` rows `out` from `first_row` on, `n` a power of two and `first_row` a
    /// multiple of it, through the scratch `sweep`.
    fn fill_sparse(&self, ntt: &AdditiveNttF64, first_row: usize, n: usize, out: &mut [F64], sweep: &mut Vec<F64>) {
        let log_d = ntt.log_domain_size();
        for group in &self.groups {
            if n < 1 << group.swept {
                // Too few rows for a sweep: each word on its own.
                for (r, row) in out.chunks_exact_mut(self.row_words).enumerate() {
                    for &i in &group.lanes {
                        row[self.sparse[i].word] = self.sparse[i].at(ntt, &self.far, first_row + r);
                    }
                }
                continue;
            }
            sweep.clear();
            sweep.resize(n * group.width, F64::ZERO);
            for (k, &i) in group.lanes.iter().enumerate() {
                let emit = |row, v| sweep[row * group.width + k] = v;
                self.sparse[i].blocks(ntt, &self.far, group.swept, first_row, n, emit);
            }
            let (log_n, swept) = (log2_strict_usize(n), group.swept);
            ntt.run_layers(
                sweep,
                None,
                log_d,
                group.width,
                log_d - swept,
                log_d - log_n,
                first_row >> log_n,
                None,
            );
            copy_runs(&group.runs, sweep, group.width, out, self.row_words);
        }
    }

    /// The whole rows at `positions`, from the dense encode's rows there.
    pub(crate) fn rows_at(&self, ntt: &AdditiveNttF64, positions: &[usize], dense: &[F64]) -> Vec<F64> {
        let mut out = vec![F64::ZERO; positions.len() * self.row_words];
        for ((&q, row), dense) in positions
            .iter()
            .zip(out.chunks_exact_mut(self.row_words))
            .zip(dense.chunks_exact(self.dense_words))
        {
            copy_runs(&self.runs, dense, self.dense_words, row, self.row_words);
            for lane in &self.sparse {
                row[lane.word] = lane.at(ntt, &self.far, q);
            }
        }
        out
    }
}

impl Sparse {
    /// Its word at row `row`.
    fn at(&self, ntt: &AdditiveNttF64, far: &[Far], row: usize) -> F64 {
        let mut v = [F64::ZERO];
        self.prune(ntt, far, self.log_period, row, &mut v);
        v[0]
    }

    /// Hands `emit(row, word)` its one word in each block of `2^swept` rows of the `n` rows from `first_row` on, rows
    /// counted from `first_row`, once the layers above those blocks ran: `n` is a multiple of `2^swept`.
    fn blocks(
        &self,
        ntt: &AdditiveNttF64,
        far: &[Far],
        swept: usize,
        first_row: usize,
        n: usize,
        mut emit: impl FnMut(usize, F64),
    ) {
        thread_local! {
            static WORDS: RefCell<Vec<F64>> = const { RefCell::new(Vec::new()) };
        }
        let p = self.log_period;
        let levels = p - swept;
        // Blocks of `2^swept` rows: whole tiles of them, or the aligned part of one.
        let len = (n >> swept).min(1 << levels);
        let at = self.offset & ((1 << swept) - 1);
        WORDS.with_borrow_mut(|words| {
            words.resize(len, F64::ZERO);
            for first in (first_row..first_row + n).step_by(len << swept) {
                self.prune(ntt, far, levels, first >> swept, words);
                for (j, &v) in words.iter().enumerate() {
                    emit(first - first_row + (j << swept) + at, v);
                }
            }
        });
    }

    /// Runs the near layers on the tile holding block `block` of `2^(log_period - levels)` rows, down to its blocks
    /// `block..block + out.len()` of that size, an aligned power of two inside the tile: `out[j]` is the one word of the
    /// `j`-th of them.
    fn prune(&self, ntt: &AdditiveNttF64, far: &[Far], levels: usize, block: usize, out: &mut [F64]) {
        let p = self.log_period;
        let x = self.offset >> (p - levels);
        let (tile, lo) = (block >> levels, block & ((1 << levels) - 1));
        let log_len = log2_strict_usize(out.len());
        // The first near layer, and its `k`-th one's twiddle times `v`: the bottom half's factor `1 + t` adds `v` to it.
        let near = ntt.log_domain_size() - p;
        let product = |k: usize, at: usize, v: F64| v * ntt.twiddle(near + k, tile << k | at);
        // At layer `near + k`, a block of the tile is the bits of the index above `levels - k`, and its half the next
        // bit: down to the blocks' common one, then into each.
        let (i, k) = self.tiles;
        let mut v = far[i].tiles[tile * far[i].width + k];
        for k in 0..levels - log_len {
            let bit = levels - k - 1;
            if x >> bit & 1 == 1 {
                let t = product(k, lo >> (bit + 1), v);
                v = if lo >> bit & 1 == 1 { v + t } else { t };
            }
        }
        out[0] = v;
        for (j, k) in (levels - log_len..levels).enumerate() {
            let bit = levels - k - 1;
            let base = lo >> (bit + 1);
            for b in (0..1usize << j).rev() {
                let v = out[b];
                let (top, bottom) = if x >> bit & 1 == 1 {
                    let t = product(k, base + b, v);
                    (t, v + t)
                } else {
                    (v, v)
                };
                out[2 * b] = top;
                out[2 * b + 1] = bottom;
            }
        }
    }
}

/// The far layers of the sparse lanes `(block, log_period, offset)`, and where each lane's tiles are in them.
///
/// The lanes of one period are one encode of their tiles' words, on the first layers of `ntt`'s domain.
fn far_layers(
    ntt: &AdditiveNttF64,
    lanes: &Lanes<'_>,
    sparse: &[(usize, usize, usize)],
    log_inv_rate: usize,
) -> (Vec<Far>, Vec<(usize, usize)>) {
    let log_rows = log2_strict_usize(lanes.rows);
    let mut periods: Vec<usize> = sparse.iter().map(|&(_, p, _)| p).collect();
    periods.sort_unstable();
    periods.dedup();
    let mut at = vec![(0, 0); sparse.len()];
    let far = periods
        .iter()
        .enumerate()
        .map(|(f, &p)| {
            let mine: Vec<usize> = (0..sparse.len()).filter(|&i| sparse[i].1 == p).collect();
            for (k, &i) in mine.iter().enumerate() {
                at[i] = (f, k);
            }
            let width = mine.len().next_multiple_of(8);
            // The message is the tiles' words, `2^(log_rows - p)` of them a lane, and the codeword one more coset each.
            let tiles = 1usize << (log_rows - p);
            let mut words = vec![F64::ZERO; (tiles << log_inv_rate) * width];
            const ROWS: usize = 1 << 10;
            parallel::chunks_mut(&mut words[..tiles * width], ROWS * width, |c, rows| {
                for (r, row) in rows.chunks_exact_mut(width).enumerate() {
                    let q = c * ROWS + r;
                    for (slot, &i) in row.iter_mut().zip(&mine) {
                        let (block, _, x) = sparse[i];
                        *slot = lanes.words[lanes.start(block) + (q << p | x)];
                    }
                }
            });
            ntt.first_layers(p)
                .encode_interleaved_in_place(&mut words, width, log_inv_rate);
            Far { width, tiles: words }
        })
        .collect();
    (far, at)
}
