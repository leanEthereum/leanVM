//! Zero and sparse lanes split off a lane-major encode: their codeword comes from their few nonzero words.
//!
//! A lane zero except at the rows `j` with `j % 2^p` in a set `R` keeps its zeros through the layers that pair rows
//! `2^p` or more apart. Those act on each residue mod `2^p` alone and by one map, since a twiddle reads only the bits of
//! a row above its pair bit. After them the lane holds in each tile of `2^p` rows its words at the rows `R` of the
//! tile, and for each residue those words are the far layers run on the tiles alone: a domain of `2^(log_d - p)` rows on
//! the same twiddles.
//!
//! The near layers then act within a tile. A butterfly `(u, w) -> (u + t w, w + u + t w)` takes `(v, 0)` to `(v, v)` and
//! `(0, v)` to `(t v, v + t v)`, `t` the twiddle of the block, for words and for vectors alike. So while `R` lies in one
//! half of each block, a layer leaves in each of its blocks the same vector scaled, at `R`'s place in it, and needs a
//! product only in the blocks where the half is the upper one. `R` is a run of at most `2^s` rows, in at most two
//! aligned blocks of `2^s` rows, each pruned alone down to blocks of `2^s` rows; the last `s` layers then run in one
//! sweep of the engine.

use std::cell::RefCell;

use primitives::field::F64;
use primitives::log2_strict_usize;

use super::source::{LaneShape, Lanes};
use super::twiddles::AdditiveNttF64;

/// Words of the rows the split hands over at once, and of the rows it fills at once.
const BLOCK_WORDS: usize = 1 << 16;
const PART_WORDS: usize = 1 << 13;

/// The fewest layers a sweep of the engine runs on the sparse lanes' blocks, as a log of their rows: one radix-8 sweep.
const SWEPT: usize = 3;
/// The most: a lane whose run needs more stays in the dense encode, whose wide rows run its layers faster than a sweep of
/// so many layers on the narrow rows of the sparse lanes.
const MAX_SWEPT: usize = 6;

/// Columns of one encode of the far layers: one per residue of a run.
const FAR_WIDTH: usize = 256;
/// Below this many tiles a coset, as a log, the far layers of a coset run on one thread, as a task of their own.
const FAR_TASK_LOG: usize = 10;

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

/// A sparse lane's period, as a log, the layers its sweep runs, as a log of their rows, and its run's pieces.
type Run = (usize, usize, Vec<(usize, usize)>);

/// A sparse lane of the split.
struct Sparse {
    /// The word of a codeword row it is.
    word: usize,
    log_period: usize,
    /// The layers its sweep runs, as a log of the rows of their blocks.
    swept: usize,
    /// Its run, as runs `(first, len)` each inside one aligned block of `2^swept` rows of the tile.
    pieces: Vec<(usize, usize)>,
    /// Where its residues' tiles are, in the order of the pieces: column `k..` of its period's columns, which start at
    /// `far[i]`, [`FAR_WIDTH`] an encode.
    tiles: (usize, usize),
}

/// The far layers of some residues of the sparse lanes of one period: a row of `width` words for each of their tiles.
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
    /// The split of `lanes`, encoded at `2^-log_inv_rate` in rows of `row_words` words whose first `first` words are
    /// zero lanes the message leaves out (lane block `b` is word `first + b` of a row), or `None` if no lane is zero,
    /// sparse or left out.
    pub(crate) fn new(
        ntt: &AdditiveNttF64,
        lanes: Lanes<'_>,
        first: usize,
        row_words: usize,
        log_inv_rate: usize,
    ) -> Option<Self> {
        let (rows, n_lanes) = (lanes.rows, lanes.n_lanes);
        assert!(first + n_lanes <= row_words, "a row holds its lanes");
        if lanes.shapes.is_empty() && first == 0 {
            return None;
        }
        let log_rows = log2_strict_usize(rows);
        let shapes: Vec<LaneShape> = if lanes.shapes.is_empty() {
            vec![LaneShape::Dense; n_lanes]
        } else {
            lanes.shapes.to_vec()
        };
        // Each block is dense (`None`), zero (`Some(None)`), or sparse at `(log_period, swept, pieces)`.
        let mut kinds: Vec<Option<Option<Run>>> = shapes
            .iter()
            .map(|&shape| match shape.within(log_rows) {
                LaneShape::Dense => None,
                LaneShape::Zero => Some(None),
                LaneShape::Sparse {
                    log_period,
                    offset,
                    len,
                } => {
                    let p = log_period as usize;
                    // The fewest layers whose blocks hold the run in at most two of them, if not too many.
                    let swept = len.next_power_of_two().ilog2().max(SWEPT as u32) as usize;
                    (len < 1 << p && swept.min(p) <= MAX_SWEPT).then(|| {
                        let swept = swept.min(p);
                        let block = 1usize << swept;
                        // The run, cut where it crosses a block or wraps past the period.
                        let mut pieces = Vec::new();
                        let (mut at, mut left) = (offset, len);
                        while left > 0 {
                            let take = left.min(block - at % block);
                            pieces.push((at, take));
                            (at, left) = ((at + take) % (1 << p), left - take);
                        }
                        Some((p, swept, pieces))
                    })
                }
            })
            .collect();
        let mut dense: Vec<usize> = (0..n_lanes).filter(|&b| kinds[b].is_none()).collect();
        if dense.len() == n_lanes && first == 0 {
            return None;
        }
        // The engine hands the rows over, so it encodes at least one lane.
        if dense.is_empty() {
            kinds[0] = None;
            dense = vec![0];
        }
        let dense_words = dense.len().next_multiple_of(8);
        let dense_shapes = dense.iter().map(|&b| shapes[b]).collect();
        // Word `first + b` of a row is block `b`, and word `w` of a dense row dense block `w`.
        let dense_runs = runs(dense.iter().enumerate().map(|(i, &b)| (first + b, i)));
        let found: Vec<(usize, Run)> = (0..n_lanes)
            .filter_map(|b| kinds[b].take().flatten().map(|run| (b, run)))
            .collect();
        let (far, tiles) = far_layers(ntt, &lanes, &found, log_inv_rate);
        let sparse: Vec<Sparse> = found
            .into_iter()
            .zip(tiles)
            .map(|((b, (log_period, swept, pieces)), tiles)| Sparse {
                word: first + b,
                log_period,
                swept,
                pieces,
                tiles,
            })
            .collect();
        let mut groups: Vec<Group> = Vec::new();
        for (i, lane) in sparse.iter().enumerate() {
            let swept = lane.swept;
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
        // Whole rows of a cache budget, and at least a sweep's.
        let swept = self.groups.iter().map(|group| 1usize << group.swept).max().unwrap_or(1);
        let rows_of = |words: usize| (1usize << (words / self.row_words).max(1).ilog2()).max(swept);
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
    /// multiple of it, through the scratch `sweep`. A group sweeps the aligned rows holding them, at least its blocks.
    fn fill_sparse(&self, ntt: &AdditiveNttF64, first_row: usize, n: usize, out: &mut [F64], sweep: &mut Vec<F64>) {
        for group in &self.groups {
            let m = n.max(1 << group.swept);
            let start = first_row & !(m - 1);
            self.sweep(ntt, group, start, m, sweep);
            let rows = &sweep[(first_row - start) * group.width..][..n * group.width];
            copy_runs(&group.runs, rows, group.width, out, self.row_words);
        }
    }

    /// Writes `group`'s words of the `n` rows from `first_row` on into `sweep`, a row of `group.width` words each: the
    /// pruned near layers give each lane's words in each block of `2^group.swept` rows, and one sweep of the engine
    /// runs the last layers. `n` is a power of two of at least a block, and `first_row` a multiple of it.
    fn sweep(&self, ntt: &AdditiveNttF64, group: &Group, first_row: usize, n: usize, sweep: &mut Vec<F64>) {
        let log_d = ntt.log_domain_size();
        sweep.clear();
        sweep.resize(n * group.width, F64::ZERO);
        for (k, &i) in group.lanes.iter().enumerate() {
            let emit = |row, v| sweep[row * group.width + k] = v;
            self.sparse[i].blocks(ntt, &self.far, first_row, n, emit);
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
    }

    /// The whole rows at the sorted `positions`, from the dense encode's rows there. Each group sweeps each of its
    /// blocks that holds a position, in parallel.
    pub(crate) fn rows_at(&self, ntt: &AdditiveNttF64, positions: &[usize], dense: &[F64]) -> Vec<F64> {
        thread_local! {
            static SWEEP: RefCell<Vec<F64>> = const { RefCell::new(Vec::new()) };
        }
        debug_assert!(positions.is_sorted());
        let mut out = vec![F64::ZERO; positions.len() * self.row_words];
        copy_runs(&self.runs, dense, self.dense_words, &mut out, self.row_words);
        for group in &self.groups {
            let s = group.swept;
            let blocks: Vec<&[usize]> = positions.chunk_by(|a, b| a >> s == b >> s).collect();
            let words: Vec<Vec<F64>> = parallel::map_collect(blocks.len(), |b| {
                SWEEP.with_borrow_mut(|sweep| {
                    let start = blocks[b][0] >> s << s;
                    self.sweep(ntt, group, start, 1 << s, sweep);
                    let row = |q: usize| &sweep[(q - start) * group.width..][..group.width];
                    blocks[b].iter().flat_map(|&q| row(q).iter().copied()).collect()
                })
            });
            let rows = words.concat();
            copy_runs(&group.runs, &rows, group.width, &mut out, self.row_words);
        }
        out
    }
}

impl Sparse {
    /// The word of its `k`-th residue in tile `tile` once the far layers ran.
    fn tile(&self, far: &[Far], tile: usize, k: usize) -> F64 {
        let (i, first) = self.tiles;
        let (far, column) = (&far[i + (first + k) / FAR_WIDTH], (first + k) % FAR_WIDTH);
        far.tiles[tile * far.width + column]
    }

    /// Hands `emit(row, word)` its words in each block of `2^swept` rows of the `n` rows from `first_row` on, rows
    /// counted from `first_row`, once the layers above those blocks ran: `n` is a multiple of `2^swept`. A row is
    /// handed over once.
    fn blocks(&self, ntt: &AdditiveNttF64, far: &[Far], first_row: usize, n: usize, mut emit: impl FnMut(usize, F64)) {
        thread_local! {
            static WORDS: RefCell<Vec<F64>> = const { RefCell::new(Vec::new()) };
        }
        let (p, s) = (self.log_period, self.swept);
        let levels = p - s;
        // Blocks of `2^s` rows: whole tiles of them, or the aligned part of one.
        let len = (n >> s).min(1 << levels);
        WORDS.with_borrow_mut(|words| {
            words.resize(len, F64::ZERO);
            for start in (first_row..first_row + n).step_by(len << s) {
                let tile = start >> p;
                let mut k = 0;
                for &(first, run) in &self.pieces {
                    // A lone residue starts from its word, a longer run from one and scales each residue's word.
                    let lone = (run == 1).then(|| self.tile(far, tile, k));
                    words.fill(F64::ZERO);
                    words[0] = lone.unwrap_or(F64::ONE);
                    prune(ntt, p, first >> s, levels, start >> s, words);
                    for r in first..first + run {
                        let v = lone.map_or_else(|| self.tile(far, tile, k), |_| F64::ONE);
                        for (j, &f) in words.iter().enumerate() {
                            emit(start - first_row + (j << s) + (r & ((1 << s) - 1)), f * v);
                        }
                        k += 1;
                    }
                }
            }
        });
    }
}

/// Runs the near layers of a tile of `2^p` rows on its word `out[0]` at the block of `2^(p - levels)` rows `x`, down to
/// the blocks `block..block + out.len()` of that size, an aligned power of two inside the tile, `block` counted over the
/// whole domain: `out[j]` is the scale of the `j`-th of them.
fn prune(ntt: &AdditiveNttF64, p: usize, x: usize, levels: usize, block: usize, out: &mut [F64]) {
    let (tile, lo) = (block >> levels, block & ((1 << levels) - 1));
    let log_len = log2_strict_usize(out.len());
    // The first near layer, and its `k`-th one's twiddle times `v`: the bottom half's factor `1 + t` adds `v` to it.
    let near = ntt.log_domain_size() - p;
    let product = |k: usize, at: usize, v: F64| v * ntt.twiddle(near + k, tile << k | at);
    // At layer `near + k`, a block of the tile is the bits of the index above `levels - k`, and its half the next bit:
    // down to the blocks' common one, then into each.
    let mut v = out[0];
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

/// The far layers of the sparse lanes `(block, run)`, and where each lane's residues are in them.
///
/// The residues of the lanes of one period are one encode of their tiles' words, on the first layers of `ntt`'s domain.
fn far_layers(
    ntt: &AdditiveNttF64,
    lanes: &Lanes<'_>,
    sparse: &[(usize, Run)],
    log_inv_rate: usize,
) -> (Vec<Far>, Vec<(usize, usize)>) {
    let log_d = ntt.log_domain_size();
    let log_rows = log2_strict_usize(lanes.rows);
    let mut periods: Vec<usize> = sparse.iter().map(|(_, run)| run.0).collect();
    periods.sort_unstable();
    periods.dedup();
    let mut at = vec![(0, 0); sparse.len()];
    let mut far = Vec::new();
    for &p in &periods {
        // Each column is one residue of one lane, `(block, residue)`, [`FAR_WIDTH`] an encode.
        let mut columns: Vec<(usize, usize)> = Vec::new();
        for (i, (block, (_, _, pieces))) in sparse.iter().enumerate().filter(|(_, (_, run))| run.0 == p) {
            at[i] = (far.len(), columns.len());
            for &(first, len) in pieces {
                columns.extend((first..first + len).map(|r| (*block, r)));
            }
        }
        let tiles = 1usize << (log_rows - p);
        let fill = |columns: &[(usize, usize)], width: usize, first: usize, rows: &mut [F64]| {
            for (q, row) in rows
                .chunks_exact_mut(width)
                .enumerate()
                .map(|(j, row)| (first + j, row))
            {
                for (slot, &(block, r)) in row.iter_mut().zip(columns) {
                    *slot = lanes.words[lanes.start(block) + (q << p | r)];
                }
            }
        };
        if tiles < 1 << FAR_TASK_LOG {
            // Few tiles: each encode of a coset is a task of its own, its layers run where it is.
            let chunks: Vec<&[(usize, usize)]> = columns.chunks(FAR_WIDTH).collect();
            let cosets = 1usize << log_inv_rate;
            let encoded = parallel::map_collect(chunks.len() * cosets, |t| {
                let (columns, coset) = (chunks[t / cosets], t % cosets);
                let width = columns.len().next_multiple_of(8);
                let mut words = vec![F64::ZERO; tiles * width];
                fill(columns, width, 0, &mut words);
                ntt.run_layers(
                    &mut words,
                    None,
                    log_d - p,
                    width,
                    log_inv_rate,
                    log_inv_rate,
                    coset,
                    None,
                );
                words
            });
            for (columns, cosets) in chunks.iter().zip(encoded.chunks(cosets)) {
                let width = columns.len().next_multiple_of(8);
                far.push(Far {
                    width,
                    tiles: cosets.concat(),
                });
            }
            continue;
        }
        for columns in columns.chunks(FAR_WIDTH) {
            let width = columns.len().next_multiple_of(8);
            // The message is the tiles' words, `2^(log_rows - p)` of them a column, and the codeword one more coset
            // each.
            let mut words = vec![F64::ZERO; (tiles << log_inv_rate) * width];
            const ROWS: usize = 1 << 10;
            parallel::chunks_mut(&mut words[..tiles * width], ROWS * width, |c, rows| {
                fill(columns, width, c * ROWS, rows)
            });
            ntt.first_layers(p)
                .encode_interleaved_in_place(&mut words, width, log_inv_rate);
            far.push(Far { width, tiles: words });
        }
    }
    (far, at)
}
