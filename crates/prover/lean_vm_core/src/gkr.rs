//! The grand product via GKR (§sec:gkr): given leaves `v_0…v_{2^μ-1}`, prove the
//! root `P = ∏ v_k` of the product tree, reducing the root to one leaf evaluation
//! `Ṽ_0(ζ)`. Two binary levels are contracted at a time: a radix-four layer has
//! relation `V_i(x)=∏_{a,b∈{0,1}}V_{i-2}(a,b,x)`. Its normalized eq-trick
//! sumcheck has degree four. An odd-depth tree starts with one binary layer.
//! Leaves and every layer are `E`-valued (the bus fingerprints mix `K`-columns
//! into `E` upstream, [`crate::leaf`]).
//!
//! The rounds skip the runs of rows known to be the identity. With VPCLMULQDQ the large
//! rounds run eight pairs of rows at a time in transposed form (`vertical`). On AVX-512 a
//! tall layer's rounds run two per pass before them (`two_rounds`), reading it half as often.

use std::mem::MaybeUninit;
use std::ops::Range;

use crate::PAR_THRESHOLD;
use fiat_shamir_prover::ProverState;
use primitives::field::{F192, F192Unreduced, mul_unreduced4, mul2, mul4};
use primitives::multilinear::{eq_table, interp};
use primitives::stream::Stream;
use verifier::N_BUS_TREES;

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
mod two_rounds;

/// Rows per parallel window: enough tasks to keep every thread fed, but not so few
/// rows per task that dispatch dominates.
fn window_rows(total: usize) -> usize {
    let tasks = parallel::num_threads() * 16;
    total.div_ceil(tasks).clamp(64, 1 << 10)
}

fn add4(a: [F192; 4], b: [F192; 4]) -> [F192; 4] {
    std::array::from_fn(|i| a[i] + b[i])
}

/// `Σ_t f(t)` over `0..tasks`, in parallel when asked.
fn sum_tasks(tasks: usize, parallel: bool, f: impl Fn(usize) -> [F192; 4] + Sync) -> [F192; 4] {
    if parallel {
        parallel::map_reduce(tasks, || [F192::ZERO; 4], f, add4)
    } else {
        (0..tasks).map(f).fold([F192::ZERO; 4], add4)
    }
}

/// `out[i] = ∏ current[4i..4i+4]`, for `out.len() == current.len() / 4`. Returns `out`, written.
pub(crate) fn products_into<'o>(current: &[F192], out: &'o mut [MaybeUninit<F192>]) -> &'o mut [F192] {
    // The kernels below write `out` by its own length, which `assume_init_mut` then trusts.
    assert_eq!(out.len(), current.len() / 4, "a product per four-tuple");
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    let done = vertical::products_into(current, out);
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq")))]
    let done = 0;
    for (row, slot) in out.iter_mut().enumerate().skip(done) {
        let [left, right] = mul2(
            [current[4 * row], current[4 * row + 2]],
            [current[4 * row + 1], current[4 * row + 3]],
        );
        slot.write(left * right);
    }
    // SAFETY: the vertical kernel wrote the first `done` slots, and the loop every one after them.
    unsafe { out.assume_init_mut() }
}

/// A level of `n` values, not yet written, with room for the identity tuple tail the layer
/// state pads it to, so that padding never reallocates and copies the level.
pub(crate) fn level(n: usize) -> Vec<MaybeUninit<F192>> {
    let mut values = primitives::uninit_vec(n.next_multiple_of(4));
    values.truncate(n);
    values
}

/// The level above `current`: the product of each four-tuple, an incomplete last one
/// padded with the identity.
fn next_level(current: &[F192]) -> Vec<F192> {
    /// Rows per task, staged before they are published.
    const ROWS: usize = 1 << 9;
    let full_rows = current.len() / 4;
    let mut next = level(current.len().div_ceil(4));
    if full_rows >= PAR_THRESHOLD {
        // The next level and the GKR read the output long after this pass evicts it.
        parallel::chunks_mut(&mut next[..full_rows], ROWS, |task, destination| {
            let mut stage = [MaybeUninit::uninit(); ROWS];
            let stage = &mut stage[..destination.len()];
            let start = 4 * ROWS * task;
            let stage = products_into(&current[start..start + 4 * stage.len()], stage);
            // SAFETY: the region drops at the end of this statement, before anything else accesses what it copies.
            unsafe { Stream::new() }.copy(destination, stage);
        });
    } else {
        products_into(&current[..4 * full_rows], &mut next[..full_rows]);
    }
    let tail = &current[4 * full_rows..];
    if !tail.is_empty() {
        let child = |index| tail.get(index).copied().unwrap_or(F192::ONE);
        let [left, right] = mul2([child(0), child(2)], [child(1), child(3)]);
        next[full_rows].write(left * right);
    }
    // SAFETY: the products wrote `next[..full_rows]`, and the tail its last slot, if any.
    unsafe { primitives::assume_init_vec(next) }
}

/// A tree's leaves, with the two levels above them, which the leaf builder forms while
/// the leaves are in cache, and its runs of identity leaves.
#[derive(Clone)]
pub struct Leaves {
    pub values: Vec<F192>,
    /// `fours[i] = ∏ values[4i..4i+4]`, and `sixteens` likewise over `fours`, an
    /// incomplete last four-tuple padded with the identity.
    pub(crate) fours: Vec<F192>,
    pub(crate) sixteens: Vec<F192>,
    /// Runs of identity leaves among `values`, sorted, which the GKR rounds above them
    /// need neither read nor write.
    pub ones: Vec<Range<usize>>,
}

impl Leaves {
    pub fn new(values: Vec<F192>) -> Self {
        let fours = next_level(&values);
        let sixteens = next_level(&fours);
        Self {
            values,
            fours,
            sixteens,
            ones: Vec::new(),
        }
    }
}

/// Build only the levels consumed by radix four: `0,2,4,…`, plus a final
/// binary root when the logical depth is odd.
fn build_layers(leaves: Leaves, mu: usize) -> Vec<Vec<F192>> {
    // The leaf level alone is large at production sizes, and every level dies
    // with the proof.
    let mut layers: Vec<Vec<F192>> = (0..=mu).map(|_| Vec::new()).collect();
    layers[0] = leaves.values;
    let mut level = 0;
    for (given, below) in [(2, leaves.fours), (4, leaves.sixteens)] {
        if given <= mu {
            layers[given] = below;
            level = given;
        }
    }
    while level + 2 <= mu {
        let next = next_level(&layers[level]);
        level += 2;
        layers[level] = next;
    }
    if level < mu {
        layers[mu] = match layers[level].as_slice() {
            [root] => Vec::from_iter([*root]),
            [left, right] => Vec::from_iter([*left * *right]),
            _ => unreachable!("the final binary layer has at most two explicit nodes"),
        };
    }
    layers
}

/// `eq(vars, ·)` as the tensor product of a table over its low `lo_bits` variables
/// and one over the rest. A sum against it weights each term by the low factor and
/// each block of `2^lo_bits` terms by the high one, so the full table is never built,
/// nor marginalized round after round.
struct SplitEq {
    lo: Vec<F192>,
    hi: Vec<F192>,
    lo_bits: usize,
    /// `lo` eight entries at a time, for the vertical kernels.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    lo8: Vec<vertical::F192x8>,
}

impl SplitEq {
    fn new(vars: &[F192]) -> Self {
        let lo_bits = vars.len().div_ceil(2).max(vars.len().min(3));
        let (low, high) = vars.split_at(lo_bits);
        let lo = eq_table(low);
        Self {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
            lo8: lo.as_chunks::<8>().0.iter().map(vertical::F192x8::from_array).collect(),
            lo,
            hi: eq_table(high),
            lo_bits,
        }
    }

    /// `Σ_{p ∈ range} eq(p)·f(p)`, where `term(p, w)` is `f(p)` already weighted by `w`,
    /// the low factor of `eq(p)`.
    #[inline]
    fn sum(&self, range: Range<usize>, term: impl Fn(usize, F192) -> [F192Unreduced; 4]) -> [F192; 4] {
        let mask = (1usize << self.lo_bits) - 1;
        let mut total = [F192::ZERO; 4];
        let mut start = range.start;
        while start < range.end {
            let block = start >> self.lo_bits;
            let end = range.end.min((block + 1) << self.lo_bits);
            let block_sum = (start..end).fold([F192Unreduced::ZERO; 4], |mut acc, p| {
                let t = term(p, self.lo[p & mask]);
                for i in 0..4 {
                    acc[i] ^= t[i];
                }
                acc
            });
            total = add4(total, mul4([self.hi[block]; 4], block_sum.map(F192Unreduced::reduce)));
            start = end;
        }
        total
    }
}

/// The `eq`-weighted message terms of one pair, from each child's line `[value at 0, slope]`.
/// The weight scales child 0's line, and with it every product: two products rather than four.
#[inline(always)]
fn quartic_summand(lines: [[F192; 2]; 4], equality: F192) -> [F192Unreduced; 4] {
    let [[g0, s0], [g1, s1], [g2, s2], [g3, s3]] = lines;
    let [a0, d0, right0, right2] = mul4([equality, equality, g2, s2], [g0, s0, g3, s3]);
    let [left0, left2, left_at_one, right_at_one] = mul4([a0, d0, a0 + d0, g2 + s2], [g1, s1, g1 + s1, g3 + s3]);
    let left1 = left_at_one + left0 + left2;
    let right1 = right_at_one + right0 + right2;
    let [c0, c4, middle, at_one] = mul_unreduced4(
        [left0, left2, left1, left_at_one],
        [right0, right2, right1, right_at_one],
    );
    let cross_even = (left0 + left2).mul_unreduced(right0 + right2);
    let cross_high = (left1 + left2).mul_unreduced(right1 + right2);
    [c0 ^ at_one, cross_even ^ c0 ^ c4 ^ middle, cross_high ^ middle ^ c4, c4]
}

/// The rows of a level `shift` binary levels up whose children are all in `ones`.
fn coarsen(ones: &[Range<usize>], shift: usize) -> Vec<Range<usize>> {
    ones.iter()
        .map(|r| r.start.div_ceil(1 << shift)..r.end >> shift)
        .filter(|r| !r.is_empty())
        .collect()
}

/// `range` split at the edges of `ones` into maximal runs, each tagged with whether
/// `ones` covers it.
fn runs<'a>(range: Range<usize>, ones: &'a [Range<usize>]) -> impl Iterator<Item = (Range<usize>, bool)> + 'a {
    let first = ones.partition_point(|r| r.end <= range.start);
    let mut ones = ones[first..].iter().peekable();
    let mut at = range.start;
    std::iter::from_fn(move || {
        if at >= range.end {
            return None;
        }
        let run = match ones.peek() {
            Some(r) if r.start <= at => {
                let end = r.end.min(range.end);
                ones.next();
                (at..end, true)
            }
            Some(r) => (at..r.start.min(range.end), false),
            None => (at..range.end, false),
        };
        at = run.0.end;
        Some(run)
    })
}

/// The least folded layer [`QuaternaryLayerState::fold_scalar`] writes with streaming stores, in bytes: a smaller one is
/// read again from the cache.
#[cfg(target_arch = "x86_64")]
const STREAM_MIN_BYTES: usize = 1 << 25;

/// Below this logical height a layer runs the scalar kernels.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
const VERTICAL_ROWS: usize = 1 << 10;

/// Two binary product levels contracted into one degree-four layer.
struct QuaternaryLayerState {
    /// Four child tables interleaved in their original order. This lets the
    /// prover consume a product-tree level without first transposing it.
    values: Vec<F192>,
    /// Logical row count after identity padding. `values` stores an arbitrary
    /// prefix; every omitted row is the constant four-tuple one.
    logical_rows: usize,
    /// Once folded by the vertical kernels, the rows live here instead of in `values`.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    groups: Vec<MaybeUninit<vertical::Group>>,
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    spare: Vec<MaybeUninit<vertical::Group>>,
    /// Runs of rows known to be the identity, sorted: the kernels skip them, and
    /// the vertical ones leave their groups unwritten.
    ones: Vec<Range<usize>>,
}

impl QuaternaryLayerState {
    fn new(mut values: Vec<F192>, width: usize) -> Self {
        // Materialize only the incomplete final four-tuple. Every complete
        // all-one row after the arbitrary explicit prefix remains implicit.
        values.resize(4 * values.len().max(1).div_ceil(4), F192::ONE);
        debug_assert_eq!(values.len() % 4, 0);
        debug_assert!(values.len() <= 4 * width);
        Self {
            values,
            logical_rows: width,
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
            groups: Vec::new(),
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
            spare: Vec::new(),
            ones: Vec::new(),
        }
    }

    /// `(q(0)+q(1), [X²]q, [X³]q, [X⁴]q)`.
    fn round_message(&self, eq: &SplitEq) -> [F192; 4] {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
        if self.logical_rows >= VERTICAL_ROWS {
            return vertical::message(&self.values, &self.ones, eq);
        }
        self.round_message_scalar(eq)
    }

    fn fold(&mut self, challenge: F192) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
        self.leave_groups();
        self.fold_scalar(challenge);
    }

    /// The vertical kernels' view of the rows, and the buffer the fold writes.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    fn split(&mut self) -> (vertical::Input<'_>, &mut Vec<MaybeUninit<vertical::Group>>) {
        let data = if self.groups.is_empty() {
            vertical::Data::Rows(&self.values)
        } else {
            vertical::Data::Groups(&self.groups)
        };
        (vertical::Input { data, ones: &self.ones }, &mut self.spare)
    }

    /// Move the rows back into `values` for the scalar kernels.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    fn leave_groups(&mut self) {
        if !self.groups.is_empty() {
            self.values = vertical::to_rows(&self.groups, &self.ones);
            self.groups = Vec::new();
            self.spare = Vec::new();
        }
    }

    fn round_message_scalar(&self, eq: &SplitEq) -> [F192; 4] {
        let stored_rows = self.values.len() / 4;
        let full_pairs = stored_rows / 2;
        let summand = |pair: usize, weight: F192| -> [F192Unreduced; 4] {
            let (lo, hi) = (8 * pair, 8 * pair + 4);
            let lines = [0, 1, 2, 3].map(|child| {
                let at_zero = self.values[lo + child];
                [at_zero, at_zero + self.values[hi + child]]
            });
            quartic_summand(lines, weight)
        };
        let identity = coarsen(&self.ones, 1);
        let rows = window_rows(full_pairs);
        let window = |index: usize| {
            let base = index * rows;
            runs(base..(base + rows).min(full_pairs), &identity)
                .filter(|(_, ones)| !ones)
                .fold([F192::ZERO; 4], |acc, (run, _)| add4(acc, eq.sum(run, summand)))
        };
        let mut message = sum_tasks(full_pairs.div_ceil(rows), full_pairs >= PAR_THRESHOLD, window);
        if !stored_rows.is_multiple_of(2) {
            let tail = eq.sum(full_pairs..full_pairs + 1, |pair, weight| {
                let lo = 8 * pair;
                let lines = [0, 1, 2, 3].map(|child| {
                    let at_zero = self.values[lo + child];
                    [at_zero, at_zero + F192::ONE]
                });
                quartic_summand(lines, weight)
            });
            message = add4(message, tail);
        }
        message
    }

    fn fold_scalar(&mut self, challenge: F192) {
        let stored_rows = self.values.len() / 4;
        let full_rows = stored_rows / 2;
        let rows = stored_rows.div_ceil(2);
        let mut next = primitives::uninit_vec::<F192>(4 * rows);
        let values = &self.values;
        let identity = coarsen(&self.ones, 1);
        let fold_row = |row: usize, one: bool| -> [F192; 4] {
            if one {
                return [F192::ONE; 4];
            }
            // One slice, not eight indexes: the bounds checks and the
            // index-by-16 multiplies fall out.
            let v = &values[8 * row..8 * row + 8];
            let folds = mul4(std::array::from_fn(|child| v[child] + v[4 + child]), [challenge; 4]);
            std::array::from_fn(|child| v[child] + folds[child])
        };
        // The folded rows `base..base + n`, the identity's runs found in one walk.
        let folded = |base: usize, n: usize| {
            runs(base..base + n, &identity).flat_map(|(run, one)| run.map(move |row| fold_row(row, one)))
        };
        // The next round is what reads the output, and a layer this size is long
        // evicted by then, so where an ordinary store fetches the line it
        // overwrites the pair is staged and published with streaming stores.
        // Where it does not, the stage buys nothing and costs a real call, the
        // `slot.len()` being one the compiler cannot fold away.
        #[cfg(target_arch = "x86_64")]
        let streamed_window = |base: usize, destination: &mut [MaybeUninit<F192>]| {
            // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
            let stream = unsafe { Stream::new() };
            let mut rows = folded(base, destination.len() / 4);
            for slot in destination.chunks_mut(8) {
                let mut both = [F192::ZERO; 8];
                for (half, row) in both[..slot.len()].chunks_mut(4).zip(&mut rows) {
                    half.copy_from_slice(&row);
                }
                stream.copy(slot, &both[..slot.len()]);
            }
        };
        let window = |base: usize, destination: &mut [MaybeUninit<F192>]| {
            let rows = folded(base, destination.len() / 4);
            for (slot, row) in destination.chunks_mut(4).zip(rows) {
                slot.write_copy_of_slice(&row);
            }
        };
        // A layer that fits the cache, as a low-memory leaf window's (`Rebuilt::leaf_layer`), is read again while it
        // is still there: it is stored as usual.
        #[cfg(target_arch = "x86_64")]
        let window = |base: usize, destination: &mut [MaybeUninit<F192>]| {
            if 4 * rows * size_of::<F192>() >= STREAM_MIN_BYTES {
                streamed_window(base, destination);
            } else {
                window(base, destination);
            }
        };
        if full_rows >= PAR_THRESHOLD {
            let rows = window_rows(full_rows);
            parallel::chunks_mut(&mut next[..4 * full_rows], 4 * rows, |index, destination| {
                window(index * rows, destination);
            });
        } else {
            window(0, &mut next[..4 * full_rows]);
        }
        if !stored_rows.is_multiple_of(2) {
            let lo = 8 * full_rows;
            let folds = mul4(
                [0, 1, 2, 3].map(|child| self.values[lo + child] + F192::ONE),
                [challenge; 4],
            );
            for child in 0..4 {
                next[4 * full_rows + child].write(self.values[lo + child] + folds[child]);
            }
        }
        // SAFETY: the windows wrote every slot of `next[..4 * full_rows]`, and the tail block the odd row.
        self.values = unsafe { primitives::assume_init_vec(next) };
        self.logical_rows /= 2;
        self.ones = identity;
    }

    fn fold_and_message_scalar(&mut self, challenge: F192, eq: &SplitEq) -> [F192; 4] {
        let stored_rows = self.values.len() / 4;
        let rows = stored_rows.div_ceil(2);
        let mut next = primitives::uninit_vec::<F192>(4 * rows);
        let values = &self.values;
        // Rows of the folded layer, and pairs of them, known to be the identity.
        let identity = coarsen(&self.ones, 1);
        let identity_pairs = coarsen(&identity, 1);
        let dst = parallel::SendPtr(next.as_mut_ptr());
        const PAIRS: usize = 16;
        let pairs = rows.div_ceil(2);
        let task = |index: usize| {
            let first = index * PAIRS;
            let end = (first + PAIRS).min(pairs);
            let mut stage = [F192::ZERO; 8 * PAIRS];
            let end_row = (2 * end).min(rows);
            for (run, one) in runs(2 * first..end_row, &identity) {
                let staged = &mut stage[4 * (run.start - 2 * first)..4 * (run.end - 2 * first)];
                if one {
                    staged.fill(F192::ONE);
                    continue;
                }
                for (row, out) in run.zip(staged.as_chunks_mut::<4>().0) {
                    let lo = 8 * row;
                    let left = &values[lo..lo + 4];
                    let right = values.get(lo + 4..lo + 8).unwrap_or(&[F192::ONE; 4]);
                    let product = mul4(std::array::from_fn(|i| left[i] + right[i]), [challenge; 4]);
                    *out = std::array::from_fn(|i| left[i] + product[i]);
                }
            }
            let summand = |pair: usize, weight: F192| {
                let lo = 8 * (pair - first);
                let left = &stage[lo..lo + 4];
                let right = if 2 * pair + 1 < rows {
                    &stage[lo + 4..lo + 8]
                } else {
                    &[F192::ONE; 4]
                };
                let lines = std::array::from_fn(|i| [left[i], left[i] + right[i]]);
                quartic_summand(lines, weight)
            };
            let message = runs(first..end, &identity_pairs)
                .filter(|(_, ones)| !ones)
                .fold([F192::ZERO; 4], |acc, (run, _)| add4(acc, eq.sum(run, summand)));
            // The next round reads the destination; this round reads only the local stage.
            // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
            let stream = unsafe { Stream::new() };
            let len = 4 * (end_row - 2 * first);
            // SAFETY: tasks own disjoint ranges of the output.
            unsafe { stream.copy(dst.slice(8 * first, len), &stage[..len]) };
            message
        };
        let message = sum_tasks(pairs.div_ceil(PAIRS), rows >= PAR_THRESHOLD, task);
        // SAFETY: the tasks' rows `2 * first..end_row` cover every row of `next`, each written in full.
        self.values = unsafe { primitives::assume_init_vec(next) };
        self.logical_rows /= 2;
        self.ones = identity;
        message
    }

    fn children(&self) -> [F192; 4] {
        debug_assert_eq!(self.values.len(), 4);
        debug_assert_eq!(self.logical_rows, 1);
        self.values[..4].try_into().unwrap()
    }
}

/// Fold every tree by `challenge`, returning the next round's messages.
fn fold_and_message(
    trees: &mut [QuaternaryLayerState; N_BUS_TREES],
    challenge: F192,
    eq: &SplitEq,
) -> [[F192; 4]; N_BUS_TREES] {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    {
        if trees[0].logical_rows >= VERTICAL_ROWS {
            let [a, b, c] = trees.each_mut().map(QuaternaryLayerState::split);
            let messages = vertical::fold([a.0, b.0, c.0], challenge, eq, [a.1, b.1, c.1]);
            for tree in trees.iter_mut() {
                std::mem::swap(&mut tree.groups, &mut tree.spare);
                tree.values = Vec::new();
                tree.logical_rows /= 2;
                tree.ones = coarsen(&tree.ones, 1);
            }
            return messages;
        }
        for tree in trees.iter_mut() {
            tree.leave_groups();
        }
    }
    trees.each_mut().map(|tree| tree.fold_and_message_scalar(challenge, eq))
}

/// The VPCLMULQDQ kernels: eight pairs of rows at a time, transposed so that every
/// product is lane-wise (`primitives::field::x8` on AVX-512, `f192x8`'s two halves
/// of `x4` lanes on AVX2). After its first fold a layer keeps its rows transposed,
/// in [`Group`]s, until it is small enough for the scalar kernels.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
mod vertical {
    use super::{N_BUS_TREES, SplitEq, add4, coarsen, sum_tasks};
    use primitives::field::F192;
    // A message runs on `Lane`s: all eight lanes on AVX-512, and on AVX2 a four-lane half at a time, which
    // keeps its live set within the sixteen YMM registers.
    cfg_select! {
        target_feature = "avx512f" => {
            use primitives::field::x8::{F192x8 as Lane, Sum8 as Sum};
            pub(super) use primitives::field::x8::F192x8;
        }
        _ => {
            use primitives::field::x4::{F192x4 as Lane, Sum4 as Sum};
            pub(super) use primitives::field::f192x8::F192x8;
        }
    }
    use primitives::stream::Stream;
    use std::mem::MaybeUninit;
    use std::ops::Range;

    /// Whether `ones` covers `rows`.
    pub(super) fn covered(ones: &[Range<usize>], rows: Range<usize>) -> bool {
        let i = ones.partition_point(|r| r.start <= rows.start);
        i > 0 && ones[i - 1].end >= rows.end
    }

    /// Eight pairs of rows: `g[4h + c]` lane `p` is child `c` of row `2p + h`.
    pub(super) type Group = [F192x8; 8];

    /// Groups per parallel task.
    const TASK: usize = 32;

    /// Group `g` of a row table, the identity past its end.
    #[inline(always)]
    fn load(values: &[F192], g: usize) -> Group {
        match values.get(64 * g..64 * g + 64) {
            Some(run) => F192x8::load_runs(run.try_into().unwrap()),
            None => {
                let mut padded = [F192::ONE; 64];
                let tail = &values[(64 * g).min(values.len())..];
                padded[..tail.len()].copy_from_slice(tail);
                F192x8::load_runs(&padded)
            }
        }
    }

    /// Add the `eq`-weighted summands of a group's pairs, in `Lane`s. The weight scales child 0's line,
    /// and with it every product, so it costs two products rather than one per coefficient.
    #[inline(always)]
    fn add_message(g: [Lane; 8], eq: Lane, acc: &mut [Sum; 4]) {
        let a0 = eq * g[0];
        let d0 = eq * (g[0] + g[4]);
        let left0 = a0 * g[1];
        let left2 = d0 * (g[1] + g[5]);
        let left1 = (a0 + d0) * g[5] + left0 + left2;
        let right0 = g[2] * g[3];
        let right2 = (g[2] + g[6]) * (g[3] + g[7]);
        let right1 = g[6] * g[7] + right0 + right2;
        let c0 = left0.mul_sum(right0);
        let c4 = left2.mul_sum(right2);
        let middle = left1.mul_sum(right1);
        let at_one = (left0 + left1 + left2).mul_sum(right0 + right1 + right2);
        let cross_even = (left0 + left2).mul_sum(right0 + right2);
        let cross_high = (left1 + left2).mul_sum(right1 + right2);
        acc[0] ^= c0 ^ at_one;
        acc[1] ^= cross_even ^ c0 ^ c4 ^ middle;
        acc[2] ^= cross_high ^ middle ^ c4;
        acc[3] ^= c4;
    }

    /// A task's message: group sums under one high `eq` factor, flushed when it changes.
    struct Message<'a> {
        eq: &'a SplitEq,
        block: usize,
        sums: [Sum; 4],
        total: [F192; 4],
    }

    impl<'a> Message<'a> {
        fn new(eq: &'a SplitEq, first: usize) -> Self {
            Self {
                eq,
                block: first >> (eq.lo_bits - 3),
                sums: [Sum::ZERO; 4],
                total: [F192::ZERO; 4],
            }
        }

        #[inline(always)]
        fn add(&mut self, g: usize, group: &Group) {
            let shift = self.eq.lo_bits - 3;
            if g >> shift != self.block {
                self.flush();
                self.block = g >> shift;
            }
            let eq = self.eq.lo8[g & ((1 << shift) - 1)];
            cfg_select! {
                target_feature = "avx512f" => add_message(*group, eq, &mut self.sums),
                _ => {
                    // One half after the other, unrolled: a loop over them runs slower.
                    let (e, h) = (eq.halves(), group.map(F192x8::halves));
                    add_message(h.map(|lanes| lanes[0]), e[0], &mut self.sums);
                    add_message(h.map(|lanes| lanes[1]), e[1], &mut self.sums);
                }
            }
        }

        fn flush(&mut self) {
            let sums = std::mem::replace(&mut self.sums, [Sum::ZERO; 4]).map(Sum::reduce);
            let scaled = primitives::field::mul4([self.eq.hi[self.block]; 4], sums);
            self.total = add4(self.total, scaled);
        }

        fn finish(mut self) -> [F192; 4] {
            self.flush();
            self.total
        }
    }

    /// The round message of a row table; identity pairs add nothing.
    pub(super) fn message(values: &[F192], ones: &[Range<usize>], eq: &SplitEq) -> [F192; 4] {
        let groups = values.len().div_ceil(64);
        sum_tasks(groups.div_ceil(TASK), groups > TASK, |task| {
            let range = task * TASK..((task + 1) * TASK).min(groups);
            let mut message = Message::new(eq, range.start);
            for g in range {
                if !covered(ones, 16 * g..16 * g + 16) {
                    message.add(g, &load(values, g));
                }
            }
            message.finish()
        })
    }

    /// Fold sixteen pairs, `a`'s then `b`'s, into the eight pairs their sixteen rows make.
    #[inline(always)]
    fn fold_pairs(a: &Group, b: &Group, r: F192x8) -> Group {
        let fold = |g: &Group, c: usize| g[c] + r * (g[c] + g[4 + c]);
        let mut out = [F192x8::splat(F192::ZERO); 8];
        for c in 0..4 {
            (out[c], out[4 + c]) = F192x8::even_odd(fold(a, c), fold(b, c));
        }
        out
    }

    pub(super) enum Data<'a> {
        Rows(&'a [F192]),
        /// What [`fold`] wrote: every group but those `ones` covers.
        Groups(&'a [MaybeUninit<Group>]),
    }

    /// A layer's rows as a fold reads them, with the runs known to be the identity.
    pub(super) struct Input<'a> {
        pub(super) data: Data<'a>,
        pub(super) ones: &'a [Range<usize>],
    }

    impl Input<'_> {
        fn len(&self) -> usize {
            match self.data {
                Data::Rows(values) => values.len().div_ceil(64),
                Data::Groups(groups) => groups.len(),
            }
        }

        /// Group `g`, the identity past the end or where `ones` says so.
        #[inline(always)]
        fn get(&self, g: usize) -> Group {
            let ones = [F192x8::splat(F192::ONE); 8];
            if covered(self.ones, 16 * g..16 * g + 16) {
                return ones;
            }
            match self.data {
                Data::Rows(values) => load(values, g),
                // SAFETY: `fold` wrote every group whose rows `ones` does not cover, and those of `g` are not.
                Data::Groups(groups) => groups
                    .get(g)
                    .copied()
                    .map(|group| unsafe { group.assume_init() })
                    .unwrap_or(ones),
            }
        }
    }

    /// Fold every tree's rows by `challenge` into its `out`, in one dispatch for the
    /// three, returning the next round's messages.
    pub(super) fn fold(
        inputs: [Input; N_BUS_TREES],
        challenge: F192,
        eq: &SplitEq,
        outs: [&mut Vec<MaybeUninit<Group>>; N_BUS_TREES],
    ) -> [[F192; 4]; N_BUS_TREES] {
        /// Groups below which a dispatch costs more than it saves.
        const PARALLEL: usize = 8 * TASK;
        let n_out = inputs.each_ref().map(|input| input.len().div_ceil(2));
        let mut outs = outs;
        let dst: [parallel::SendPtr<MaybeUninit<Group>>; N_BUS_TREES] = std::array::from_fn(|t| {
            let out = &mut *outs[t];
            if out.capacity() < n_out[t] {
                *out = Vec::new();
                *out = primitives::uninit_vec(n_out[t]);
            } else {
                // SAFETY: the capacity holds `n_out[t]` groups, and a `MaybeUninit` needs no initialization.
                unsafe { out.set_len(n_out[t]) };
            }
            parallel::SendPtr(out.as_mut_ptr())
        });
        let tasks: Vec<(usize, usize)> = (0..N_BUS_TREES)
            .flat_map(|t| (0..n_out[t]).step_by(TASK).map(move |g| (t, g)))
            .collect();
        let r = F192x8::splat(challenge);
        let ones = inputs.each_ref().map(|input| coarsen(input.ones, 1));
        let task = |i: usize| {
            let (t, first) = tasks[i];
            // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
            let stream = unsafe { Stream::new() };
            let mut message = Message::new(eq, first);
            for g in first..(first + TASK).min(n_out[t]) {
                // Identity rows fold to identity rows, which add nothing, and their
                // group is left unwritten.
                if covered(&ones[t], 16 * g..16 * g + 16) {
                    continue;
                }
                let pairs = fold_pairs(&inputs[t].get(2 * g), &inputs[t].get(2 * g + 1), r);
                message.add(g, &pairs);
                // The next round reads it, long after this round's pass evicted it.
                // SAFETY: tasks own disjoint groups of the outputs.
                unsafe { stream.copy(dst[t].slice(g, 1), std::slice::from_ref(&pairs)) };
            }
            let mut messages = [[F192::ZERO; 4]; N_BUS_TREES];
            messages[t] = message.finish();
            messages
        };
        let add = |a: [[F192; 4]; N_BUS_TREES], b: [[F192; 4]; N_BUS_TREES]| std::array::from_fn(|t| add4(a[t], b[t]));
        if n_out.iter().sum::<usize>() > PARALLEL {
            parallel::map_reduce(tasks.len(), || [[F192::ZERO; 4]; N_BUS_TREES], task, add)
        } else {
            (0..tasks.len()).map(task).fold([[F192::ZERO; 4]; N_BUS_TREES], add)
        }
    }

    /// The rows of what [`fold`] wrote, `ones` the runs it skipped.
    pub(super) fn to_rows(groups: &[MaybeUninit<Group>], ones: &[Range<usize>]) -> Vec<F192> {
        let mut values = vec![F192::ZERO; 64 * groups.len()];
        for (g, group) in groups.iter().enumerate() {
            if covered(ones, 16 * g..16 * g + 16) {
                values[64 * g..64 * g + 64].fill(F192::ONE);
                continue;
            }
            // SAFETY: `fold` wrote every group whose rows `ones` does not cover.
            let group = unsafe { group.assume_init_ref() };
            for (j, lanes) in group.iter().enumerate() {
                for (p, e) in lanes.to_array().into_iter().enumerate() {
                    values[64 * g + 8 * p + j] = e;
                }
            }
        }
        values
    }

    /// `out[i] = ∏ current[4i..4i+4]` for the leading multiple of sixteen rows; returns how many.
    pub(super) fn products_into(current: &[F192], out: &mut [MaybeUninit<F192>]) -> usize {
        let product = |a: F192x8, b: F192x8, c: F192x8, d: F192x8| (a * b) * (c * d);
        let (chunks, _) = out.as_chunks_mut::<16>();
        for (slot, run) in chunks.iter_mut().zip(current.as_chunks::<64>().0) {
            let g = F192x8::load_runs(run);
            F192x8::store_interleaved(product(g[0], g[1], g[2], g[3]), product(g[4], g[5], g[6], g[7]), slot);
        }
        16 * chunks.len()
    }
}

/// The result of a batched grand-product proof: the leaf evaluations, all reduced to one shared point.
pub struct Products {
    pub point: Vec<F192>,
    pub values: [F192; N_BUS_TREES],
}

/// Prove the bus's identity-padded grand products as one RLC-batched radix-four GKR: push, pull, then count. Push
/// and pull have one product by construction, so one root is sent for both, then the count's.
///
/// Per layer: the combiner `λ`, the sumcheck rounds (each its coefficients `c1..c4`, then its challenge), the trees'
/// children, then `y`.
pub(crate) fn prove_products(leaves: [Leaves; N_BUS_TREES], ps: &mut ProverState) -> Products {
    prove_products_with(leaves, ps, true, None)
}

/// A leaf level that is not stored: each tree's leaf count, and the leaves of a range of leaf indices, every tree's
/// cut at its count, built again on each call.
pub(crate) struct Rebuilt<'a> {
    pub lens: [usize; N_BUS_TREES],
    /// The leaves the leaf layer builds at a time, a power of two.
    pub window: usize,
    pub leaves: &'a dyn Fn(Range<usize>) -> [Vec<F192>; N_BUS_TREES],
}

impl Rebuilt<'_> {
    /// The least tree height [`prove_products_rebuilt`] takes: a leaf layer of three rounds or more.
    pub(crate) const MIN_MU: usize = 5;

    /// The leaf layer's first two rounds, on `width` rows weighted by `point`, and the layer folded by both
    /// challenges, which it pushes onto `round_point`. Each round and the fold build the level again a window at a
    /// time, each window folded by the challenges before them: a round's challenge follows the sum over all windows.
    fn leaf_layer(
        &self,
        identities: &[Vec<Range<usize>>; N_BUS_TREES],
        point: &[F192],
        width: usize,
        lambda: F192,
        ps: &mut ProverState,
        round_point: &mut Vec<F192>,
    ) -> [QuaternaryLayerState; N_BUS_TREES] {
        let rows = (self.window / 4).min(width);
        assert!(rows >= 8, "a window holds two pairs of pairs");
        // A window's pairs are weighted by the low variables of `point`, the window by the high ones.
        let low = (rows / 2).ilog2() as usize;
        let high = eq_table(&point[1 + low..]);
        // Each tree's state of each window with leaves there, folded by `challenges`, and the window's weight. A
        // tree's leaves are a prefix of the level: past them, its rows are the identity, which adds nothing.
        let pass = |challenges: &[F192], f: &mut dyn FnMut(usize, F192, QuaternaryLayerState)| {
            for (j, &weight) in high.iter().enumerate() {
                let leaves = 4 * rows * j..4 * rows * (j + 1);
                let built = tracing::info_span!("Rebuild").in_scope(|| (self.leaves)(leaves.clone()));
                if built.iter().all(Vec::is_empty) {
                    break;
                }
                for (tree, (values, ones)) in built.into_iter().zip(identities).enumerate() {
                    if values.is_empty() {
                        continue;
                    }
                    let mut state = QuaternaryLayerState::new(values, rows);
                    let inside: Vec<Range<usize>> = (ones.iter())
                        .map(|r| r.start.max(leaves.start)..r.end.min(leaves.end))
                        .filter(|r| !r.is_empty())
                        .map(|r| r.start - leaves.start..r.end - leaves.start)
                        .collect();
                    state.ones = coarsen(&inside, 2);
                    for &challenge in challenges {
                        state.fold(challenge);
                    }
                    f(tree, weight, state);
                }
            }
        };
        let mut challenges = Vec::with_capacity(2);
        for round in 0..2 {
            let eq = SplitEq::new(&point[1 + round..1 + low]);
            let mut messages = [[F192::ZERO; 4]; N_BUS_TREES];
            pass(&challenges, &mut |tree, weight, state| {
                messages[tree] = add4(messages[tree], mul4([weight; 4], state.round_message(&eq)));
            });
            let mut coeffs = batch(messages, lambda);
            // The wire carries `c1`, as in the rounds of `prove_products_with`.
            coeffs[0] = coeffs[0] + coeffs[1] + coeffs[2] + coeffs[3];
            ps.add_scalars(&coeffs);
            challenges.push(ps.sample());
        }
        let mut folded = self.lens.map(|n| Vec::with_capacity(n.div_ceil(16) * 4 + 4));
        tracing::info_span!("Fold").in_scope(|| {
            pass(&challenges, &mut |tree, _, state| {
                folded[tree].extend_from_slice(&state.values)
            });
        });
        round_point.extend_from_slice(&challenges);
        let mut trees = folded.into_iter().zip(identities);
        std::array::from_fn(|_| {
            let (values, ones) = trees.next().expect("one per tree");
            let mut state = QuaternaryLayerState::new(values, width / 4);
            state.ones = coarsen(ones, 4);
            state
        })
    }
}

/// [`prove_products`] on `leaves` without their leaf level (`values` empty), which `rebuilt` builds where the leaf
/// layer reads it: the same proof.
pub(crate) fn prove_products_rebuilt(
    leaves: [Leaves; N_BUS_TREES],
    rebuilt: &Rebuilt<'_>,
    ps: &mut ProverState,
) -> Products {
    assert!(
        leaves.iter().all(|lane| lane.values.is_empty()) && crate::log2_ceil_usize(rebuilt.lens[0]) >= Rebuilt::MIN_MU,
        "a leaf level that is not stored, of a layer of three rounds or more"
    );
    prove_products_with(leaves, ps, true, Some(rebuilt))
}

/// `Σ_t λ^t message_t`, by Horner.
fn batch(messages: [[F192; 4]; N_BUS_TREES], lambda: F192) -> [F192; 4] {
    std::array::from_fn(|k| {
        messages
            .iter()
            .rev()
            .fold(F192::ZERO, |acc, message| message[k] + lambda * acc)
    })
}

/// The products' proof, a tall layer's rounds two per pass when `two_rounds` is set. Either way the proof is the same.
/// The leaf level is `rebuilt`'s if it is not stored.
fn prove_products_with(
    leaves: [Leaves; N_BUS_TREES],
    ps: &mut ProverState,
    two_rounds: bool,
    rebuilt: Option<&Rebuilt<'_>>,
) -> Products {
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
    let _ = two_rounds;
    let lens = rebuilt.map_or_else(
        || leaves.each_ref().map(|lane| lane.values.len()),
        |rebuilt| rebuilt.lens,
    );
    let mu = crate::log2_ceil_usize(lens[0]);
    assert!(
        lens.iter().all(|&n| n != 0 && n <= 1 << mu),
        "batched trees must be nonempty prefixes of the first tree's logical tree"
    );
    // In leaves; a layer's rows over level `l` are runs of `2^(l + 2)` leaves.
    let identities = leaves.each_ref().map(|lane| lane.ones.clone());
    let mut layers = leaves.map(|lane| build_layers(lane, mu));
    let roots: [F192; N_BUS_TREES] = std::array::from_fn(|tree| layers[tree][mu][0]);
    assert_eq!(roots[0], roots[1], "push and pull products must agree");
    ps.add_scalar(roots[0]);
    ps.add_scalar(roots[2]);
    let mut point = Vec::new();
    let mut values = roots;

    let mut layer = mu;
    while layer > 0 {
        let lambda = ps.sample();
        let round_count = mu - layer;
        if layer % 2 == 1 {
            debug_assert_eq!(round_count, 0, "only the root-most layer may be binary");
            let tails: [[F192; 2]; N_BUS_TREES] = std::array::from_fn(|tree| {
                let below = &layers[tree][layer - 1];
                match below.as_slice() {
                    [left, right] => [*left, *right],
                    [left] => [*left, F192::ONE],
                    _ => unreachable!("the root's children have at most two explicit nodes"),
                }
            });
            for tail in &tails {
                ps.add_scalars(tail);
            }
            let challenge = ps.sample();
            for (value, [left, right]) in values.iter_mut().zip(tails) {
                *value = interp(left, right, challenge);
            }
            point = vec![challenge];
            layer -= 1;
            continue;
        }

        let width = 1usize << round_count;
        let mut trees: [QuaternaryLayerState; N_BUS_TREES] =
            std::array::from_fn(|tree| QuaternaryLayerState::new(std::mem::take(&mut layers[tree][layer - 2]), width));
        // The rows made of identity leaves only: they add nothing to a round message, and fold to the identity.
        for (tree, ones) in trees.iter_mut().zip(&identities) {
            tree.ones = coarsen(ones, layer);
        }
        let mut round_point = Vec::with_capacity(round_count);
        // A leaf level that is not stored gives empty states above: the first two rounds and the fold run on windows.
        if let (2, Some(rebuilt)) = (layer, rebuilt) {
            trees = rebuilt.leaf_layer(&identities, &point, width, lambda, ps, &mut round_point);
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
        if two_rounds && round_point.is_empty() {
            two_rounds::prove(&mut trees, &point, lambda, ps, &mut round_point);
        }
        let first = round_point.len();
        // Round `j` weights its pairs by `eq(point[1 + j..], ·)`.
        let mut messages = if first < round_count {
            let eq = SplitEq::new(&point[1 + first..]);
            trees.each_ref().map(|tree| tree.round_message(&eq))
        } else {
            [[F192::ZERO; 4]; N_BUS_TREES]
        };
        for round in first..round_count {
            let mut coeffs = batch(messages, lambda);
            // The kernel accumulates `q(0) + q(1)`, the wire carries `c1`. This is
            // `ProverState::add_round_poly(_, true)` bar its dropped `c0`, which the
            // claim fixes and the prover therefore never forms.
            coeffs[0] = coeffs[0] + coeffs[1] + coeffs[2] + coeffs[3];
            ps.add_scalars(&coeffs);
            let challenge = ps.sample();
            round_point.push(challenge);
            if round + 1 < round_count {
                let eq = SplitEq::new(&point[2 + round..]);
                messages = fold_and_message(&mut trees, challenge, &eq);
            } else {
                // The final round has no next message to weight, and needs the
                // fold alone. Both kernels stay for that reason; `fold` is not dead.
                for tree in &mut trees {
                    tree.fold(challenge);
                }
            }
        }

        for tree in &trees {
            ps.add_scalars(&tree.children());
        }
        let low_challenge = ps.sample();
        let high_challenge = ps.sample();
        for (value, tree) in values.iter_mut().zip(&trees) {
            let tail = tree.children();
            *value = interp(
                interp(tail[0], tail[1], low_challenge),
                interp(tail[2], tail[3], low_challenge),
                high_challenge,
            );
        }
        point = vec![low_challenge, high_challenge];
        point.extend_from_slice(&round_point);
        layer -= 2;
    }

    Products { point, values }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cpu::to_scalar;

    fn mle_eval_e(table: &[F192], point: &[F192]) -> F192 {
        assert_eq!(table.len(), 1 << point.len());
        let mut folded = table.to_vec();
        for &challenge in point {
            let half = folded.len() / 2;
            for row in 0..half {
                folded[row] = interp(folded[2 * row], folded[2 * row + 1], challenge);
            }
            folded.truncate(half);
        }
        folded[0]
    }

    fn element(i: usize, salt: usize) -> F192 {
        F192::new((17 * i + salt + 1) as u64, (i * i + 3) as u64, (i ^ salt) as u64)
    }

    #[test]
    fn quartic_round_message_matches_direct_evaluation() {
        for width in [2, 4, 8, 16, 1 << 11] {
            let below: Vec<F192> = (0..4 * width).map(|i| element(i, width)).collect();
            let state = QuaternaryLayerState::new(below, width);
            let point: Vec<F192> = (0..width.ilog2() - 1).map(|i| element(31 * i as usize, 5)).collect();
            let equality = eq_table(&point);
            let [difference, c2, c3, c4] = state.round_message(&SplitEq::new(&point));
            let direct = |point: F192| {
                (0..width / 2)
                    .map(|row| {
                        let values = [0, 1, 2, 3].map(|child| {
                            interp(state.values[8 * row + child], state.values[8 * row + 4 + child], point)
                        });
                        equality[row] * values[0] * values[1] * values[2] * values[3]
                    })
                    .sum::<F192>()
            };
            let c0 = direct(F192::ZERO);
            let c1 = difference + c2 + c3 + c4;
            for point in [F192::ZERO, F192::ONE, F192::Y, F192::Y.square()] {
                assert_eq!(
                    c0 + point * (c1 + point * (c2 + point * (c3 + point * c4))),
                    direct(point)
                );
            }
        }
    }

    /// The fused and the vertical kernels against the scalar fold and message, every round.
    #[test]
    fn fused_fold_matches_separate_fold_and_message() {
        for width in [4usize, 16, 1 << 11, 1 << 14] {
            let lens = [1, 4, 5, 7, 8, 9, 31, 32, 33, 4 * width - 5, 4 * width - 1, 4 * width];
            for three in lens.windows(3).filter(|l| l.iter().all(|&n| n <= 4 * width)) {
                let tree = |n: usize| QuaternaryLayerState::new((0..n).map(|i| element(i, n)).collect(), width);
                let mut reference = [three[0], three[1], three[2]].map(tree);
                let mut fused = [three[0], three[1], three[2]].map(tree);
                let point: Vec<F192> = (0..width.ilog2() - 1)
                    .map(|i| F192::new(31 + u64::from(i), 7, 3 * u64::from(i)))
                    .collect();
                let eq = SplitEq::new(&point);
                for (f, r) in fused.iter().zip(&reference) {
                    assert_eq!(f.round_message(&eq), r.round_message_scalar(&eq));
                }
                let mut round = 0;
                while reference[0].logical_rows > 2 {
                    round += 1;
                    let challenge = F192::new(reference[0].logical_rows as u64, 13, 29);
                    let eq = SplitEq::new(&point[round..]);
                    let messages = fold_and_message(&mut fused, challenge, &eq);
                    for (r, message) in reference.iter_mut().zip(messages) {
                        r.fold_scalar(challenge);
                        assert_eq!(message, r.round_message_scalar(&eq), "width={width}, lens={three:?}");
                    }
                }
                for (f, r) in fused.iter_mut().zip(&mut reference) {
                    r.fold(F192::Y);
                    f.fold(F192::Y);
                    assert_eq!(f.children(), r.children());
                }
            }
        }
    }

    /// A folded layer of [`STREAM_MIN_BYTES`] or more, which x86 writes with streaming stores, has the rows of the fold
    /// of its first rows alone, which it stores as usual.
    #[test]
    fn a_large_fold_matches_the_fold_of_its_first_rows() {
        let (width, first) = (1 << 20, 1 << 10);
        let mut large = QuaternaryLayerState::new((0..4 * width).map(|i| element(i, 0)).collect(), width);
        let mut small = QuaternaryLayerState::new(large.values[..4 * first].to_vec(), first);
        large.fold_scalar(F192::Y);
        small.fold_scalar(F192::Y);
        assert_eq!(large.values[..2 * first], small.values);
    }

    /// A layer of `n` stored children whose rows `ones` are the identity, and known to be.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    fn layer_with_ones(n: usize, width: usize, ones: &[Range<usize>]) -> QuaternaryLayerState {
        let mut values: Vec<F192> = (0..n).map(|i| element(i, n)).collect();
        for row in ones.iter().flat_map(|r| r.clone()) {
            for v in values.iter_mut().skip(4 * row).take(4) {
                *v = F192::ONE;
            }
        }
        let mut state = QuaternaryLayerState::new(values, width);
        state.ones = ones.iter().filter(|r| 4 * r.end <= n).cloned().collect();
        state
    }

    /// The wire's form of a scalar kernel's message: `c1` in place of `q(0) + q(1)`.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    fn wire([sum, c2, c3, c4]: [F192; 4]) -> [F192; 4] {
        [sum + c2 + c3 + c4, c2, c3, c4]
    }

    /// The round pairs and the double fold, against the scalar rounds they replace, pass after pass.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    #[test]
    fn two_rounds_per_pass_match_single_rounds() {
        for width in [1usize << 7, 1 << 11, 1 << 14] {
            let ones = [5..9, 40..100, 301..1000, width / 2 + 3..width / 2 + 333];
            let lens = [
                [4 * width, 4 * width - 5, 2 * width + 3],
                [4 * width - 1, 33, width + 1],
                [4 * width - 60, 4 * width - 64, 4 * width - 68],
            ];
            for lens in lens {
                let ones: Vec<_> = ones.iter().filter(|r| r.end <= width).cloned().collect();
                let point: Vec<F192> = (0..width.ilog2())
                    .map(|i| F192::new(31 + u64::from(i), 7, 11))
                    .collect();
                let eq = |round: usize| SplitEq::new(&point[round..]);
                let mut reference = lens.map(|n| layer_with_ones(n, width, &ones));
                let mut paired = lens.map(|n| layer_with_ones(n, width, &ones));
                let mut pairs = two_rounds::round_pairs(paired.each_ref().map(two_rounds::rows), &eq(2));
                let mut round = 0;
                loop {
                    let challenges = [F192::new(5 + round as u64, 6, 7), F192::new(9, 10 + round as u64, 11)];
                    for ((pair, r), n) in pairs.iter().zip(&mut reference).zip(lens) {
                        assert_eq!(
                            pair.first_round(point[round + 1]),
                            wire(r.round_message_scalar(&eq(round + 1)))
                        );
                        r.fold_scalar(challenges[0]);
                        let second = wire(r.round_message_scalar(&eq(round + 2)));
                        assert_eq!(
                            pair.second_round(challenges[0]),
                            second,
                            "width={width}, n={n}, round={round}"
                        );
                        r.fold_scalar(challenges[1]);
                    }
                    // A round pair needs a whole group of eight blocks: three variables past the pair's two.
                    let eq = (round + 7 <= point.len()).then(|| eq(round + 4));
                    let (folded, next) =
                        two_rounds::fold(paired.each_ref().map(two_rounds::rows), challenges, eq.as_ref());
                    for ((tree, values), r) in paired.iter_mut().zip(folded).zip(&reference) {
                        assert_eq!(values, r.values, "width={width}, lens={lens:?}, round={round}");
                        tree.values = values;
                        tree.logical_rows >>= 2;
                        tree.ones = coarsen(&tree.ones, 2);
                    }
                    round += 2;
                    match next {
                        Some(next) => pairs = next,
                        None => break,
                    }
                }
            }
        }
    }

    /// Two rounds per pass leave the proof and the claim it reduces to unchanged, identity runs and an implicit
    /// identity suffix included. An odd `mu` hands a layer to the single rounds at an odd height.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    #[test]
    fn two_rounds_per_pass_leave_the_proof_unchanged() {
        for mu in [17, 18] {
            let lengths = [(1usize << mu) - 3, (1 << (mu - 1)) + 5, (1 << (mu - 2)) + 7];
            let ones = [1000..5000, 40_003..60_017, 65_536..70_000];
            let mut leaves: [Vec<F192>; 3] = std::array::from_fn(|lane| {
                (0..lengths[lane])
                    .map(|row| {
                        if ones.iter().any(|r| r.contains(&row)) {
                            F192::ONE
                        } else {
                            F192::new((3 + row + lane * 10_007) as u64, row as u64, lane as u64)
                        }
                    })
                    .collect()
            });
            balance(&mut leaves);
            let tree = |lane: &Vec<F192>| {
                let mut tree = Leaves::new(lane.clone());
                tree.ones = ones.iter().filter(|r| r.end <= lane.len()).cloned().collect();
                tree
            };
            let [paired, single] = [true, false].map(|two_rounds| {
                let mut ps = ProverState::from_label(b"two-round-radix-four-gkr-test");
                let proved = prove_products_with(leaves.each_ref().map(tree), &mut ps, two_rounds, None);
                (proved.point, proved.values, ps.into_proof())
            });
            assert!(paired == single, "two rounds per pass changed the proof, mu={mu}");
            let (point, values, _) = paired;
            for lane in 0..3 {
                let mut dense = leaves[lane].clone();
                dense.resize(1 << mu, F192::ONE);
                assert_eq!(values[lane], mle_eval_e(&dense, &point), "mu={mu}, lane={lane}");
            }
        }
    }

    #[test]
    fn level_products_match_scalar() {
        for len in [4, 5, 63, 64, 65, 4 << 12, (4 << 12) + 3, (4 << 13) - 1] {
            let current: Vec<F192> = (0..len).map(|i| element(i, 3)).collect();
            let want: Vec<F192> = current.chunks(4).map(|c| c.iter().product()).collect();
            assert_eq!(next_level(&current), want, "len={len}");
        }
    }

    fn product(lane: &[F192]) -> F192 {
        lane.iter().copied().product()
    }

    /// Rescale lane 1's last leaf so its product matches lane 0's, as the bus's two sides do.
    fn balance(leaves: &mut [Vec<F192>; 3]) {
        let last = leaves[1].len() - 1;
        leaves[1][last] = F192::ONE;
        leaves[1][last] = product(&leaves[0]) * product(&leaves[1]).inv();
    }

    #[test]
    fn radix_four_claims_are_true_at_even_and_odd_depths() {
        for mu in 0..=10 {
            let mut leaves: [Vec<F192>; 3] = [0, 1, 2].map(|lane| {
                (0..1usize << mu)
                    .map(|row| {
                        F192::new(
                            (1 + row + lane * 100_003) as u64,
                            (row + lane) as u64,
                            (row * lane) as u64,
                        )
                    })
                    .collect()
            });
            balance(&mut leaves);
            let mut ps = ProverState::from_label(b"radix-four-gkr-test");
            let proved = prove_products(leaves.each_ref().map(|l| Leaves::new(l.to_vec())), &mut ps);
            let proof = ps.into_proof();
            assert_eq!(
                proof[..48],
                [product(&leaves[0]), product(&leaves[2])]
                    .map(|x| to_scalar(&x).to_bytes())
                    .concat()
            );
            for lane in 0..3 {
                assert_eq!(proved.values[lane], mle_eval_e(&leaves[lane], &proved.point));
            }
        }
    }

    #[test]
    fn implicit_identity_suffix_matches_dense_padding() {
        for mu in 3..=10 {
            let lengths = [(1usize << mu) - 3, (1usize << (mu - 1)) + 1, (1usize << (mu - 2)) + 3];
            let mut leaves: [Vec<F192>; 3] = std::array::from_fn(|lane| {
                (0..lengths[lane])
                    .map(|row| {
                        F192::new(
                            (3 + row + lane * 10_007) as u64,
                            (row + lane) as u64,
                            (row ^ lane) as u64,
                        )
                    })
                    .collect()
            });
            balance(&mut leaves);
            let dense = leaves.each_ref().map(|lane| {
                let mut padded = lane.clone();
                padded.resize(1 << mu, F192::ONE);
                padded
            });
            let mut sparse_ps = ProverState::from_label(b"sparse-radix-four-gkr-test");
            let proved = prove_products(leaves.each_ref().map(|l| Leaves::new(l.to_vec())), &mut sparse_ps);
            for lane in 0..3 {
                assert_eq!(proved.values[lane], mle_eval_e(&dense[lane], &proved.point));
            }
            let proof = sparse_ps.into_proof();
            assert_eq!(
                proof[..48],
                [product(&dense[0]), product(&dense[2])]
                    .map(|x| to_scalar(&x).to_bytes())
                    .concat()
            );
            let mut dense_ps = ProverState::from_label(b"sparse-radix-four-gkr-test");
            let dense_proved = prove_products(dense.each_ref().map(|l| Leaves::new(l.to_vec())), &mut dense_ps);
            assert_eq!(dense_proved.point, proved.point);
            assert_eq!(dense_proved.values, proved.values);
            assert_eq!(dense_ps.into_proof(), proof);
        }
    }
}
