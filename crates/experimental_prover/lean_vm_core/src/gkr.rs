//! The grand product via GKR (§sec:gkr): given leaves `v_0…v_{2^μ-1}`, prove the
//! root `P = ∏ v_k` of the product tree, reducing the root to one leaf evaluation
//! `Ṽ_0(ζ)`. Two binary levels are contracted at a time: a radix-four layer has
//! relation `V_i(x)=∏_{a,b∈{0,1}}V_{i-2}(a,b,x)`. Its normalized eq-trick
//! sumcheck has degree four. An odd-depth tree starts with one binary layer.
//! Leaves and every layer are `E`-valued (the bus fingerprints mix `K`-columns
//! into `E` upstream, [`crate::leaf`]), except the count tree's where the vertical
//! kernels run (`BASE`): those are in `K`, and a large layer stays there until its
//! first fold.
//!
//! With VPCLMULQDQ the large rounds run eight pairs of rows at a time in transposed form
//! (`vertical`), and skip the runs of rows known to be the identity.

use std::mem::MaybeUninit;
use std::ops::Range;

use crate::PAR_THRESHOLD;
use crate::transcript::ProverState;
use primitives::field::{F64, F128, F128Unreduced, mul_unreduced4, mul2, mul4};
use primitives::multilinear::{eq_table, interp};
use primitives::stream::Stream;
use verifier::N_BUS_TREES;

/// Rows per parallel window: enough tasks to keep every thread fed, but not so few
/// rows per task that dispatch dominates.
fn window_rows(total: usize) -> usize {
    let tasks = parallel::num_threads() * 16;
    total.div_ceil(tasks).clamp(64, 1 << 10)
}

fn add4(a: [F128; 4], b: [F128; 4]) -> [F128; 4] {
    std::array::from_fn(|i| a[i] + b[i])
}

/// `Σ_t f(t)` over `0..tasks`, in parallel when asked.
fn sum_tasks(tasks: usize, parallel: bool, f: impl Fn(usize) -> [F128; 4] + Sync) -> [F128; 4] {
    if parallel {
        parallel::map_reduce(tasks, || [F128::ZERO; 4], f, add4)
    } else {
        (0..tasks).map(f).fold([F128::ZERO; 4], add4)
    }
}

/// `out[i] = ∏ current[4i..4i+4]`, for `out.len() == current.len() / 4`. Returns `out`, written.
pub(crate) fn products_into<'o>(current: &[F128], out: &'o mut [MaybeUninit<F128>]) -> &'o mut [F128] {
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

/// `out[i] = ∏ current[4i..4i+4]` in `K`, for `out.len() == current.len() / 4`. Returns `out`, written.
pub(crate) fn products_into_base<'o>(current: &[F64], out: &'o mut [MaybeUninit<F64>]) -> &'o mut [F64] {
    assert_eq!(out.len(), current.len() / 4, "a product per four-tuple");
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    let done = {
        cfg_select! {
            target_feature = "avx512f" => { use primitives::field::x8::F64x8 as K; const N: usize = 8; }
            _ => { use primitives::field::x4::F64x4 as K; const N: usize = 4; }
        }
        let (chunks, _) = out.as_chunks_mut::<N>();
        for (slot, run) in chunks.iter_mut().zip(current.as_chunks::<{ 4 * N }>().0) {
            let [a, b, c, d] = K::load_transposed(run);
            slot.write_copy_of_slice(&((a * b) * (c * d)).to_array());
        }
        N * chunks.len()
    };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq")))]
    let done = 0;
    for (row, slot) in out.iter_mut().enumerate().skip(done) {
        let t = &current[4 * row..4 * row + 4];
        slot.write((t[0] * t[1]) * (t[2] * t[3]));
    }
    // SAFETY: the lanes wrote the first `done` slots, and the loop every one after them.
    unsafe { out.assume_init_mut() }
}

/// A product tree's values: `E`, or `K` where every leaf is.
pub(crate) trait Value:
    Copy + primitives::Plain + Send + Sync + std::ops::Mul<Output = Self> + std::iter::Product
{
    const ONE: Self;
    /// `e`, which is in `Self`.
    fn from_ext(e: F128) -> Self;
    /// `out[i] = ∏ current[4i..4i+4]`, for `out.len() == current.len() / 4`. Returns `out`, written.
    fn products_into<'o>(current: &[Self], out: &'o mut [MaybeUninit<Self>]) -> &'o mut [Self];
}

impl Value for F128 {
    const ONE: Self = F128::ONE;
    fn from_ext(e: F128) -> Self {
        e
    }
    fn products_into<'o>(current: &[Self], out: &'o mut [MaybeUninit<Self>]) -> &'o mut [Self] {
        products_into(current, out)
    }
}

impl Value for F64 {
    const ONE: Self = F64::ONE;
    fn from_ext(e: F128) -> Self {
        e.as_base().expect("a value in K")
    }
    fn products_into<'o>(current: &[Self], out: &'o mut [MaybeUninit<Self>]) -> &'o mut [Self] {
        products_into_base(current, out)
    }
}

/// A level of `n` values, not yet written, with room for the identity tuple tail the layer
/// state pads it to, so that padding never reallocates and copies the level.
pub(crate) fn level<T>(n: usize) -> Vec<MaybeUninit<T>> {
    let mut values = primitives::uninit_vec(n.next_multiple_of(4));
    values.truncate(n);
    values
}

/// The level above `current`: the product of each four-tuple, an incomplete last one
/// padded with the identity.
fn next_level<T: Value>(current: &[T]) -> Vec<T> {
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
            let stage = T::products_into(&current[start..start + 4 * stage.len()], stage);
            // SAFETY: the region drops at the end of this statement, before anything else accesses what it copies.
            unsafe { Stream::new() }.copy(destination, stage);
        });
    } else {
        T::products_into(&current[..4 * full_rows], &mut next[..full_rows]);
    }
    let tail = &current[4 * full_rows..];
    if !tail.is_empty() {
        let child = |index| tail.get(index).copied().unwrap_or(T::ONE);
        next[full_rows].write((child(0) * child(1)) * (child(2) * child(3)));
    }
    // SAFETY: the products wrote `next[..full_rows]`, and the tail its last slot, if any.
    unsafe { primitives::assume_init_vec(next) }
}

/// A level of a product tree: in `E`, or in `K` while every value is, as the count tree's are.
#[derive(Clone)]
pub(crate) enum Level {
    Ext(Vec<F128>),
    Base(Vec<F64>),
}

impl Default for Level {
    fn default() -> Self {
        Self::Ext(Vec::new())
    }
}

impl Level {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Ext(v) => v.len(),
            Self::Base(v) => v.len(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Value `i`, in `E`.
    pub(crate) fn get(&self, i: usize) -> F128 {
        match self {
            Self::Ext(v) => v[i],
            Self::Base(v) => v[i].into(),
        }
    }

    /// Every value, in `E`.
    pub(crate) fn into_ext(self) -> Vec<F128> {
        match self {
            Self::Ext(v) => v,
            Self::Base(v) => v.into_iter().map(F128::from).collect(),
        }
    }

    fn next(&self) -> Self {
        match self {
            Self::Ext(v) => Self::Ext(next_level(v)),
            Self::Base(v) => Self::Base(next_level(v)),
        }
    }

    /// The root over a level of one or two nodes.
    fn root(&self) -> Self {
        fn root<T: Value>(v: &[T]) -> Vec<T> {
            match v {
                [root] => vec![*root],
                [left, right] => vec![*left * *right],
                _ => unreachable!("the final binary layer has at most two explicit nodes"),
            }
        }
        match self {
            Self::Ext(v) => Self::Ext(root(v)),
            Self::Base(v) => Self::Base(root(v)),
        }
    }
}

/// A tree's leaves, with the two levels above them, which the leaf builder forms while
/// the leaves are in cache, and its runs of identity leaves.
#[derive(Clone)]
pub(crate) struct Leaves {
    pub(crate) values: Level,
    /// `fours[i] = ∏ values[4i..4i+4]`, and `sixteens` likewise over `fours`, an
    /// incomplete last four-tuple padded with the identity.
    pub(crate) fours: Level,
    pub(crate) sixteens: Level,
    /// Runs of identity leaves among `values`, sorted, which the GKR rounds above them
    /// need neither read nor write.
    pub(crate) ones: Vec<Range<usize>>,
}

impl Leaves {
    #[cfg(test)]
    pub(crate) fn new(values: Vec<F128>) -> Self {
        let fours = next_level(&values);
        let sixteens = next_level(&fours);
        Self {
            values: Level::Ext(values),
            fours: Level::Ext(fours),
            sixteens: Level::Ext(sixteens),
            ones: Vec::new(),
        }
    }
}

/// Build only the levels consumed by radix four: `0,2,4,…`, plus a final
/// binary root when the logical depth is odd.
fn build_layers(leaves: Leaves, mu: usize) -> Vec<Level> {
    // The leaf level alone is large at production sizes, and every level dies
    // with the proof.
    let mut layers: Vec<Level> = (0..=mu).map(|_| Level::default()).collect();
    layers[0] = leaves.values;
    let mut level = 0;
    for (given, below) in [(2, leaves.fours), (4, leaves.sixteens)] {
        if given <= mu {
            layers[given] = below;
            level = given;
        }
    }
    while level + 2 <= mu {
        let next = layers[level].next();
        level += 2;
        layers[level] = next;
    }
    if level < mu {
        layers[mu] = layers[level].root();
    }
    layers
}

/// `eq(vars, ·)` as the tensor product of a table over its low `lo_bits` variables
/// and one over the rest. A sum against it weights each term by the low factor and
/// each block of `2^lo_bits` terms by the high one, so the full table is never built,
/// nor marginalized round after round.
struct SplitEq {
    lo: Vec<F128>,
    hi: Vec<F128>,
    lo_bits: usize,
    /// `lo` eight entries at a time, for the vertical kernels.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    lo8: Vec<vertical::F128x8>,
}

impl SplitEq {
    fn new(vars: &[F128]) -> Self {
        let lo_bits = vars.len().div_ceil(2).max(vars.len().min(3));
        let (low, high) = vars.split_at(lo_bits);
        let lo = eq_table(low);
        Self {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
            lo8: lo.as_chunks::<8>().0.iter().map(vertical::F128x8::from_array).collect(),
            lo,
            hi: eq_table(high),
            lo_bits,
        }
    }

    /// `Σ_{p ∈ range} eq(p)·f(p)`, where `term(p, w)` is `f(p)` already weighted by `w`,
    /// the low factor of `eq(p)`.
    #[inline]
    fn sum(&self, range: Range<usize>, term: impl Fn(usize, F128) -> [F128Unreduced; 4]) -> [F128; 4] {
        let mask = (1usize << self.lo_bits) - 1;
        let mut total = [F128::ZERO; 4];
        let mut start = range.start;
        while start < range.end {
            let block = start >> self.lo_bits;
            let end = range.end.min((block + 1) << self.lo_bits);
            let block_sum = (start..end).fold([F128Unreduced::ZERO; 4], |mut acc, p| {
                let t = term(p, self.lo[p & mask]);
                for i in 0..4 {
                    acc[i] ^= t[i];
                }
                acc
            });
            total = add4(total, mul4([self.hi[block]; 4], block_sum.map(F128Unreduced::reduce)));
            start = end;
        }
        total
    }
}

/// The `eq`-weighted message terms of one pair, from each child's line `[value at 0, slope]`.
/// The weight scales child 0's line, and with it every product: two products rather than four.
#[inline(always)]
fn quartic_summand(lines: [[F128; 2]; 4], equality: F128) -> [F128Unreduced; 4] {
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

/// Whether the scalar kernels, and the leaf builder's products, skip the rows known to
/// be the identity: they contribute nothing to a round message and fold to the
/// identity. Not yet measured on aarch64, so it keeps computing them.
pub(crate) const SKIP_IDENTITY: bool = cfg!(target_arch = "x86_64");

/// Whether a tree whose leaves are in `K` is held there: only the vertical kernels read `K` rows, and elsewhere
/// widening them costs more than the `K` products save.
pub(crate) const BASE: bool = cfg!(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "vpclmulqdq"
));

/// Below this logical height a layer runs the scalar kernels.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
const VERTICAL_ROWS: usize = 1 << 10;

/// Two binary product levels contracted into one degree-four layer.
struct QuaternaryLayerState {
    /// Four child tables interleaved in their original order. This lets the
    /// prover consume a product-tree level without first transposing it.
    values: Vec<F128>,
    /// Logical row count after identity padding. `values` stores an arbitrary
    /// prefix; every omitted row is the constant four-tuple one.
    logical_rows: usize,
    /// Where the vertical kernels hold the rows, `values` or their own.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    held: vertical::Held,
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    spare: Vec<MaybeUninit<vertical::Group>>,
    /// Runs of rows known to be the identity, sorted: the kernels skip them, and
    /// the vertical ones leave their groups unwritten.
    ones: Vec<Range<usize>>,
}

impl QuaternaryLayerState {
    fn new(level: Level, width: usize) -> Self {
        // Materialize only the incomplete final four-tuple. Every complete
        // all-one row after the arbitrary explicit prefix remains implicit.
        fn pad<T: Value>(mut values: Vec<T>) -> Vec<T> {
            values.resize(4 * values.len().max(1).div_ceil(4), T::ONE);
            values
        }
        debug_assert!(level.len() <= 4 * width);
        // The vertical kernels read `K` rows as they are; the scalar ones take them in `E`.
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
        let (values, held) = match level {
            Level::Base(base) if width >= VERTICAL_ROWS => (Vec::new(), vertical::Held::Base(pad(base))),
            level => (pad(level.into_ext()), vertical::Held::Rows),
        };
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq")))]
        let values = pad(level.into_ext());
        Self {
            values,
            logical_rows: width,
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
            held,
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
            spare: Vec::new(),
            ones: Vec::new(),
        }
    }

    /// `(q(0)+q(1), [X²]q, [X³]q, [X⁴]q)`.
    fn round_message(&self, eq: &SplitEq) -> [F128; 4] {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
        if self.logical_rows >= VERTICAL_ROWS {
            let data = vertical::Data::of(&self.held, &self.values);
            return vertical::message(&vertical::Input { data, ones: &self.ones }, eq);
        }
        self.round_message_scalar(eq)
    }

    fn fold(&mut self, challenge: F128) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
        self.leave_groups();
        self.fold_scalar(challenge);
    }

    /// The vertical kernels' view of the rows, and the buffer the fold writes.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    fn split(&mut self) -> (vertical::Input<'_>, &mut Vec<MaybeUninit<vertical::Group>>) {
        let data = vertical::Data::of(&self.held, &self.values);
        (vertical::Input { data, ones: &self.ones }, &mut self.spare)
    }

    /// Move the rows back into `values` for the scalar kernels.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    fn leave_groups(&mut self) {
        match std::mem::replace(&mut self.held, vertical::Held::Rows) {
            vertical::Held::Rows => {}
            vertical::Held::Base(_) => unreachable!("a vertical fold reads `K` rows first"),
            vertical::Held::Groups(groups) => {
                self.values = vertical::to_rows(&groups, &self.ones);
                self.spare = Vec::new();
            }
        }
    }

    fn round_message_scalar(&self, eq: &SplitEq) -> [F128; 4] {
        let stored_rows = self.values.len() / 4;
        let full_pairs = stored_rows / 2;
        let summand = |pair: usize, weight: F128| -> [F128Unreduced; 4] {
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
                .fold([F128::ZERO; 4], |acc, (run, _)| add4(acc, eq.sum(run, summand)))
        };
        let mut message = sum_tasks(full_pairs.div_ceil(rows), full_pairs >= PAR_THRESHOLD, window);
        if !stored_rows.is_multiple_of(2) {
            let tail = eq.sum(full_pairs..full_pairs + 1, |pair, weight| {
                let lo = 8 * pair;
                let lines = [0, 1, 2, 3].map(|child| {
                    let at_zero = self.values[lo + child];
                    [at_zero, at_zero + F128::ONE]
                });
                quartic_summand(lines, weight)
            });
            message = add4(message, tail);
        }
        message
    }

    fn fold_scalar(&mut self, challenge: F128) {
        let stored_rows = self.values.len() / 4;
        let full_rows = stored_rows / 2;
        let rows = stored_rows.div_ceil(2);
        let mut next = primitives::uninit_vec::<F128>(4 * rows);
        let values = &self.values;
        let identity = coarsen(&self.ones, 1);
        let fold_row = |row: usize, one: bool| -> [F128; 4] {
            if one {
                return [F128::ONE; 4];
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
        let window = |base: usize, destination: &mut [MaybeUninit<F128>]| {
            // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
            let stream = unsafe { Stream::new() };
            let mut rows = folded(base, destination.len() / 4);
            for slot in destination.chunks_mut(8) {
                let mut both = [F128::ZERO; 8];
                for (half, row) in both[..slot.len()].chunks_mut(4).zip(&mut rows) {
                    half.copy_from_slice(&row);
                }
                stream.copy(slot, &both[..slot.len()]);
            }
        };
        #[cfg(not(target_arch = "x86_64"))]
        let window = |base: usize, destination: &mut [MaybeUninit<F128>]| {
            let rows = folded(base, destination.len() / 4);
            for (slot, row) in destination.chunks_mut(4).zip(rows) {
                slot.write_copy_of_slice(&row);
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
                [0, 1, 2, 3].map(|child| self.values[lo + child] + F128::ONE),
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

    fn fold_and_message_scalar(&mut self, challenge: F128, eq: &SplitEq) -> [F128; 4] {
        let stored_rows = self.values.len() / 4;
        let rows = stored_rows.div_ceil(2);
        let mut next = primitives::uninit_vec::<F128>(4 * rows);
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
            let mut stage = [F128::ZERO; 8 * PAIRS];
            let end_row = (2 * end).min(rows);
            for (run, one) in runs(2 * first..end_row, &identity) {
                let staged = &mut stage[4 * (run.start - 2 * first)..4 * (run.end - 2 * first)];
                if one {
                    staged.fill(F128::ONE);
                    continue;
                }
                for (row, out) in run.zip(staged.as_chunks_mut::<4>().0) {
                    let lo = 8 * row;
                    let left = &values[lo..lo + 4];
                    let right = values.get(lo + 4..lo + 8).unwrap_or(&[F128::ONE; 4]);
                    let product = mul4(std::array::from_fn(|i| left[i] + right[i]), [challenge; 4]);
                    *out = std::array::from_fn(|i| left[i] + product[i]);
                }
            }
            let summand = |pair: usize, weight: F128| {
                let lo = 8 * (pair - first);
                let left = &stage[lo..lo + 4];
                let right = if 2 * pair + 1 < rows {
                    &stage[lo + 4..lo + 8]
                } else {
                    &[F128::ONE; 4]
                };
                let lines = std::array::from_fn(|i| [left[i], left[i] + right[i]]);
                quartic_summand(lines, weight)
            };
            let message = runs(first..end, &identity_pairs)
                .filter(|(_, ones)| !ones)
                .fold([F128::ZERO; 4], |acc, (run, _)| add4(acc, eq.sum(run, summand)));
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

    fn children(&self) -> [F128; 4] {
        debug_assert_eq!(self.values.len(), 4);
        debug_assert_eq!(self.logical_rows, 1);
        self.values[..4].try_into().unwrap()
    }
}

/// Fold every tree by `challenge`, returning the next round's messages.
fn fold_and_message(
    trees: &mut [QuaternaryLayerState; N_BUS_TREES],
    challenge: F128,
    eq: &SplitEq,
) -> [[F128; 4]; N_BUS_TREES] {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    {
        if trees[0].logical_rows >= VERTICAL_ROWS {
            let [a, b, c] = trees.each_mut().map(QuaternaryLayerState::split);
            let messages = vertical::fold([a.0, b.0, c.0], challenge, eq, [a.1, b.1, c.1]);
            for tree in trees.iter_mut() {
                let written = vertical::Held::Groups(std::mem::take(&mut tree.spare));
                if let vertical::Held::Groups(groups) = std::mem::replace(&mut tree.held, written) {
                    tree.spare = groups;
                }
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
/// product is lane-wise (`primitives::field::x8` on AVX-512, `f128x8`'s two halves
/// of `x4` lanes on AVX2). After its first fold a layer keeps its rows transposed,
/// in [`Group`]s, until it is small enough for the scalar kernels.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
mod vertical {
    use super::{N_BUS_TREES, SplitEq, Value, add4, coarsen, sum_tasks};
    use primitives::field::{F64, F128};
    // A message runs on `Lane`s: all eight lanes on AVX-512, and on AVX2 a four-lane half at a time, which
    // keeps its live set within the sixteen YMM registers.
    cfg_select! {
        target_feature = "avx512f" => {
            use primitives::field::x8::{F64x8 as KLane, F128x8 as Lane, Sum8 as Sum};
            pub(super) use primitives::field::x8::{F64x8, F128x8};
        }
        _ => {
            use primitives::field::x4::{F64x4 as KLane, F128x4 as Lane, Sum4 as Sum};
            pub(super) use primitives::field::f128x8::{F64x8, F128x8};
        }
    }
    use primitives::stream::Stream;
    use std::mem::MaybeUninit;
    use std::ops::Range;

    /// Whether `ones` covers `rows`.
    fn covered(ones: &[Range<usize>], rows: Range<usize>) -> bool {
        let i = ones.partition_point(|r| r.start <= rows.start);
        i > 0 && ones[i - 1].end >= rows.end
    }

    /// Eight pairs of rows: `g[4h + c]` lane `p` is child `c` of row `2p + h`.
    pub(super) type Group = [F128x8; 8];

    /// Groups per parallel task.
    const TASK: usize = 32;

    /// Eight lanes of rows, in `E` or in `K`.
    trait Wide: Copy {
        type Elem: Value;
        fn splat(e: Self::Elem) -> Self;
        /// Eight runs of eight consecutive elements, transposed: `out[j]` lane `p` is `src[8p + j]`.
        fn load_runs(src: &[Self::Elem; 64]) -> [Self; 8];
        /// Add the `eq`-weighted summands of a group's pairs to `acc`.
        fn add_message(group: &[Self; 8], eq: F128x8, acc: &mut [Sum; 4]);
        /// The line through `lo` and `hi` at `r`.
        fn line(lo: Self, hi: Self, r: F128x8) -> F128x8;
    }

    impl Wide for F128x8 {
        type Elem = F128;
        fn splat(e: F128) -> Self {
            F128x8::splat(e)
        }
        #[inline(always)]
        fn load_runs(src: &[F128; 64]) -> [Self; 8] {
            F128x8::load_runs(src)
        }
        #[inline(always)]
        fn add_message(group: &[Self; 8], eq: F128x8, acc: &mut [Sum; 4]) {
            cfg_select! {
                target_feature = "avx512f" => add_message(*group, eq, acc),
                _ => {
                    // One half after the other, unrolled: a loop over them runs slower.
                    let (e, h) = (eq.halves(), group.map(F128x8::halves));
                    add_message(h.map(|lanes| lanes[0]), e[0], acc);
                    add_message(h.map(|lanes| lanes[1]), e[1], acc);
                }
            }
        }
        #[inline(always)]
        fn line(lo: Self, hi: Self, r: F128x8) -> F128x8 {
            lo + r * (lo + hi)
        }
    }

    impl Wide for F64x8 {
        type Elem = F64;
        fn splat(e: F64) -> Self {
            F64x8::from_array(&[e; 8])
        }
        #[inline(always)]
        fn load_runs(src: &[F64; 64]) -> [Self; 8] {
            F64x8::load_runs(src)
        }
        #[inline(always)]
        fn add_message(group: &[Self; 8], eq: F128x8, acc: &mut [Sum; 4]) {
            cfg_select! {
                target_feature = "avx512f" => add_message_base(*group, eq, acc),
                _ => {
                    let (e, h) = (eq.halves(), group.map(F64x8::halves));
                    add_message_base(h.map(|lanes| lanes[0]), e[0], acc);
                    add_message_base(h.map(|lanes| lanes[1]), e[1], acc);
                }
            }
        }
        #[inline(always)]
        fn line(lo: Self, hi: Self, r: F128x8) -> F128x8 {
            F128x8::from(lo) + r.mul_base(lo + hi)
        }
    }

    /// Group `g` of a row table, the identity past its end.
    #[inline(always)]
    fn load<W: Wide>(values: &[W::Elem], g: usize) -> [W; 8] {
        match values.get(64 * g..64 * g + 64) {
            Some(run) => W::load_runs(run.try_into().unwrap()),
            None => {
                let mut padded = [W::Elem::ONE; 64];
                let tail = &values[(64 * g).min(values.len())..];
                padded[..tail.len()].copy_from_slice(tail);
                W::load_runs(&padded)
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

    /// [`add_message`] of pairs in `K`: each coefficient is `eq` times a `K` value, so the products stay in `K`
    /// and `eq` weighs each coefficient once.
    #[inline(always)]
    fn add_message_base(g: [KLane; 8], eq: Lane, acc: &mut [Sum; 4]) {
        let left0 = g[0] * g[1];
        let left2 = (g[0] + g[4]) * (g[1] + g[5]);
        let left1 = g[4] * g[5] + left0 + left2;
        let right0 = g[2] * g[3];
        let right2 = (g[2] + g[6]) * (g[3] + g[7]);
        let right1 = g[6] * g[7] + right0 + right2;
        let c0 = left0 * right0;
        let c4 = left2 * right2;
        let middle = left1 * right1;
        let at_one = (left0 + left1 + left2) * (right0 + right1 + right2);
        let cross_even = (left0 + left2) * (right0 + right2);
        let cross_high = (left1 + left2) * (right1 + right2);
        acc[0] ^= eq.mul_sum_base(c0 + at_one);
        acc[1] ^= eq.mul_sum_base(cross_even + c0 + c4 + middle);
        acc[2] ^= eq.mul_sum_base(cross_high + middle + c4);
        acc[3] ^= eq.mul_sum_base(c4);
    }

    /// A task's message: group sums under one high `eq` factor, flushed when it changes.
    struct Message<'a> {
        eq: &'a SplitEq,
        block: usize,
        sums: [Sum; 4],
        total: [F128; 4],
    }

    impl<'a> Message<'a> {
        fn new(eq: &'a SplitEq, first: usize) -> Self {
            Self {
                eq,
                block: first >> (eq.lo_bits - 3),
                sums: [Sum::ZERO; 4],
                total: [F128::ZERO; 4],
            }
        }

        #[inline(always)]
        fn add<W: Wide>(&mut self, g: usize, group: &[W; 8]) {
            let shift = self.eq.lo_bits - 3;
            if g >> shift != self.block {
                self.flush();
                self.block = g >> shift;
            }
            W::add_message(group, self.eq.lo8[g & ((1 << shift) - 1)], &mut self.sums);
        }

        fn flush(&mut self) {
            let sums = std::mem::replace(&mut self.sums, [Sum::ZERO; 4]).map(Sum::reduce);
            let scaled = primitives::field::mul4([self.eq.hi[self.block]; 4], sums);
            self.total = add4(self.total, scaled);
        }

        fn finish(mut self) -> [F128; 4] {
            self.flush();
            self.total
        }
    }

    /// The round message of a layer's rows; identity pairs add nothing.
    pub(super) fn message(input: &Input, eq: &SplitEq) -> [F128; 4] {
        fn sum<W: Wide>(input: &Input, eq: &SplitEq, group: impl Fn(usize) -> [W; 8] + Sync) -> [F128; 4] {
            let groups = input.len();
            sum_tasks(groups.div_ceil(TASK), groups > TASK, |task| {
                let mut message = Message::new(eq, task * TASK);
                for g in
                    (task * TASK..((task + 1) * TASK).min(groups)).filter(|g| !covered(input.ones, 16 * g..16 * g + 16))
                {
                    message.add(g, &group(g));
                }
                message.finish()
            })
        }
        match input.data {
            Data::Base(values) => sum(input, eq, |g| load::<F64x8>(values, g)),
            _ => sum(input, eq, |g| input.get(g)),
        }
    }

    /// Fold sixteen pairs, `a`'s then `b`'s, into the eight pairs their sixteen rows make.
    #[inline(always)]
    fn fold_pairs<W: Wide>(a: &[W; 8], b: &[W; 8], r: F128x8) -> Group {
        let fold = |g: &[W; 8], c: usize| W::line(g[c], g[4 + c], r);
        let mut out = [F128x8::splat(F128::ZERO); 8];
        for c in 0..4 {
            (out[c], out[4 + c]) = F128x8::even_odd(fold(a, c), fold(b, c));
        }
        out
    }

    /// Where a layer's rows are while the vertical kernels run.
    pub(super) enum Held {
        /// In the layer's `values`.
        Rows,
        /// In `K`, before the first fold.
        Base(Vec<F64>),
        /// What [`fold`] wrote: every group but those `ones` covers.
        Groups(Vec<MaybeUninit<Group>>),
    }

    /// [`Held`] rows, borrowed.
    pub(super) enum Data<'a> {
        Rows(&'a [F128]),
        Base(&'a [F64]),
        Groups(&'a [MaybeUninit<Group>]),
    }

    impl<'a> Data<'a> {
        pub(super) fn of(held: &'a Held, values: &'a [F128]) -> Self {
            match held {
                Held::Rows => Self::Rows(values),
                Held::Base(base) => Self::Base(base),
                Held::Groups(groups) => Self::Groups(groups),
            }
        }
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
                Data::Base(values) => values.len().div_ceil(64),
                Data::Groups(groups) => groups.len(),
            }
        }

        /// Group `g` of the row table `values`, the identity past its end or where `ones` says so.
        #[inline(always)]
        fn rows<W: Wide>(&self, values: &[W::Elem], g: usize) -> [W; 8] {
            if covered(self.ones, 16 * g..16 * g + 16) {
                return [W::splat(W::Elem::ONE); 8];
            }
            load(values, g)
        }

        /// Group `g`, in `E`.
        #[inline(always)]
        fn get(&self, g: usize) -> Group {
            match self.data {
                Data::Rows(values) => self.rows(values, g),
                Data::Base(values) => self.rows::<F64x8>(values, g).map(F128x8::from),
                Data::Groups(groups) => {
                    let ones = [F128x8::splat(F128::ONE); 8];
                    if covered(self.ones, 16 * g..16 * g + 16) {
                        return ones;
                    }
                    // SAFETY: `fold` wrote every group whose rows `ones` does not cover, and those of `g` are not.
                    groups.get(g).map_or(ones, |group| unsafe { group.assume_init() })
                }
            }
        }
    }

    /// Fold `groups` of a layer, `pairs(g)` folding group `g`'s rows, into `dst`, returning their message.
    ///
    /// # Safety
    ///
    /// `dst` holds `groups`, which no other task writes.
    #[inline(always)]
    unsafe fn fold_groups(
        groups: Range<usize>,
        ones: &[Range<usize>],
        dst: &parallel::SendPtr<MaybeUninit<Group>>,
        eq: &SplitEq,
        pairs: impl Fn(usize) -> Group,
    ) -> [F128; 4] {
        // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
        let stream = unsafe { Stream::new() };
        let mut message = Message::new(eq, groups.start);
        // Identity rows fold to identity rows, which add nothing, and their group is left unwritten.
        for g in groups.filter(|g| !covered(ones, 16 * g..16 * g + 16)) {
            let pairs = pairs(g);
            message.add(g, &pairs);
            // The next round reads it, long after this round's pass evicted it.
            // SAFETY: by the caller's contract.
            unsafe { stream.copy(dst.slice(g, 1), std::slice::from_ref(&pairs)) };
        }
        message.finish()
    }

    /// Fold every tree's rows by `challenge` into its `out`, in one dispatch for the
    /// three, returning the next round's messages.
    pub(super) fn fold(
        inputs: [Input; N_BUS_TREES],
        challenge: F128,
        eq: &SplitEq,
        outs: [&mut Vec<MaybeUninit<Group>>; N_BUS_TREES],
    ) -> [[F128; 4]; N_BUS_TREES] {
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
        let r = F128x8::splat(challenge);
        let ones = inputs.each_ref().map(|input| coarsen(input.ones, 1));
        let task = |i: usize| {
            let (t, first) = tasks[i];
            let (input, groups) = (&inputs[t], first..(first + TASK).min(n_out[t]));
            let mut messages = [[F128::ZERO; 4]; N_BUS_TREES];
            // SAFETY: tasks own disjoint groups of the outputs.
            messages[t] = unsafe {
                match input.data {
                    Data::Base(values) => fold_groups(groups, &ones[t], &dst[t], eq, |g| {
                        fold_pairs::<F64x8>(&input.rows(values, 2 * g), &input.rows(values, 2 * g + 1), r)
                    }),
                    _ => fold_groups(groups, &ones[t], &dst[t], eq, |g| {
                        fold_pairs(&input.get(2 * g), &input.get(2 * g + 1), r)
                    }),
                }
            };
            messages
        };
        let add = |a: [[F128; 4]; N_BUS_TREES], b: [[F128; 4]; N_BUS_TREES]| std::array::from_fn(|t| add4(a[t], b[t]));
        if n_out.iter().sum::<usize>() > PARALLEL {
            parallel::map_reduce(tasks.len(), || [[F128::ZERO; 4]; N_BUS_TREES], task, add)
        } else {
            (0..tasks.len()).map(task).fold([[F128::ZERO; 4]; N_BUS_TREES], add)
        }
    }

    /// The rows of what [`fold`] wrote, `ones` the runs it skipped.
    pub(super) fn to_rows(groups: &[MaybeUninit<Group>], ones: &[Range<usize>]) -> Vec<F128> {
        let mut values = vec![F128::ZERO; 64 * groups.len()];
        for (g, group) in groups.iter().enumerate() {
            if covered(ones, 16 * g..16 * g + 16) {
                values[64 * g..64 * g + 64].fill(F128::ONE);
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
    pub(super) fn products_into(current: &[F128], out: &mut [MaybeUninit<F128>]) -> usize {
        let product = |a: F128x8, b: F128x8, c: F128x8, d: F128x8| (a * b) * (c * d);
        let (chunks, _) = out.as_chunks_mut::<16>();
        for (slot, run) in chunks.iter_mut().zip(current.as_chunks::<64>().0) {
            let g = F128x8::load_runs(run);
            F128x8::store_interleaved(product(g[0], g[1], g[2], g[3]), product(g[4], g[5], g[6], g[7]), slot);
        }
        16 * chunks.len()
    }
}

/// The result of a batched grand-product proof: the leaf evaluations, all reduced to one shared point.
pub struct Products {
    pub point: Vec<F128>,
    pub values: [F128; N_BUS_TREES],
}

/// A sumcheck round's grind: its polynomial is `eq` times a product of four lines, degree five. In the bus's last
/// layer the challenge is also a coordinate of `ζ`, which the table sumcheck's zerocheck reads, one more: six, as
/// many bits.
pub const ROUND_GRIND: u32 = fiat_shamir::grinding_bits(4 + 1);
const _: () = assert!(fiat_shamir::grinding_bits(4 + 1 + 1) == ROUND_GRIND);

/// The grind before a layer's `y`, its `step` coordinates: the children's multilinear has degree `step` in them.
/// The last layer's are `ζ`'s first coordinates, which the bus's zerocheck also reads, `step` more (every table
/// sumcheck spans at least two variables, the KECCAK table's floor).
pub fn y_grind(step: usize, last: bool) -> u32 {
    fiat_shamir::grinding_bits((step << usize::from(last)) as u128)
}

/// Prove the bus's identity-padded grand products as one RLC-batched radix-four GKR: push, pull, then count. Push
/// and pull have one product by construction, so one root is sent for both, then the count's.
///
/// Per layer: a grind and the combiner `λ` (degree two in it), the sumcheck rounds (each its coefficients `c1..c4`,
/// then its grind and challenge), the trees' children, then a grind and `y`.
pub(crate) fn prove_products(leaves: [Leaves; N_BUS_TREES], ps: &mut ProverState) -> Products {
    let mu = crate::log2_ceil_usize(leaves[0].values.len());
    assert!(
        leaves
            .iter()
            .all(|lane| !lane.values.is_empty() && lane.values.len() <= 1 << mu),
        "batched trees must be nonempty prefixes of the first tree's logical tree"
    );
    // In leaves; a layer's rows over level `l` are runs of `2^(l + 2)` leaves.
    let identities = leaves.each_ref().map(|lane| lane.ones.clone());
    let mut layers = leaves.map(|lane| build_layers(lane, mu));
    let roots: [F128; N_BUS_TREES] = std::array::from_fn(|tree| layers[tree][mu].get(0));
    assert_eq!(roots[0], roots[1], "push and pull products must agree");
    ps.add_scalar(roots[0]);
    ps.add_scalar(roots[2]);
    let mut point = Vec::new();
    let mut values = roots;

    let mut layer = mu;
    while layer > 0 {
        ps.grind(fiat_shamir::grinding_bits(N_BUS_TREES as u128 - 1));
        let lambda = ps.sample();
        let round_count = mu - layer;
        if layer % 2 == 1 {
            debug_assert_eq!(round_count, 0, "only the root-most layer may be binary");
            let tails: [[F128; 2]; N_BUS_TREES] = std::array::from_fn(|tree| {
                let below = &layers[tree][layer - 1];
                match below.len() {
                    2 => [below.get(0), below.get(1)],
                    1 => [below.get(0), F128::ONE],
                    _ => unreachable!("the root's children have at most two explicit nodes"),
                }
            });
            for tail in &tails {
                ps.add_scalars(tail);
            }
            ps.grind(y_grind(1, layer == 1));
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
        if SKIP_IDENTITY {
            for (tree, ones) in trees.iter_mut().zip(&identities) {
                tree.ones = coarsen(ones, layer);
            }
        }
        let mut round_point = Vec::with_capacity(round_count);
        // Round `j` weights its pairs by `eq(point[1 + j..], ·)`.
        let mut messages = if round_count > 0 {
            let eq = SplitEq::new(&point[1..]);
            trees.each_ref().map(|tree| tree.round_message(&eq))
        } else {
            [[F128::ZERO; 4]; N_BUS_TREES]
        };
        for round in 0..round_count {
            // `Σ_t λ^t message_t`, by Horner.
            let mut coeffs = [0, 1, 2, 3].map(|coefficient| {
                messages
                    .iter()
                    .rev()
                    .fold(F128::ZERO, |acc, message| message[coefficient] + lambda * acc)
            });
            // The kernel accumulates `q(0) + q(1)`, the wire carries `c1`. This is
            // `ProverState::add_round_poly(_, true)` bar its dropped `c0`, which the
            // claim fixes and the prover therefore never forms.
            coeffs[0] = coeffs[0] + coeffs[1] + coeffs[2] + coeffs[3];
            ps.add_scalars(&coeffs);
            ps.grind(ROUND_GRIND);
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
        ps.grind(y_grind(2, layer == 2));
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

    fn mle_eval_e(table: &[F128], point: &[F128]) -> F128 {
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

    fn element(i: usize, salt: usize) -> F128 {
        F128::new((17 * i + salt + 1) as u64, (i * i + 3) as u64)
    }

    #[test]
    fn quartic_round_message_matches_direct_evaluation() {
        for width in [2, 4, 8, 16, 1 << 11] {
            let below: Vec<F128> = (0..4 * width).map(|i| element(i, width)).collect();
            let state = QuaternaryLayerState::new(Level::Ext(below), width);
            let point: Vec<F128> = (0..width.ilog2() - 1).map(|i| element(31 * i as usize, 5)).collect();
            let equality = eq_table(&point);
            let [difference, c2, c3, c4] = state.round_message(&SplitEq::new(&point));
            let direct = |point: F128| {
                (0..width / 2)
                    .map(|row| {
                        let values = [0, 1, 2, 3].map(|child| {
                            interp(state.values[8 * row + child], state.values[8 * row + 4 + child], point)
                        });
                        equality[row] * values[0] * values[1] * values[2] * values[3]
                    })
                    .sum::<F128>()
            };
            let c0 = direct(F128::ZERO);
            let c1 = difference + c2 + c3 + c4;
            for point in [F128::ZERO, F128::ONE, F128::Y, F128::Y.square()] {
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
                let tree =
                    |n: usize| QuaternaryLayerState::new(Level::Ext((0..n).map(|i| element(i, n)).collect()), width);
                // A count tree, in `K`: the reference reads it in `E`.
                let k: Vec<F64> = (0..three[2]).map(|i| F64(element(i, three[2]).c0)).collect();
                let count = |level| QuaternaryLayerState::new(level, width);
                let mut reference = [
                    tree(three[0]),
                    tree(three[1]),
                    count(Level::Ext(k.iter().map(|&k| k.into()).collect())),
                ];
                let mut fused = [tree(three[0]), tree(three[1]), count(Level::Base(k))];
                let point: Vec<F128> = (0..width.ilog2() - 1)
                    .map(|i| F128::new(31 + u64::from(i), 7))
                    .collect();
                let eq = SplitEq::new(&point);
                for (f, r) in fused.iter().zip(&reference) {
                    assert_eq!(f.round_message(&eq), r.round_message_scalar(&eq));
                }
                let mut round = 0;
                while reference[0].logical_rows > 2 {
                    round += 1;
                    let challenge = F128::new(reference[0].logical_rows as u64, 13);
                    let eq = SplitEq::new(&point[round..]);
                    let messages = fold_and_message(&mut fused, challenge, &eq);
                    for (r, message) in reference.iter_mut().zip(messages) {
                        r.fold_scalar(challenge);
                        assert_eq!(message, r.round_message_scalar(&eq), "width={width}, lens={three:?}");
                    }
                }
                for (f, r) in fused.iter_mut().zip(&mut reference) {
                    r.fold(F128::Y);
                    f.fold(F128::Y);
                    assert_eq!(f.children(), r.children());
                }
            }
        }
    }

    #[test]
    fn level_products_match_scalar() {
        for len in [4, 5, 63, 64, 65, 4 << 12, (4 << 12) + 3, (4 << 13) - 1] {
            let current: Vec<F128> = (0..len).map(|i| element(i, 3)).collect();
            let want: Vec<F128> = current.chunks(4).map(|c| c.iter().product()).collect();
            assert_eq!(next_level(&current), want, "len={len}");
            let base: Vec<F64> = (0..len).map(|i| F64(element(i, 3).c0)).collect();
            let want: Vec<F128> = base
                .chunks(4)
                .map(|c| c.iter().map(|&k| F128::from(k)).product())
                .collect();
            let got: Vec<F128> = next_level(&base).into_iter().map(F128::from).collect();
            assert_eq!(got, want, "len={len}, in K");
        }
    }

    fn product(lane: &[F128]) -> F128 {
        lane.iter().copied().product()
    }

    /// Rescale lane 1's last leaf so its product matches lane 0's, as the bus's two sides do.
    fn balance(leaves: &mut [Vec<F128>; 3]) {
        let last = leaves[1].len() - 1;
        leaves[1][last] = F128::ONE;
        leaves[1][last] = product(&leaves[0]) * product(&leaves[1]).inv();
    }

    #[test]
    fn radix_four_claims_are_true_at_even_and_odd_depths() {
        for mu in 0..=10 {
            let mut leaves: [Vec<F128>; 3] = [0, 1, 2].map(|lane| {
                (0..1usize << mu)
                    .map(|row| F128::new((1 + row + lane * 100_003) as u64, (row + lane) as u64))
                    .collect()
            });
            balance(&mut leaves);
            let mut ps = ProverState::from_label(b"radix-four-gkr-test");
            let proved = prove_products(leaves.each_ref().map(|l| Leaves::new(l.to_vec())), &mut ps);
            let stream = ps.into_proof().stream;
            assert_eq!(
                stream[..2],
                [product(&leaves[0]), product(&leaves[2])].map(|x| to_scalar(&x))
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
            let mut leaves: [Vec<F128>; 3] = std::array::from_fn(|lane| {
                (0..lengths[lane])
                    .map(|row| F128::new((3 + row + lane * 10_007) as u64, (row + lane) as u64))
                    .collect()
            });
            balance(&mut leaves);
            let dense = leaves.each_ref().map(|lane| {
                let mut padded = lane.clone();
                padded.resize(1 << mu, F128::ONE);
                padded
            });
            let mut sparse_ps = ProverState::from_label(b"sparse-radix-four-gkr-test");
            let proved = prove_products(leaves.each_ref().map(|l| Leaves::new(l.to_vec())), &mut sparse_ps);
            for lane in 0..3 {
                assert_eq!(proved.values[lane], mle_eval_e(&dense[lane], &proved.point));
            }
            let proof = sparse_ps.into_proof();
            assert_eq!(
                proof.stream[..2],
                [product(&dense[0]), product(&dense[2])].map(|x| to_scalar(&x))
            );
            let mut dense_ps = ProverState::from_label(b"sparse-radix-four-gkr-test");
            let dense_proved = prove_products(dense.each_ref().map(|l| Leaves::new(l.to_vec())), &mut dense_ps);
            assert_eq!(dense_proved.point, proved.point);
            assert_eq!(dense_proved.values, proved.values);
            assert_eq!(dense_ps.into_proof().stream, proof.stream);
        }
    }
}
