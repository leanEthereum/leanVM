//! The opening's weight as terms, and the projection of lanes onto them.
//!
//! A claim's weight is a product over the bits of the stack index `y = l * 2^lane_vars + x`, each bit
//! carrying a [`Factor`]. Splitting `x` into a low part `x_lo` of `m = min(10, lane_vars)` bits and a
//! block index `h` gives
//!
//! ```text
//!     claim:  lambda * L(l) * gamma(h) * pi(x_lo)
//!     ring:   Phi(e(x) * s(l)),   e(x) = e_lo(x_lo) * e_hi(h)
//! ```
//!
//! `Phi` is F2-linear, so a ring claim is `sum_w bit_w(e(x)) * Phi(basis_w * s(l))`. The weight is then
//! `b(l, x) = sum_t A(l, t) * K_t(x)` over one term per claim and 192 per ring claim, and the table
//! `P(l, t) = sum_x lane(l, x) * K_t(x)` of the stack's lanes takes their place in level 0's fold rounds.

use primitives::bit_fold::BitFold;
use primitives::bits::bit_transpose_64bytes;
use primitives::field::{Acc8, F64, F192, F192x8, Weights8, dot_base, msg_lone8_ext, xor_into8};
use std::mem::MaybeUninit;

use super::{RingSwitchOpen, StackClaim};
use crate::ntt::LaneShape;
use crate::ring_switch::{RingWeight, coordinate_basis};
use crate::tensor_algebra::{DEGREE_E, transpose_s_hat};
use crate::whir::InitialBasis;

/// Bits of a block's low part.
pub(super) const LOW_VARS: usize = 10;
/// Packing width: the bit rows of a block of words.
const ROWS: usize = 64;

/// `g * t`, elementwise.
fn scale8(t: &[F192; 8], g: F192) -> [F192; 8] {
    (F192x8::from_array(t) * F192x8::splat(g)).to_array()
}

/// What a weight does to one bit of the stack index.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Factor {
    /// The bit must take this value.
    Fixed(bool),
    /// `eq(p, bit)`.
    Eq(F192),
}

/// Appends `prod_i factors[i](bit i of x)` for every `x` to `out`.
fn extend_table(out: &mut Vec<F192>, factors: &[Factor]) {
    let start = out.len();
    out.reserve(1 << factors.len());
    out.push(F192::ONE);
    for &factor in factors {
        let len = out.len() - start;
        out.resize(start + 2 * len, F192::ZERO);
        for i in start..start + len {
            let v = out[i];
            match factor {
                Factor::Eq(p) => {
                    let high = v * p;
                    out[i + len] = high;
                    out[i] = v + high;
                }
                Factor::Fixed(true) => {
                    out[i + len] = v;
                    out[i] = F192::ZERO;
                }
                Factor::Fixed(false) => {}
            }
        }
    }
}

/// `prod_i factors[i](bit i of x)` for every `x`.
fn table(factors: &[Factor]) -> Vec<F192> {
    let mut out = Vec::new();
    extend_table(&mut out, factors);
    out
}

/// The factors on the low `bits` bits of the stack index of a claim at `point`, placed at `offset`.
fn point_factors(point: &[F192], offset: usize, bits: usize) -> Vec<Factor> {
    (0..bits)
        .map(|b| match point.get(b) {
            Some(&p) => Factor::Eq(p),
            None => Factor::Fixed((offset >> b) & 1 == 1),
        })
        .collect()
}

/// The claims that share one low factor list `pi`, and `pi`'s form.
struct Pattern {
    factors: Vec<Factor>,
    claims: Vec<usize>,
    low: Low,
    /// The blocks where some claim of the pattern is nonzero.
    /// No block if the projection of each claim of the pattern is known.
    active: Vec<bool>,
}

/// The table of `pi`: in vectors of eight for the lift, packed for the dot against a block.
struct Low {
    table: Vec<F192x8>,
    packed: Vec<Weights8>,
}

impl Low {
    fn new(factors: &[Factor]) -> Self {
        let table = table(factors);
        let packed = table.as_chunks::<8>().0.iter().map(Weights8::new).collect();
        let table = table.as_chunks::<8>().0.iter().map(F192x8::from_array).collect();
        Low { table, packed }
    }

    /// `sum_x block[x] * pi(x)`.
    fn dot(&self, block: &[F64]) -> F192 {
        dot_base(&self.packed, block).reduce()
    }
}

/// Adds each ring's pending fold of an ended run of equal blocks into its `sigma`, weighted by the run's mass.
fn flush(folds: &mut [Option<[F192; ROWS]>], masses: &mut [F192], sigmas: &mut [F192]) {
    for ((fold, mass), sigma) in folds.iter_mut().zip(masses).zip(sigmas.as_chunks_mut::<ROWS>().0) {
        if let Some(folded) = fold.take() {
            for (s, v) in sigma.as_chunks_mut::<8>().0.iter_mut().zip(folded.as_chunks::<8>().0) {
                xor_into8(s, &scale8(v, *mass));
            }
        }
        *mass = F192::ZERO;
    }
}

/// For each block of `2^LOW_VARS` words of `stack` (lanes of `lane_block` words, of `shapes` or none), whether it
/// equals the block before it. A block the shapes say is zero, and one after it, are not read and not tagged.
fn equal_blocks(stack: &[F64], lane_block: usize, shapes: &[LaneShape]) -> Vec<bool> {
    let blocks = primitives::cast_slice::<F64, u64>(stack)
        .as_chunks::<{ 1 << LOW_VARS }>()
        .0;
    let per_lane = lane_block >> LOW_VARS;
    let zero = |b: usize| zero_block(shapes, b / per_lane, b % per_lane, LOW_VARS);
    parallel::map_collect(blocks.len(), |b| {
        b > 0 && !zero(b) && !zero(b - 1) && blocks[b] == blocks[b - 1]
    })
}

/// Whether `shapes` (one a lane, or none) say block `h` of `2^low` words of lane `lane` is zero.
fn zero_block(shapes: &[LaneShape], lane: usize, h: usize, low: usize) -> bool {
    shapes
        .get(lane)
        .is_some_and(|shape| !shape.allows_range(h << low..(h + 1) << low))
}

/// A ring claim's block structure and where its terms sit.
struct Ring {
    /// Folds a bit row of a block against `e_lo`.
    fold: BitFold,
    /// `e_hi(h)` for every block.
    e_hi: Vec<F192>,
    point: Vec<F192>,
    /// Where `e` starts inside a lane block.
    x_offset: usize,
    /// The first of its 192 terms.
    first: usize,
}

/// The factored terms of the opening's weight.
pub(crate) struct Terms {
    /// Bits of a lane block.
    lane_vars: usize,
    /// Bits of a block's low part.
    low_vars: usize,
    /// `gamma(h)` of every claim, `1 << (lane_vars - low_vars)` blocks each.
    gamma: Vec<F192>,
    /// The blocks a claim's `gamma` is nonzero on, widened to whole vectors.
    ranges: Vec<std::ops::Range<usize>>,
    patterns: Vec<Pattern>,
    rings: Vec<Ring>,
    /// Tags the stack's blocks of `2^low_vars` words that equal their predecessor, or is empty.
    repeats: Vec<bool>,
    /// The claims whose projection onto each lane of the stack is known, which the sweep does not compute.
    known: Vec<(usize, Vec<F192>)>,
    /// The shape of each lane of the stack, or none: what they say is zero is not read.
    shapes: Vec<LaneShape>,
}

impl Terms {
    /// `gamma(h)` of claim `c` for every block.
    fn gamma(&self, c: usize) -> &[F192] {
        let n_blocks = 1 << (self.lane_vars - self.low_vars);
        &self.gamma[c * n_blocks..][..n_blocks]
    }

    /// The shape of each lane of the stack, or none.
    pub(crate) fn shapes(&self) -> &[LaneShape] {
        &self.shapes
    }

    /// One term per claim, then [`DEGREE_E`] per ring claim.
    pub(crate) fn n_terms(&self) -> usize {
        self.ranges.len() + DEGREE_E * self.rings.len()
    }

    /// `P(l, .)` of every lane of `stack`, a row of [`Self::n_terms`] each, a range of blocks per task.
    pub(crate) fn project(&self, stack: &[F64]) -> Vec<F192> {
        let n_terms = self.n_terms();
        let (lane_block, low) = (1usize << self.lane_vars, self.low_vars);
        assert!(stack.len().is_multiple_of(lane_block), "the stack is whole lane blocks");
        let n_lanes = stack.len() / lane_block;
        let n_blocks = 1usize << (self.lane_vars - low);
        // Enough tasks to balance the pool, each at least one sweep of blocks where the lane allows.
        let want = (8 * parallel::num_threads()).div_ceil(n_lanes.max(1));
        let per = (n_blocks / want.next_power_of_two()).max(SWEEP.min(n_blocks));
        let n_ranges = n_blocks.div_ceil(per);
        let parts = parallel::map_collect(n_lanes * n_ranges, |t| {
            let (lane, k) = (t / n_ranges, t % n_ranges);
            let blocks = k * per..((k + 1) * per).min(n_blocks);
            let words = &stack[lane * lane_block..][blocks.start << low..blocks.end << low];
            let repeats = self
                .repeats
                .get(lane * n_blocks + blocks.start..lane * n_blocks + blocks.end)
                .unwrap_or(&[]);
            let zero: Vec<bool> = blocks.clone().map(|h| zero_block(&self.shapes, lane, h, low)).collect();
            let mut projection = Projection::new(self, blocks);
            projection.feed(self, words, repeats, &zero);
            let mut row = vec![F192::ZERO; n_terms];
            projection.finish(self, &mut row);
            row
        });
        let mut rows = vec![F192::ZERO; n_lanes * n_terms];
        for (t, part) in parts.iter().enumerate() {
            let row = &mut rows[t / n_ranges * n_terms..][..n_terms];
            row.iter_mut().zip(part).for_each(|(r, &p)| *r += p);
        }
        for (c, known) in &self.known {
            for (row, &value) in rows.chunks_exact_mut(n_terms).zip(known) {
                row[*c] = value;
            }
        }
        rows
    }

    /// Bits of a lane block.
    pub(crate) fn lane_vars(&self) -> usize {
        self.lane_vars
    }

    /// The weight over one lane block after level 0's rounds, rebuilt from the term table's last row `a`.
    ///
    /// `b[h * 2^m + x] = sum_claims A[c] * gamma_c(h) * pi_c(x) + sum_rings Phi'(e(x))`, where
    /// `Phi'` weighs the ring's coordinates by its 192 terms of `a`.
    ///
    /// The setup is each pattern's weight on each block, `sum_c a[c] * gamma_c(h)` over its claims, and the
    /// ring weights. A block is built at a time, and the dense patterns share one reduction per vector.
    pub(crate) fn lift(&self, a: &[F192]) -> Vec<F192> {
        let block = 1usize << self.low_vars;
        assert!(block.is_multiple_of(8), "a block is whole eights");
        let rings: Vec<_> = self
            .rings
            .iter()
            .map(|ring| {
                let vars = ring.point.len().min(self.lane_vars);
                let weights = *a[ring.first..]
                    .first_chunk::<DEGREE_E>()
                    .expect("a ring claim has one term per coordinate");
                let weight = RingWeight::new(weights, ring.point[..vars].to_vec()).fold();
                (weight, ring.x_offset, 1usize << vars)
            })
            .collect();
        let n_patterns = self.patterns.len();
        // SAFETY: the fill writes every element before it reads any.
        let gs = unsafe {
            primitives::filled_vec((1 << (self.lane_vars - self.low_vars)) * n_patterns, |gs| {
                parallel::chunks_mut(gs, n_patterns.max(1), |h, row| {
                    for (g, pattern) in row.iter_mut().zip(&self.patterns) {
                        g.write(pattern.claims.iter().map(|&c| a[c] * self.gamma(c)[h]).sum());
                    }
                });
            })
        };
        // SAFETY: the fill writes every element before it reads any, and `out` once its eights are written.
        unsafe {
            primitives::filled_vec(1 << self.lane_vars, |b| {
                parallel::chunks_mut(b, block, |h, out| {
                    let live = || {
                        self.patterns
                            .iter()
                            .zip(&gs[h * n_patterns..][..n_patterns])
                            .filter(|(_, g)| **g != F192::ZERO)
                    };
                    for (k, o) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                        let products = live().map(|(pattern, &g)| pattern.low.table[k].mul_unreduced(F192x8::splat(g)));
                        *o = products
                            .reduce(|acc, p| acc ^ p)
                            .map_or([F192::ZERO; 8], |acc| acc.reduce_lanes().to_array())
                            .map(MaybeUninit::new);
                    }
                    // SAFETY: `block` is whole eights, asserted above, and the loop wrote every one.
                    let out = out.assume_init_mut();
                    for (weight, offset, len) in &rings {
                        let (lo, hi) = ((h * block).max(*offset), ((h + 1) * block).min(offset + len));
                        if lo < hi {
                            weight.add_chunk(lo - offset, &mut out[lo - h * block..hi - h * block]);
                        }
                    }
                });
            })
        }
    }
}

/// Blocks a projection sweeps at a time, one pass per table, so a pattern's packed weights or a ring's fold matrices
/// stay in L1 across the sweep while its words stay in L2.
const SWEEP: usize = 32;

/// `P(l, .)` of one lane over a range of its blocks.
///
/// A run of equal blocks shares its dots and its folds, a fold weighted by the run's `e_hi` mass, so its words are
/// read once per run.
struct Projection {
    blocks: std::ops::Range<usize>,
    /// Each pattern's dot with every block of the range.
    q: Vec<F192>,
    sigmas: Vec<F192>,
    dots: Vec<Option<F192>>,
    folds: Vec<Option<[F192; ROWS]>>,
    masses: Vec<F192>,
}

impl Projection {
    fn new(terms: &Terms, blocks: std::ops::Range<usize>) -> Self {
        Self {
            q: vec![F192::ZERO; blocks.len() * terms.patterns.len()],
            sigmas: vec![F192::ZERO; ROWS * terms.rings.len()],
            dots: vec![None; terms.patterns.len()],
            folds: vec![None; terms.rings.len()],
            masses: vec![F192::ZERO; terms.rings.len()],
            blocks,
        }
    }

    /// Feeds the range's `words` with their repeat tags: a tag says a block equals the one before it, and means
    /// nothing on the range's first block. A block `zero` tags is zero, and not read.
    fn feed(&mut self, terms: &Terms, words: &[F64], repeats: &[bool], zero: &[bool]) {
        match terms.low_vars {
            6 => self.sweep::<8>(terms, words, repeats, zero),
            7 => self.sweep::<16>(terms, words, repeats, zero),
            8 => self.sweep::<32>(terms, words, repeats, zero),
            9 => self.sweep::<64>(terms, words, repeats, zero),
            _ => self.sweep::<128>(terms, words, repeats, zero),
        }
    }

    fn sweep<const CHUNKS: usize>(&mut self, terms: &Terms, words: &[F64], repeats: &[bool], zero: &[bool]) {
        let (low, start) = (terms.low_vars, self.blocks.start);
        let n_blocks = words.len() >> low;
        debug_assert_eq!(n_blocks, self.blocks.len());
        let block = |h: usize| &words[h << low..][..1 << low];
        let repeat = |h: usize| repeats.get(h) == Some(&true);
        let range = self.blocks.len();
        let mut cols = [[0u8; ROWS]; CHUNKS];
        for first in (0..n_blocks).step_by(SWEEP) {
            let blocks = first..(first + SWEEP).min(n_blocks);
            for (p, (pattern, dot)) in terms.patterns.iter().zip(&mut self.dots).enumerate() {
                for h in blocks.clone() {
                    if !repeat(h) {
                        *dot = None;
                    }
                    if zero[h] {
                        *dot = Some(F192::ZERO);
                    }
                    if pattern.active[start + h] {
                        self.q[p * range + h] = *dot.get_or_insert_with(|| pattern.low.dot(block(h)));
                    }
                }
            }
            for h in blocks {
                if !repeat(h) {
                    flush(&mut self.folds, &mut self.masses, &mut self.sigmas);
                }
                // A zero block folds to zero, and the block after it is not a repeat.
                if zero[h] {
                    continue;
                }
                let mut transposed = false;
                for ((ring, fold), mass) in terms.rings.iter().zip(&mut self.folds).zip(&mut self.masses) {
                    let e_hi = ring.e_hi[start + h];
                    if e_hi == F192::ZERO {
                        continue;
                    }
                    *mass += e_hi;
                    fold.get_or_insert_with(|| {
                        if !transposed {
                            for (col, group) in cols.iter_mut().zip(block(h).as_chunks::<8>().0) {
                                bit_transpose_64bytes(&primitives::cast_slice::<F64, [u8; 64]>(group)[0], col);
                            }
                            transposed = true;
                        }
                        let mut folded = [F192::ZERO; ROWS];
                        ring.fold.fold_columns(&cols, &mut folded);
                        folded
                    });
                }
            }
        }
    }

    /// Adds the projection to `row`.
    fn finish(mut self, terms: &Terms, row: &mut [F192]) {
        flush(&mut self.folds, &mut self.masses, &mut self.sigmas);
        // `P(l, c) = sum_h gamma_c(h) * Q(h)` over the claim's blocks.
        let mine = &self.blocks;
        for (pattern, q) in terms.patterns.iter().zip(self.q.chunks_exact(mine.len())) {
            for &c in &pattern.claims {
                let range = terms.ranges[c].start.max(mine.start)..terms.ranges[c].end.min(mine.end);
                if range.is_empty() {
                    continue;
                }
                let gamma = &terms.gamma(c)[range.clone()];
                let q = &q[range.start - mine.start..range.end - mine.start];
                let ((g8, g_r), (q8, q_r)) = (gamma.as_chunks::<8>(), q.as_chunks::<8>());
                let sum = g8.iter().zip(q8).fold(Acc8::ZERO, |mut acc, (g, q)| {
                    acc ^= msg_lone8_ext(g, q);
                    acc
                });
                row[c] += g_r.iter().zip(q_r).fold(sum.reduce(), |sum, (&g, &q)| sum + g * q);
            }
        }
        for (ring, sigma) in terms.rings.iter().zip(self.sigmas.as_chunks::<ROWS>().0.iter()) {
            for (slot, k) in row[ring.first..].iter_mut().zip(transpose_s_hat(sigma)) {
                *slot += F192::from(k);
            }
        }
    }
}

/// The opening's weight as terms: its table `A`, a row for each of the `2^(log_n - lane_vars)` lanes, and the terms,
/// which project lanes onto them and lift a row of `A`.
///
/// `stack` is the committed lanes, `lane_vars` must be at least 6, and every claim must lie inside `2^log_n` words.
/// `shapes` (one a lane of `stack`, or none) say what is zero, which no sweep reads.
/// `known[c]`, if given, is the projection of claim `c` onto each lane of `stack` ([`Terms::project`] of the claim
/// alone), which the sweep then does not compute.
pub(super) fn initial_basis(
    known: &[Option<&[F192]>],
    stack: &[F64],
    shapes: &[LaneShape],
    log_n: usize,
    lane_vars: usize,
    claims: &[StackClaim],
    lambdas: &[F192],
    ring: &RingSwitchOpen,
    rings: &[RingWeight],
) -> InitialBasis {
    assert_eq!(claims.len(), lambdas.len());
    assert_eq!(rings.len(), ring.claims.len());
    assert!(
        known.is_empty() || known.len() == claims.len(),
        "a projection or none for each claim"
    );
    // A sweep reads the stack unless the projection of each claim is known and there is no ring.
    let is_known = |c: usize| known.get(c).is_some_and(Option::is_some);
    let reads = !rings.is_empty() || !(0..claims.len()).all(is_known);
    assert!(
        lane_vars >= ROWS.ilog2() as usize,
        "a lane block holds at least one row of bits"
    );
    let block = 1usize << lane_vars;
    assert!(stack.len().is_multiple_of(block), "the stack is whole lane blocks");
    let (low_vars, lane_bits, bits) = (lane_vars.min(LOW_VARS), log_n - lane_vars, log_n);
    let n_lanes = 1usize << lane_bits;

    // Claim terms: A(l, c) = lambda_c * L_c(l), and the pattern each claim's low factors fall in.
    let mut terms = Terms {
        lane_vars,
        low_vars,
        gamma: Vec::new(),
        ranges: Vec::new(),
        patterns: Vec::new(),
        rings: Vec::new(),
        // Padding repeats blocks, which the stack's projection skips.
        repeats: if low_vars == LOW_VARS && reads {
            tracing::info_span!("Repeats").in_scope(|| equal_blocks(stack, block, shapes))
        } else {
            Vec::new()
        },
        known: known
            .iter()
            .enumerate()
            .filter_map(|(c, k)| k.map(|k| (c, k.to_vec())))
            .collect(),
        shapes: shapes.to_vec(),
    };
    // The claims' lane weights, then the rings', each `1 << lane_bits` long.
    let mut lanes: Vec<F192> = Vec::new();
    for (c, claim) in claims.iter().enumerate() {
        let StackClaim::Point { offset, low_point, .. } = claim;
        let factors = point_factors(low_point, *offset, bits);
        let (low, rest) = factors.split_at(low_vars);
        let (mid, lane) = rest.split_at(lane_vars - low_vars);
        extend_table(&mut terms.gamma, mid);
        let at = lanes.len();
        extend_table(&mut lanes, lane);
        lanes[at..].iter_mut().for_each(|l| *l *= lambdas[c]);
        match terms.patterns.iter_mut().find(|p| p.factors == low) {
            Some(pattern) => pattern.claims.push(c),
            None => terms.patterns.push(Pattern {
                low: Low::new(low),
                factors: low.to_vec(),
                claims: vec![c],
                active: Vec::new(),
            }),
        }
    }
    let n_blocks = 1usize << (lane_vars - low_vars);
    for gamma in terms.gamma.chunks_exact(n_blocks) {
        let nonzero = |h: &usize| gamma[*h] != F192::ZERO;
        let first = (0..n_blocks).find(nonzero).unwrap_or(0);
        let end = (0..n_blocks).rfind(nonzero).map_or(0, |h| h + 1);
        terms.ranges.push(first / 8 * 8..end.next_multiple_of(8).min(n_blocks));
    }
    let gamma = |c: usize| &terms.gamma[c * n_blocks..][..n_blocks];
    for pattern in &mut terms.patterns {
        pattern.active = (0..n_blocks)
            .map(|h| pattern.claims.iter().any(|&c| gamma(c)[h] != F192::ZERO))
            .collect();
    }
    for pattern in &mut terms.patterns {
        if pattern.claims.iter().all(|&c| is_known(c)) {
            pattern.active.fill(false);
        }
    }
    for (i, weight) in rings.iter().enumerate() {
        let factors = point_factors(weight.point(), ring.offset, bits);
        let (low, rest) = factors.split_at(low_vars);
        let (mid, lane) = rest.split_at(lane_vars - low_vars);
        terms.rings.push(Ring {
            fold: BitFold::new(&table(low)),
            e_hi: table(mid),
            point: weight.point().to_vec(),
            x_offset: ring.offset & (block - 1),
            first: claims.len() + DEGREE_E * i,
        });
        extend_table(&mut lanes, lane);
    }

    let n_terms = terms.n_terms();
    let mut a = vec![F192::ZERO; n_lanes * n_terms];
    for (l, row) in a.chunks_exact_mut(n_terms).enumerate() {
        let weight_of = |t: usize| lanes[(t << lane_bits) + l];
        for (c, slot) in row[..claims.len()].iter_mut().enumerate() {
            *slot = weight_of(c);
        }
        for (i, (weight, ring)) in rings.iter().zip(&terms.rings).enumerate() {
            let s = weight_of(claims.len() + i);
            if s != F192::ZERO {
                for (w, slot) in row[ring.first..ring.first + DEGREE_E].iter_mut().enumerate() {
                    *slot = weight.apply(coordinate_basis(w) * s);
                }
            }
        }
    }
    InitialBasis { a, terms }
}
