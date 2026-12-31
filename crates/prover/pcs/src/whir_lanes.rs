//! Level 0's fold rounds, on the weight's terms and the lanes' projections onto them.
//!
//! The weight is never written out over the stack: it stays `b(l, x) = sum_t A(l, t) K_t(x)`, and a round's message
//! is the rows of `A` against the projections `P(l, t) = sum_x lane(l, x) K_t(x)` of the stack's lanes (see the
//! `basis` module of `stack_open`). A round folds lanes `2m` and `2m + 1` multilinearly, so it folds the rows of `A`
//! and of `P` the same way. After the last round the one folded lane `sum_l eq(rs, l) lane_l` is written out, and the
//! weight is lifted from the last row of `A`.
//!
//! Every lane projects every term: a round pairs a lane's projection with the other lanes' rows of `A`. The stack's
//! absent lanes are zero, so they take no projection, but `A` keeps a row for every lane: a claim's weight may reach
//! past the committed lanes.

use primitives::field::{Acc8, F64, F192, Prod8, msg_lone8_ext, mul_base_splat8};
use primitives::multilinear::{eq_table, interp};
use std::borrow::Cow;
use std::mem::MaybeUninit;

use crate::ntt::LaneShape;
use crate::stack_open::Terms;
use crate::whir::{InitialBasis, SumcheckMessage};

/// Output vectors of eight a task of the folded lane accumulates while it sweeps the lanes.
const CHUNK: usize = 64;

/// `sum_t a[t] * p[t]`, unreduced.
fn dot(a: &[F192], p: &[F192]) -> Acc8 {
    let ((a8, a_r), (p8, p_r)) = (a.as_chunks::<8>(), p.as_chunks::<8>());
    let mut acc = a8.iter().zip(p8).fold(Acc8::ZERO, |mut acc, (a, p)| {
        acc ^= msg_lone8_ext(a, p);
        acc
    });
    for (&a, &p) in a_r.iter().zip(p_r) {
        acc ^= Acc8::from(a.mul_unreduced(p));
    }
    acc
}

/// Rows of `width` folded pairwise at `r`, a row without a partner against zero.
fn fold_rows(rows: &[F192], width: usize, r: F192) -> Vec<F192> {
    let mut out = Vec::with_capacity(rows.len().div_ceil(2 * width) * width);
    for pair in rows.chunks(2 * width) {
        let (lo, hi) = pair.split_at(width);
        out.extend((0..width).map(|t| interp(lo[t], hi.get(t).copied().unwrap_or(F192::ZERO), r)));
    }
    out
}

/// `sum_l weights[l] * lane_l` over the stack's lanes, `lane_block` words each. It does not read the rows that
/// `shapes` (one a lane, or none) say are zero.
fn fold_lanes(stack: &[F64], lane_block: usize, weights: &[F192], shapes: &[LaneShape]) -> Vec<F192> {
    assert!(lane_block.is_multiple_of(8), "a lane block is whole eights");
    let lanes: Vec<(F192, &[[F64; 8]])> = stack
        .chunks_exact(lane_block)
        .zip(weights)
        .map(|(lane, &w)| (w, lane.as_chunks::<8>().0))
        .collect();
    // SAFETY: the fill writes every element before it reads any: each task writes its whole eights.
    unsafe {
        primitives::filled_vec(lane_block, |out| {
            parallel::chunks_mut(out, 8 * CHUNK, |c, out| {
                let mut acc = [Prod8::ZERO; CHUNK];
                let rows = 8 * CHUNK * c..8 * CHUNK * c + out.len();
                for (l, &(w, lane)) in lanes.iter().enumerate() {
                    if shapes.get(l).is_some_and(|shape| !shape.allows_range(rows.clone())) {
                        continue;
                    }
                    for (a, words) in acc.iter_mut().zip(&lane[CHUNK * c..]) {
                        *a ^= mul_base_splat8(w, words);
                    }
                }
                for (o, a) in out.as_chunks_mut::<8>().0.iter_mut().zip(&acc) {
                    *o = a.reduce_lanes().to_array().map(MaybeUninit::new);
                }
            })
        })
    }
}

pub(crate) struct LaneRounds<'a> {
    /// The committed lanes, read by the projection and the last fold.
    stack: Cow<'a, [F64]>,
    /// The zero lanes before the stack's first: [`Self::with_first_lane`].
    first: usize,
    lane_block: usize,
    terms: Terms,
    n_terms: usize,
    /// The rows of `A`, one per lane, and of `P`, one per lane that carries data, both folded by the rounds so far.
    a: Vec<F192>,
    p: Vec<F192>,
    /// The rounds' challenges.
    rs: Vec<F192>,
}

impl<'a> LaneRounds<'a> {
    pub(crate) fn new(stack: Cow<'a, [F64]>, basis: InitialBasis, lane_block: usize) -> Self {
        let InitialBasis { a, terms } = basis;
        let n_terms = terms.n_terms();
        assert!(lane_block > 0 && stack.len().is_multiple_of(lane_block));
        assert_eq!(lane_block, 1 << terms.lane_vars());
        let n_lanes = stack.len() / lane_block;
        assert!(a.len().is_multiple_of(n_terms) && a.len() >= n_lanes * n_terms);
        let p = tracing::info_span!("Project").in_scope(|| terms.project(&stack));
        Self {
            stack,
            first: 0,
            lane_block,
            terms,
            n_terms,
            a,
            p,
            rs: Vec::new(),
        }
    }

    /// The rounds of a stack whose first lane is lane `first`, the lanes before it zero.
    pub(crate) fn with_first_lane(mut self, first: usize) -> Self {
        let n_lanes = self.stack.len() / self.lane_block;
        assert!(
            self.a.len() >= (first + n_lanes) * self.n_terms,
            "a row of `A` for every lane"
        );
        self.p
            .splice(..0, std::iter::repeat_n(F192::ZERO, first * self.n_terms));
        Self { first, ..self }
    }

    /// The round's message: `u_0 = sum_m <P_2m, A_2m>` and `u_2 = sum_m <P_2m + P_2m+1, A_2m + A_2m+1>`.
    pub(crate) fn message(&self) -> SumcheckMessage {
        let n = self.n_terms;
        let (mut u_0, mut u_2) = (Acc8::ZERO, Acc8::ZERO);
        for (a, p) in self.a.chunks_exact(2 * n).zip(self.p.chunks(2 * n)) {
            let ((a0, a1), (p0, p1)) = (a.split_at(n), p.split_at(n));
            let a01: Vec<F192> = a0.iter().zip(a1).map(|(&x, &y)| x + y).collect();
            let p01: Vec<F192> = (0..n)
                .map(|t| p0[t] + p1.get(t).copied().unwrap_or(F192::ZERO))
                .collect();
            u_0 ^= dot(p0, a0);
            u_2 ^= dot(&p01, &a01);
        }
        SumcheckMessage {
            u_0: u_0.reduce(),
            u_2: u_2.reduce(),
        }
    }

    /// Fold lanes `2m` and `2m + 1` at `r`.
    pub(crate) fn fold(&mut self, r: F192) {
        self.a = fold_rows(&self.a, self.n_terms, r);
        self.p = fold_rows(&self.p, self.n_terms, r);
        self.rs.push(r);
    }

    /// The folded lane and its weight once the rounds are done, and the stack if `keep_stack`.
    pub(crate) fn finish(self, keep_stack: bool) -> (Vec<F192>, Vec<F192>, Cow<'a, [F64]>) {
        assert_eq!(self.a.len(), self.n_terms, "the rounds fold every lane");
        let w = tracing::info_span!("Lift").in_scope(|| self.terms.lift(&self.a));
        let (weights, shapes) = (eq_table(&self.rs), self.terms.shapes());
        let fold = || fold_lanes(&self.stack, self.lane_block, &weights[self.first..], shapes);
        let f = tracing::info_span!("Fold lanes").in_scope(fold);
        (f, w, if keep_stack { self.stack } else { Cow::default() })
    }
}
