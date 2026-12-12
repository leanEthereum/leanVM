//! Level 0's fold rounds, on the weight's terms ([`crate::stack_open::Terms`]) and the lanes' projections onto them.
//!
//! The weight stays `W(l, x) = sum_t A(l, t) K_t(x)`, so a round's inner products are rows of `A` against rows of
//! projections `P(lane)(t) = sum_x lane(x) K_t(x)`: over the pairs of lanes `2m` and `2m + 1`, the round polynomial's
//! value at zero and its coefficient of `X^2` are
//!
//! ```text
//!     h(0) = sum_m <A(2m), P(2m)>,   c_2 = sum_m <A(2m) + A(2m+1), P(2m) + P(2m+1)>.
//! ```
//!
//! The first round projects the stack's lanes. A fold takes `A`'s rows and the projections' at `alpha`, since a
//! projection is linear in its lane. After the last fold, the folded lane is the lanes weighed by `eq(alphas, l)`, and
//! the weight is lifted over it.
//!
//! The stack's absent lanes are zero, so they take no projection, but `A` keeps a row for every lane: a claim's
//! weight may reach past the committed lanes. A lane without a partner folds against zero.

use primitives::field::{Acc8, F64, F64x8, F192, F192x8, dot};
use primitives::multilinear::{eq_table, fold};

use crate::stack_open::{LOW_VARS, Terms};
use crate::whir::FoldRounds;

const BLOCK: usize = 1 << LOW_VARS;

/// Row `l` of a table of rows of `n` values, empty past the table: a lane without data.
fn row<T>(v: &[T], n: usize, l: usize) -> &[T] {
    v.get(l * n..(l + 1) * n).unwrap_or_default()
}

pub(crate) struct LaneRounds {
    terms: Terms,
    /// `A`: a row of `n_terms` for every lane of the round, absent ones included.
    a: Vec<F192>,
    /// The committed stack, lanes of `2^terms.lane_vars` words end to end.
    stack: Vec<F64>,
    /// The projections of the lanes that carry data, a row per lane, folded at the rounds so far.
    p: Vec<F192>,
    /// The rounds' challenges.
    alphas: Vec<F192>,
}

impl LaneRounds {
    /// The rounds on `stack`, its lanes of `2^terms.lane_vars` words end to end, against the weight with terms
    /// `terms` and table `a`.
    pub(crate) fn new(stack: Vec<F64>, terms: Terms, a: Vec<F192>) -> Self {
        let len = 1 << terms.lane_vars;
        assert!(stack.len().is_multiple_of(len));
        let lanes = stack.len() / len;
        assert!(a.len() >= lanes * terms.n_terms(), "a row of A per lane");
        let p = tracing::info_span!("Project", lanes).in_scope(|| {
            terms.project(lanes, |l, h, [out]| {
                out.copy_from_slice(&stack[l * len + h * BLOCK..][..BLOCK]);
            })
        });
        Self {
            terms,
            a,
            stack,
            p,
            alphas: Vec::new(),
        }
    }

    /// The one lane left, `sum_l eq(alphas, l) lane_l`, and the weight lifted over it.
    pub(crate) fn finish(self) -> (Vec<F192>, Vec<F192>) {
        assert_eq!(self.a.len(), self.terms.n_terms(), "every lane variable is folded");
        let len = 1 << self.terms.lane_vars;
        let weights: Vec<F192x8> = eq_table(&self.alphas).into_iter().map(F192x8::splat).collect();
        let stack = &self.stack;
        let lane = tracing::info_span!("Lane").in_scope(|| {
            crate::collect_chunks(len, |k| {
                let lanes = stack.chunks_exact(len).zip(&weights);
                let acc = lanes.fold(Acc8::ZERO, |acc, (lane, weight)| {
                    acc + weight.mul_base_unreduced(F64x8::load(&lane[8 * k..][..8]))
                });
                acc.reduce().to_array()
            })
        });
        let w = tracing::info_span!("Lift").in_scope(|| self.terms.lift(&self.a));
        (lane, w)
    }
}

impl FoldRounds for LaneRounds {
    fn message(&mut self) -> [F192; 2] {
        let nt = self.terms.n_terms();
        let (mut zero, mut infinity) = (F192::ZERO, F192::ZERO);
        for m in 0..self.a.len() / (2 * nt) {
            let (p0, p1) = (row(&self.p, nt, 2 * m), row(&self.p, nt, 2 * m + 1));
            let (a0, a1) = (row(&self.a, nt, 2 * m), row(&self.a, nt, 2 * m + 1));
            zero += dot(a0, p0);
            infinity += dot(a0, p0) + dot(a0, p1) + dot(a1, p0) + dot(a1, p1);
        }
        [zero, infinity]
    }

    fn fold(&mut self, alpha: F192) {
        let nt = self.terms.n_terms();
        let p = &self.p;
        let n_pairs = (p.len() / nt).div_ceil(2);
        self.p = (0..n_pairs * nt)
            .map(|i| {
                let (m, t) = (i / nt, i % nt);
                let at = |l: usize| p.get(l * nt + t).copied().unwrap_or(F192::ZERO);
                at(2 * m) + alpha * (at(2 * m) + at(2 * m + 1))
            })
            .collect();
        self.a = fold(&self.a, nt, alpha);
        self.alphas.push(alpha);
    }
}
