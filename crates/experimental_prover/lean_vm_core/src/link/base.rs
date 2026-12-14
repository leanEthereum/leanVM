//! The row side's base terms: what a table's rows add at the pointer-column index `q = 0`, as forms of degree at most
//! two in the table's columns.
//!
//! A table carries one block per weight and gate: `ω_F(u)·form(u)` for the ungated part of its links, then
//! `ω_F(u)·gate(u)·form(u)` for each gate, and for `JUMP` `eq(τ_F, u)·form(u)` with its four identities. A block
//! is degree 4 in a row variable at most: its weight, its gate and the form's products.
//!
//! A form's products mostly share a column (`fp` times an operand, a layout flag times a lane), so each form is kept
//! as `L(u) + Σ_a col_a(u)·L_a(u)` for linear forms `L`, `L_a`. The prover tabulates every `L` once on the explicit
//! rows from the committed `K` columns, then folds those and the factor columns instead of every column a form reads.

use super::{at, fold};
use crate::form::Form;
use primitives::field::{F64, F64x8, F192, F192Unreduced, F192x8, Prod8, fold_adjacent, fold_slices, mul_base_splat8};
use std::mem::MaybeUninit;

/// What a block's form is multiplied by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Weight {
    /// The table's `ω_F`, which vanishes on its padding rows.
    Omega,
    /// `eq(τ_F, u)` on every row, padding rows included.
    Eq,
}

/// One block: `weight(u)·gate(u)·form(u)`.
#[derive(Clone, Debug)]
pub struct Block {
    pub weight: Weight,
    pub gate: Option<usize>,
    pub form: Form,
}

/// A linear form over a table's columns, by local index.
#[derive(Clone, Debug)]
struct Linear {
    constant: F192,
    terms: Vec<(usize, F192)>,
}

impl Linear {
    #[inline(always)]
    fn at(&self, column: impl Fn(usize) -> F64) -> F192 {
        let sum = self.terms.iter().fold(F192Unreduced::ZERO, |acc, &(c, w)| {
            acc ^ w.mul_base_unreduced(column(c))
        });
        self.constant + sum.reduce()
    }

    /// The form at two rows, `column(c)` giving column `c` at both, in one pass over the terms.
    #[inline(always)]
    fn at_pair(&self, column: impl Fn(usize) -> (F64, F64)) -> (F192, F192) {
        let (lo, hi) = self
            .terms
            .iter()
            .fold((F192Unreduced::ZERO, F192Unreduced::ZERO), |(lo, hi), &(c, w)| {
                let (a, b) = column(c);
                (lo ^ w.mul_base_unreduced(a), hi ^ w.mul_base_unreduced(b))
            });
        (self.constant + lo.reduce(), self.constant + hi.reduce())
    }
}

/// A linear form's constant and each term's column with its coefficient times `1 + x` and times `x`: the form at a
/// row folded at `x` from the two rows' columns.
type SplitLinear = (F192, Vec<(usize, F192, F192)>);

/// A block over the tabulated values: its weight, its gate's slot, the slot of its linear part and a
/// `(factor, linear form)` pair of slots per product.
#[derive(Clone, Debug)]
struct Factored {
    weight: Weight,
    gate: Option<usize>,
    linear: usize,
    products: Vec<(usize, usize)>,
}

/// The products of a form, grouped by a shared column: `(column, Σ w·other)` per group, greedily by the column the
/// most remaining products read.
fn factor(prods: &[(usize, usize, F192)]) -> Vec<(usize, Linear)> {
    let mut left: Vec<(usize, usize, F192)> = prods.iter().copied().filter(|p| !p.2.is_zero()).collect();
    let mut out = Vec::new();
    while !left.is_empty() {
        let mut counts = std::collections::BTreeMap::<usize, usize>::new();
        for &(a, b, _) in &left {
            *counts.entry(a).or_default() += 1;
            if b != a {
                *counts.entry(b).or_default() += 1;
            }
        }
        let column = counts
            .iter()
            .max_by_key(|&(c, n)| (*n, std::cmp::Reverse(*c)))
            .map(|(&c, _)| c)
            .unwrap();
        let mut terms: Vec<(usize, F192)> = Vec::new();
        left.retain(|&(a, b, w)| {
            if a != column && b != column {
                return true;
            }
            let other = if a == column { b } else { a };
            match terms.iter_mut().find(|(c, _)| *c == other) {
                Some((_, v)) => *v += w,
                None => terms.push((other, w)),
            }
            false
        });
        out.push((
            column,
            Linear {
                constant: F192::ZERO,
                terms,
            },
        ));
    }
    out
}

/// The base terms of one table.
pub struct Base<'a> {
    blocks: Vec<Factored>,
    /// The factor and gate columns, by local index, in slot order.
    factors: Vec<usize>,
    linears: Vec<Linear>,
    /// Round 1's columns, every row of each, by local index.
    columns: Vec<&'a [F64]>,
    /// After round 1: the slots' values on the explicit rows, `stride` a row.
    folded: Option<Vec<F192>>,
    /// The slots' values on the padrow.
    tail: Vec<F192>,
    stride: usize,
    /// The slot of the linear form, when the terms are one `ω` block that is a linear form.
    plain: Option<usize>,
    /// `eq(τ_F, u)` on every row, when a block is weighted by it.
    eq: Option<Vec<F192>>,
}

/// Round 1's columns on one task's rows ([`Base::window`]), one run of words each: column `c` at row `u` is
/// `cols[c][u - start]`.
pub struct Window<'a> {
    start: usize,
    cols: Vec<&'a [F64]>,
}

/// Rows per task of a fold.
const FOLD_ROWS: usize = 512;

/// Whether eight products at a time are cheaper than one.
const VECTOR: bool = cfg!(all(
    target_arch = "x86_64",
    target_feature = "vpclmulqdq",
    target_feature = "avx2"
));

/// The most slots a table's base terms use.
const MAX_SLOTS: usize = 128;

/// Pairs [`fold_rows`] folds at a time.
const FOLD_BATCH: usize = 64;

/// `out`'s row `k` of `s` values: rows `2k` and `2k + 1` of `x` folded at `r`.
fn fold_rows(out: &mut [MaybeUninit<F192>], x: &[F192], s: usize, r: F192) {
    if s == 1 {
        fold_adjacent(out, x, r);
        return;
    }
    if s >= 8 {
        for (o, p) in out.chunks_mut(s).zip(x.chunks_exact(2 * s)) {
            fold_slices(o, &p[..s], &p[s..], r);
        }
        return;
    }
    // Short rows: a batch of rows' pairs at a time, so the products go eight to a vector.
    let (mut lo, mut hi) = ([F192::ZERO; FOLD_BATCH], [F192::ZERO; FOLD_BATCH]);
    let per = FOLD_BATCH / s * s;
    for (o, p) in out.chunks_mut(per).zip(x.chunks(2 * per)) {
        for (j, rows) in p.chunks_exact(2 * s).enumerate() {
            lo[j * s..(j + 1) * s].copy_from_slice(&rows[..s]);
            hi[j * s..(j + 1) * s].copy_from_slice(&rows[s..]);
        }
        let n = o.len();
        fold_slices(o, &lo[..n], &hi[..n], r);
    }
}

/// `p ← p·a(X)` for `p` of `len` coefficients and the linear `a` given at 0 and 1; the new length.
#[inline(always)]
fn times_linear(p: &mut [F192; 5], len: usize, (a0, a1): (F192, F192)) -> usize {
    let b = a0 + a1;
    p[len] = p[len - 1] * b;
    for j in (1..len).rev() {
        p[j] = (p[j].mul_unreduced(a0) ^ p[j - 1].mul_unreduced(b)).reduce();
    }
    p[0] *= a0;
    len + 1
}

/// `p ← p + w(X)·g(X)·f(X)` for linear `w`, `g` given at 0 and 1, `w` one when absent, and the quadratic `f` in
/// coefficients.
#[inline(always)]
fn add_block(acc: &mut [F192], w: Option<(F192, F192)>, gate: Option<(F192, F192)>, f: [F192; 3]) {
    let mut p = [f[0], f[1], f[2], F192::ZERO, F192::ZERO];
    let mut len = 3;
    for a in gate.into_iter().chain(w) {
        len = times_linear(&mut p, len, a);
    }
    for (o, v) in acc.iter_mut().zip(&p[..len]) {
        *o += *v;
    }
}

/// [`add_block`] for a gate that is still a `K` column, by mixed products.
#[inline(always)]
fn add_block_base(acc: &mut [F192], w: Option<(F192, F192)>, gate: Option<(F64, F64)>, f: [F192; 3]) {
    let mut p = [f[0], f[1], f[2], F192::ZERO, F192::ZERO];
    let mut len = 3;
    if let Some((a0, a1)) = gate {
        let b = a0 + a1;
        p[3] = p[2].mul_base(b);
        for j in (1..3).rev() {
            p[j] = (p[j].mul_base_unreduced(a0) ^ p[j - 1].mul_base_unreduced(b)).reduce();
        }
        p[0] = p[0].mul_base(a0);
        len = 4;
    }
    if let Some(w) = w {
        len = times_linear(&mut p, len, w);
    }
    for (o, v) in acc.iter_mut().zip(&p[..len]) {
        *o += *v;
    }
}

/// A block's gate times its form at a row of slot values, unweighted.
#[inline(always)]
fn form_at(b: &Factored, row: &[F192]) -> F192 {
    let products = b
        .products
        .iter()
        .fold(F192Unreduced::ZERO, |acc, &(f, l)| acc ^ row[f].mul_unreduced(row[l]));
    let form = row[b.linear] + products.reduce();
    b.gate.map_or(form, |g| row[g] * form)
}

impl<'a> Base<'a> {
    /// `columns` holds every local column of the table, every row; `padrow` the table's padding row; `eq` the table
    /// of `eq(τ_F, ·)` when a block is weighted by it.
    pub fn new(blocks: Vec<Block>, columns: Vec<&'a [F64]>, padrow: &[F64], eq: Option<Vec<F192>>) -> Self {
        let mut factors: Vec<usize> = Vec::new();
        let mut linears: Vec<Linear> = Vec::new();
        let slot = |c: usize, factors: &mut Vec<usize>| {
            factors.iter().position(|&f| f == c).unwrap_or_else(|| {
                factors.push(c);
                factors.len() - 1
            })
        };
        let mut shaped = Vec::with_capacity(blocks.len());
        for b in &blocks {
            let gate = b.gate.map(|g| slot(g, &mut factors));
            linears.push(Linear {
                constant: b.form.constant,
                terms: b
                    .form
                    .coeffs
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| !c.is_zero())
                    .map(|(i, &c)| (i, c))
                    .collect(),
            });
            let linear = linears.len() - 1;
            let products: Vec<(usize, usize)> = factor(&b.form.prods)
                .into_iter()
                .map(|(column, form)| {
                    linears.push(form);
                    (slot(column, &mut factors), linears.len() - 1)
                })
                .collect();
            shaped.push((b.weight, gate, linear, products));
        }
        let n = factors.len();
        let blocks: Vec<Factored> = shaped
            .into_iter()
            .map(|(weight, gate, linear, products)| Factored {
                weight,
                gate,
                linear: n + linear,
                products: products.into_iter().map(|(f, l)| (f, n + l)).collect(),
            })
            .collect();
        let stride = n + linears.len();
        assert!(
            stride <= MAX_SLOTS,
            "a table's base terms use at most {MAX_SLOTS} slots"
        );
        let plain = match &blocks[..] {
            [b] if b.weight == Weight::Omega && b.gate.is_none() && b.products.is_empty() => Some(b.linear),
            _ => None,
        };
        let mut base = Self {
            blocks,
            factors,
            linears,
            columns,
            folded: None,
            tail: Vec::new(),
            stride,
            plain,
            eq,
        };
        // SAFETY: `slots` writes each of the `stride` values.
        base.tail = unsafe { primitives::filled_vec(stride, |tail| base.slots(|c| padrow[c], tail)) };
        assert!(
            base.blocks
                .iter()
                .filter(|b| b.weight == Weight::Eq)
                .all(|b| form_at(b, &base.tail).is_zero()),
            "a block weighted on every row vanishes on the padrow"
        );
        assert_eq!(base.eq.is_some(), base.blocks.iter().any(|b| b.weight == Weight::Eq));
        base
    }

    /// The slots' values at a row of `K` values, `column` reading a local column there: the first `stride` of `out`.
    #[inline(always)]
    fn slots(&self, column: impl Fn(usize) -> F64 + Copy, out: &mut [MaybeUninit<F192>]) {
        let n = self.factors.len();
        for (o, &c) in out.iter_mut().zip(&self.factors) {
            o.write(F192::from(column(c)));
        }
        for (o, l) in out[n..].iter_mut().zip(&self.linears) {
            o.write(l.at(column));
        }
    }

    /// Round 1's columns on rows `start..end`, or nothing once they are folded.
    pub fn window(&self, start: usize, end: usize) -> Window<'a> {
        let cols = match self.folded {
            Some(_) => Vec::new(),
            None => (self.columns.iter())
                .map(|c| &c[start.min(c.len())..end.min(c.len())])
                .collect(),
        };
        Window { start, cols }
    }

    /// Call `f` on the slots' values at row `u`, which `rows` covers before the first fold.
    #[inline(always)]
    fn with_row<R>(&self, rows: &Window, u: usize, f: impl FnOnce(&[F192]) -> R) -> R {
        let s = self.stride;
        match &self.folded {
            Some(folded) => f(folded.get(u * s..(u + 1) * s).unwrap_or(&self.tail)),
            None if rows.cols.first().is_some_and(|c| u - rows.start < c.len()) => {
                let mut row = [MaybeUninit::<F192>::uninit(); MAX_SLOTS];
                let u = u - rows.start;
                self.slots(|c| rows.cols[c][u], &mut row[..s]);
                // SAFETY: `slots` wrote each of the first `s` values.
                f(unsafe { row[..s].assume_init_ref() })
            }
            None => f(&self.tail),
        }
    }

    /// The first round's polynomial of the `ω` blocks, `Σ_k ω(X)·gate(X)·form(X)` over the pairs `(2k, 2k + 1)`,
    /// with `omega` on the executed rows. Its values at 0 and 1 sum to what the blocks sum to before any row is
    /// bound. With `tau0`, `ω` is `θ·eq(τ, ·)` there and `tau0` is `τ`'s first coordinate, so a pair of executed
    /// rows has `ω(X) = (ω_0 + ω_1)·eq(τ_0, X)` and the product with `eq(τ_0, X)` is taken once.
    pub fn omega_round(&self, omega: &[F192], tau0: Option<F192>) -> [F192; 5] {
        let pairs = omega.len().div_ceil(2);
        let whole = if tau0.is_some() { omega.len() / 2 } else { 0 };
        let (factored, direct) = parallel::fold_reduce(
            pairs.div_ceil(FOLD_ROWS),
            || ([F192::ZERO; 4], [F192::ZERO; 5]),
            |(factored, direct), task| {
                let range = task * FOLD_ROWS..pairs.min((task + 1) * FOLD_ROWS);
                let rows = self.window(2 * range.start, 2 * range.end);
                let (mut f_scalar, mut d_scalar) = ([F192Unreduced::ZERO; 4], [F192::ZERO; 5]);
                let (mut f_wide, mut d_wide) = ([Prod8::ZERO; 4], [Prod8::ZERO; 5]);
                let mut k = range.start;
                while k < range.end {
                    // Eight pairs at a time where their rows lie in the window and on one side of `whole`.
                    let u = 2 * (k - range.start);
                    let group = VECTOR
                        && self.folded.is_none()
                        && k + 8 <= range.end
                        && 2 * (k + 8) <= omega.len()
                        && (k + 8 <= whole || k >= whole)
                        && rows.cols.first().is_some_and(|c| u + 16 <= c.len());
                    if group {
                        let under = self.omega_group(&rows, u);
                        let at = 2 * k;
                        let (first, second) = F192x8::even_odd(
                            F192x8::from_array(omega[at..at + 8].try_into().unwrap()),
                            F192x8::from_array(omega[at + 8..at + 16].try_into().unwrap()),
                        );
                        let wb = first + second;
                        if k < whole {
                            for (f, v) in f_wide.iter_mut().zip(under) {
                                *f ^= v.mul_unreduced(wb);
                            }
                        } else {
                            for j in 0..5 {
                                if j < 4 {
                                    d_wide[j] ^= under[j].mul_unreduced(first);
                                }
                                if j > 0 {
                                    d_wide[j] ^= under[j - 1].mul_unreduced(wb);
                                }
                            }
                        }
                        k += 8;
                        continue;
                    }
                    let (w0, w1) = (omega[2 * k], at(omega, 2 * k + 1));
                    if !(w0.is_zero() && w1.is_zero()) {
                        let (mut under, mut eq_blocks) = ([F192::ZERO; 4], [F192::ZERO; 5]);
                        self.pair(&rows, k, true, true, &mut under, &mut eq_blocks);
                        if k < whole {
                            let s = w0 + w1;
                            for (f, &v) in f_scalar.iter_mut().zip(&under) {
                                *f ^= v.mul_unreduced(s);
                            }
                        } else {
                            let wb = w0 + w1;
                            d_scalar[0] += under[0] * w0;
                            for j in 1..4 {
                                d_scalar[j] += (under[j].mul_unreduced(w0) ^ under[j - 1].mul_unreduced(wb)).reduce();
                            }
                            d_scalar[4] += under[3] * wb;
                        }
                    }
                    k += 1;
                }
                for j in 0..5 {
                    direct[j] += d_scalar[j] + d_wide[j].reduce();
                }
                for j in 0..4 {
                    factored[j] += f_scalar[j].reduce() + f_wide[j].reduce();
                }
            },
            |(mut fa, mut da), (fb, db)| {
                for (x, y) in fa.iter_mut().zip(fb) {
                    *x += y;
                }
                for (x, y) in da.iter_mut().zip(db) {
                    *x += y;
                }
                (fa, da)
            },
        );
        // `eq(τ_0, X) = 1 + τ_0 + X`.
        let mut out = direct;
        if let Some(t) = tau0 {
            let f = factored;
            for j in 0..4 {
                out[j] += f[j] * (F192::ONE + t);
                out[j + 1] += f[j];
            }
        }
        out
    }

    /// The `ω` blocks without their weight, `Σ gate(X)·form(X)`, at the eight pairs from row `u` of a window, as
    /// the four coefficients of each pair. Before the first fold only.
    fn omega_group(&self, rows: &Window, u: usize) -> [F192x8; 4] {
        let n = self.factors.len();
        // A linear form at the even and the odd rows of the sixteen from `u`.
        let linear = |l: usize| {
            let linear = &self.linears[l - n];
            let (mut lo, mut hi) = (Prod8::ZERO, Prod8::ZERO);
            for &(c, w) in &linear.terms {
                let column = rows.cols[c];
                lo ^= mul_base_splat8(w, column[u..u + 8].try_into().unwrap());
                hi ^= mul_base_splat8(w, column[u + 8..u + 16].try_into().unwrap());
            }
            let constant = F192x8::splat(linear.constant);
            F192x8::even_odd(lo.reduce_lanes() + constant, hi.reduce_lanes() + constant)
        };
        // The factor columns at the even and the odd rows, and which are zero on all sixteen: a product or a gated
        // block with one adds nothing.
        let mut cache = [MaybeUninit::<(F64x8, F64x8)>::uninit(); MAX_SLOTS];
        let mut vanishes = [false; MAX_SLOTS];
        for ((slot, vanishes), &c) in cache.iter_mut().zip(&mut vanishes).zip(&self.factors) {
            let column = rows.cols[c];
            let at = |parity: usize| F64x8::from_array(&std::array::from_fn(|i| column[u + 2 * i + parity]));
            slot.write((at(0), at(1)));
            *vanishes = column[u..u + 16].iter().fold(0, |any, k| any | k.0) == 0;
        }
        // SAFETY: the loop wrote the first `n` slots.
        let cache = unsafe { cache[..n].assume_init_ref() };
        let factor = |f: usize| cache[f];
        let zero = F192x8::splat(F192::ZERO);
        let (mut gated, mut plain) = ([Prod8::ZERO; 4], [zero; 4]);
        for block in &self.blocks {
            if block.weight != Weight::Omega || block.gate.is_some_and(|g| vanishes[g]) {
                continue;
            }
            let (mut c0, mut c1, mut c2) = (Prod8::ZERO, Prod8::ZERO, Prod8::ZERO);
            for &(f, l) in block.products.iter().filter(|&&(f, _)| !vanishes[f]) {
                let ((a0, a1), (b0, b1)) = (factor(f), linear(l));
                c0 ^= b0.mul_base_unreduced(a0);
                c1 ^= b1.mul_base_unreduced(a1);
                c2 ^= (b0 + b1).mul_base_unreduced(a0 + a1);
            }
            let (l0, l1) = linear(block.linear);
            let f0 = l0 + c0.reduce_lanes();
            let f2 = c2.reduce_lanes();
            let mid = f0 + l1 + c1.reduce_lanes() + f2;
            match block.gate {
                Some(g) => {
                    let (a0, a1) = factor(g);
                    let b = a0 + a1;
                    gated[3] ^= f2.mul_base_unreduced(b);
                    gated[2] ^= f2.mul_base_unreduced(a0) ^ mid.mul_base_unreduced(b);
                    gated[1] ^= mid.mul_base_unreduced(a0) ^ f0.mul_base_unreduced(b);
                    gated[0] ^= f0.mul_base_unreduced(a0);
                }
                None => {
                    plain[0] = plain[0] + f0;
                    plain[1] = plain[1] + mid;
                    plain[2] = plain[2] + f2;
                }
            }
        }
        std::array::from_fn(|j| gated[j].reduce_lanes() + plain[j])
    }

    /// Whether a block reaches the padding rows, so the rounds must sum every explicit pair.
    pub fn on_padding(&self) -> bool {
        self.eq.is_some()
    }

    /// Add the pair `(2k, 2k + 1)`'s round polynomial: the `ω` blocks without their weight to `omega` when
    /// `with_omega`, the others to `acc`. Without `x1`, the `X` coefficient added to `omega` may be anything.
    #[inline(always)]
    pub fn pair(&self, rows: &Window, k: usize, with_omega: bool, x1: bool, omega: &mut [F192], acc: &mut [F192]) {
        if let (Some(l), Some(folded)) = (self.plain, &self.folded) {
            // One `ω` block that is a linear form: its value at the two rows.
            if with_omega {
                let s = self.stride;
                let at = |u: usize| folded.get(u * s + l).copied().unwrap_or(self.tail[l]);
                let lo = at(2 * k);
                omega[0] += lo;
                if x1 {
                    omega[1] += lo + at(2 * k + 1);
                }
            }
            return;
        }
        let eq = self.eq.as_ref().map(|e| (at(e, 2 * k), at(e, 2 * k + 1)));
        if self.folded.is_none() && rows.cols.first().is_some_and(|c| 2 * k + 1 - rows.start < c.len()) {
            self.pair_columns(rows, k, with_omega, eq, omega, acc);
            return;
        }
        self.with_row(rows, 2 * k, |lo| {
            self.with_row(rows, 2 * k + 1, |hi| {
                for block in &self.blocks {
                    let (out, w) = match block.weight {
                        Weight::Omega if with_omega => (&mut *omega, None),
                        Weight::Omega => continue,
                        Weight::Eq => (&mut *acc, eq),
                    };
                    if w.is_some_and(|w| w.0.is_zero() && w.1.is_zero()) {
                        continue;
                    }
                    // A block that is its form alone puts the form's `X` coefficient only in the sum's, which
                    // without `x1` is not wanted: its value at the second row is skipped.
                    let exact = x1 || w.is_some() || block.gate.is_some();
                    let (mut c0, mut c1, mut c2) = (F192Unreduced::ZERO, F192Unreduced::ZERO, F192Unreduced::ZERO);
                    for &(f, l) in &block.products {
                        let (a0, a1, b0, b1) = (lo[f], hi[f], lo[l], hi[l]);
                        c0 ^= a0.mul_unreduced(b0);
                        if exact {
                            c1 ^= a1.mul_unreduced(b1);
                        }
                        c2 ^= (a0 + a1).mul_unreduced(b0 + b1);
                    }
                    let f0 = lo[block.linear] + c0.reduce();
                    let f2 = c2.reduce();
                    let mid = if exact {
                        f0 + hi[block.linear] + c1.reduce() + f2
                    } else {
                        F192::ZERO
                    };
                    add_block(out, w, block.gate.map(|g| (lo[g], hi[g])), [f0, mid, f2]);
                }
            })
        });
    }

    /// [`Self::pair`] on two rows of the `K` columns, before the first fold: a factor or gate is a column's value,
    /// so each product with it is a mixed one.
    #[inline(always)]
    fn pair_columns(
        &self,
        rows: &Window,
        k: usize,
        with_omega: bool,
        eq: Option<(F192, F192)>,
        omega: &mut [F192],
        acc: &mut [F192],
    ) {
        let (u0, u1) = (2 * k - rows.start, 2 * k + 1 - rows.start);
        let n = self.factors.len();
        let factor = |f: usize| {
            let c = rows.cols[self.factors[f]];
            (c[u0], c[u1])
        };
        // The linear slots at both rows.
        let mut lo = [MaybeUninit::<F192>::uninit(); MAX_SLOTS];
        let mut hi = [MaybeUninit::<F192>::uninit(); MAX_SLOTS];
        for ((l, a), b) in self.linears.iter().zip(&mut lo).zip(&mut hi) {
            let (x, y) = l.at_pair(|c| {
                let col = rows.cols[c];
                (col[u0], col[u1])
            });
            a.write(x);
            b.write(y);
        }
        let m = self.linears.len();
        // SAFETY: the loop above wrote the first `m` values of each.
        let (lo, hi) = unsafe { (lo[..m].assume_init_ref(), hi[..m].assume_init_ref()) };
        for block in &self.blocks {
            let (out, w) = match block.weight {
                Weight::Omega if with_omega => (&mut *omega, None),
                Weight::Omega => continue,
                Weight::Eq => (&mut *acc, eq),
            };
            if w.is_some_and(|w| w.0.is_zero() && w.1.is_zero()) {
                continue;
            }
            let (mut c0, mut c1, mut c2) = (F192Unreduced::ZERO, F192Unreduced::ZERO, F192Unreduced::ZERO);
            for &(f, l) in &block.products {
                let ((a0, a1), (b0, b1)) = (factor(f), (lo[l - n], hi[l - n]));
                c0 ^= b0.mul_base_unreduced(a0);
                c1 ^= b1.mul_base_unreduced(a1);
                c2 ^= (b0 + b1).mul_base_unreduced(a0 + a1);
            }
            let f0 = lo[block.linear - n] + c0.reduce();
            let f1 = hi[block.linear - n] + c1.reduce();
            let f2 = c2.reduce();
            add_block_base(out, w, block.gate.map(factor), [f0, f0 + f1 + f2, f2]);
        }
    }

    /// Every linear form at the sixteen rows from `u` of a window, `rows` the window's columns, folded at `x` over
    /// the eight pairs: `write(pair, form, value)`.
    fn fold_linears(&self, rows: &Window, u: usize, x: F192, mut write: impl FnMut(usize, usize, F192)) {
        let x8 = F192x8::splat(x);
        for (l, linear) in self.linears.iter().enumerate() {
            let (mut lo, mut hi) = (Prod8::ZERO, Prod8::ZERO);
            for &(c, w) in &linear.terms {
                let column = rows.cols[c];
                lo ^= mul_base_splat8(w, column[u..u + 8].try_into().unwrap());
                hi ^= mul_base_splat8(w, column[u + 8..u + 16].try_into().unwrap());
            }
            let constant = F192x8::splat(linear.constant);
            let (first, second) = F192x8::even_odd(lo.reduce_lanes() + constant, hi.reduce_lanes() + constant);
            for (i, v) in (first + x8 * (first + second)).to_array().into_iter().enumerate() {
                write(i, l, v);
            }
        }
    }

    /// Bind the lowest row variable at `x`: `explicit` rows after.
    pub fn fold(&mut self, explicit: usize, x: F192) {
        let s = self.stride;
        let n = self.factors.len();
        // Before the first fold, each linear form at the folded row is `(1 + x)·L(lo) + x·L(hi)`: its coefficients
        // times `1 + x` and `x` on the two rows' columns, with no product of the two rows' values.
        let split: Vec<SplitLinear> = match &self.folded {
            Some(_) => Vec::new(),
            None => (self.linears.iter())
                .map(|l| {
                    let terms = l.terms.iter().map(|&(c, w)| (c, w * (F192::ONE + x), w * x)).collect();
                    (l.constant, terms)
                })
                .collect(),
        };
        let rows = self.columns.first().map_or(0, |c| c.len());
        // SAFETY: every row writes each of its `s` values.
        let folded = unsafe {
            primitives::filled_vec(explicit * s, |out| {
                if s > 0 {
                    parallel::chunks_mut(out, s * FOLD_ROWS, |task, chunk| {
                        if let Some(old) = &self.folded {
                            // The rows whose two rows are both explicit, as one run, then those that reach the tail.
                            let first = task * FOLD_ROWS;
                            let whole = (old.len() / s / 2).saturating_sub(first).min(chunk.len() / s);
                            let (head, rest) = chunk.split_at_mut(whole * s);
                            fold_rows(head, &old[2 * first * s..2 * (first + whole) * s], s, x);
                            for (j, row) in rest.chunks_mut(s).enumerate() {
                                let k = first + whole + j;
                                let (lo, hi) = (
                                    old.get(2 * k * s..(2 * k + 1) * s),
                                    old.get((2 * k + 1) * s..(2 * k + 2) * s),
                                );
                                let (lo, hi) = (lo.unwrap_or(&self.tail), hi.unwrap_or(&self.tail));
                                fold_slices(row, lo, hi, x);
                            }
                            return;
                        }
                        let start = 2 * task * FOLD_ROWS;
                        let cols = self.window(start, start + 2 * FOLD_ROWS);
                        // Before the first fold, the linear forms of the leading groups of eight pairs come eight
                        // rows to a product.
                        let in_window = cols.cols.first().map_or(0, |c| c.len()) / 2;
                        let grouped = if VECTOR && self.folded.is_none() {
                            (chunk.len() / s).min(in_window) / 8 * 8
                        } else {
                            0
                        };
                        for g in 0..grouped / 8 {
                            self.fold_linears(&cols, 16 * g, x, |i, l, v| {
                                chunk[(8 * g + i) * s + n + l].write(v);
                            });
                        }
                        for (j, row) in chunk.chunks_mut(s).enumerate() {
                            let k = task * FOLD_ROWS + j;
                            if self.folded.is_none() && 2 * k + 1 < rows {
                                let u = 2 * j;
                                let column = |c: usize| (cols.cols[c][u], cols.cols[c][u + 1]);
                                for (o, &c) in row.iter_mut().zip(&self.factors) {
                                    let (a, b) = column(c);
                                    o.write(F192::from(a) + x.mul_base(a + b));
                                }
                                for (o, (constant, terms)) in row[n..].iter_mut().zip(&split).filter(|_| j >= grouped) {
                                    let sum = terms.iter().fold(F192Unreduced::ZERO, |acc, &(c, w0, w1)| {
                                        let (a, b) = column(c);
                                        acc ^ w0.mul_base_unreduced(a) ^ w1.mul_base_unreduced(b)
                                    });
                                    o.write(*constant + sum.reduce());
                                }
                                continue;
                            }
                            self.with_row(&cols, 2 * k, |lo| {
                                self.with_row(&cols, 2 * k + 1, |hi| {
                                    for ((o, &a), &b) in row.iter_mut().zip(lo).zip(hi) {
                                        o.write(fold(a, b, x));
                                    }
                                })
                            });
                        }
                    });
                }
            })
        };
        self.folded = Some(folded);
        if let Some(eq) = &mut self.eq {
            let (len, source) = (eq.len().div_ceil(2), &*eq);
            // SAFETY: every entry is written.
            let folded = unsafe {
                primitives::filled_vec(len, |out| {
                    parallel::chunks_mut(out, FOLD_ROWS * 8, |task, chunk| {
                        let start = task * FOLD_ROWS * 8;
                        // The pairs wholly inside `eq`, then the one that reaches past its end.
                        let whole = (source.len() / 2).saturating_sub(start).min(chunk.len());
                        let (head, tail) = chunk.split_at_mut(whole);
                        fold_adjacent(head, &source[2 * start..2 * (start + whole)], x);
                        for (j, o) in tail.iter_mut().enumerate() {
                            let k = start + whole + j;
                            let (a, b) = (source[2 * k], at(source, 2 * k + 1));
                            o.write(a + x * (a + b));
                        }
                    });
                })
            };
            *eq = folded;
        }
    }

    /// The base terms at the table's end, its rows bound: `omega` is `ω_F` there.
    pub fn end(&self, omega: F192) -> F192 {
        let eq = self.eq.as_ref().map(|e| e[0]);
        self.with_row(&self.window(0, 1), 0, |row| {
            self.blocks
                .iter()
                .map(|b| {
                    let w = match b.weight {
                        Weight::Omega => omega,
                        Weight::Eq => eq.expect("an eq table"),
                    };
                    w * form_at(b, row)
                })
                .sum()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_rng::Rng;
    use primitives::multilinear::{eq_table, poly_eval};

    /// The rounds of a table's base terms sum to its blocks over the rows, and end on the blocks at the bound point.
    #[test]
    fn base_matches_the_naive_sum_and_end() {
        let mut rng = Rng::new(0xba5e);
        for plain in [false, true] {
            check_base(&mut rng, plain);
        }
    }

    /// [`base_matches_the_naive_sum_and_end`] on three blocks, or with `plain` on one `ω` block that is a linear form.
    fn check_base(rng: &mut Rng, plain: bool) {
        let (m, rows, n_cols) = (7usize, 101usize, 5usize);
        let padrow: Vec<F64> = vec![F64::ZERO; n_cols];
        let columns: Vec<Vec<F64>> = (0..n_cols)
            .map(|_| {
                (0..1 << m)
                    .map(|u| if u < 109 { F64(rng.next_u64()) } else { F64::ZERO })
                    .collect()
            })
            .collect();
        let form = |rng: &mut Rng| {
            let mut f = Form::new(n_cols);
            f.constant = rng.ext();
            f.coeffs[1] = rng.ext();
            f.coeffs[3] = rng.ext();
            f.prods.push((0, 2, rng.ext()));
            f.prods.push((4, 4, rng.ext()));
            f.prods.push((1, 2, rng.ext()));
            f.prods.push((2, 2, rng.ext()));
            f
        };
        // The eq block must vanish on the zero padrow: no constant.
        let mut eq_form = form(rng);
        eq_form.constant = F192::ZERO;
        let mut linear = form(rng);
        linear.prods.clear();
        let blocks = if plain {
            vec![Block {
                weight: Weight::Omega,
                gate: None,
                form: linear,
            }]
        } else {
            vec![
                Block {
                    weight: Weight::Omega,
                    gate: None,
                    form: form(rng),
                },
                Block {
                    weight: Weight::Omega,
                    gate: Some(3),
                    form: form(rng),
                },
                Block {
                    weight: Weight::Eq,
                    gate: None,
                    form: eq_form,
                },
            ]
        };
        let tau = rng.ext_vec(m);
        let eq = eq_table(&tau);
        let omega: Vec<F192> = (0..1 << m)
            .map(|u| if u < rows { rng.ext() } else { F192::ZERO })
            .collect();
        let scales = [F192::ONE; 3];
        let row_value = |scales: &[F192], omega_u: F192, eq_u: F192, col: &dyn Fn(usize) -> F192| -> F192 {
            blocks
                .iter()
                .zip(scales)
                .map(|(b, &scale)| {
                    let w = if b.weight == Weight::Omega { omega_u } else { eq_u };
                    let mut f = b.form.constant;
                    for (i, &c) in b.form.coeffs.iter().enumerate() {
                        f += c * col(i);
                    }
                    for &(x, y, c) in &b.form.prods {
                        f += c * col(x) * col(y);
                    }
                    scale * w * b.gate.map_or(F192::ONE, col) * f
                })
                .sum()
        };
        let mut claim: F192 = (0..1 << m)
            .map(|u| row_value(&scales, omega[u], eq[u], &|c| F192::from(columns[c][u])))
            .sum();
        let refs: Vec<&[F64]> = columns.iter().map(Vec::as_slice).collect();
        let mut base = Base::new(blocks.clone(), refs, &padrow, (!plain).then(|| eq.clone()));
        let omega_only = [F192::ONE, F192::ONE, F192::ZERO];
        let omega_sum: F192 = (0..1 << m)
            .map(|u| row_value(&omega_only, omega[u], eq[u], &|c| F192::from(columns[c][u])))
            .sum();
        let first = base.omega_round(&omega[..rows], None);
        assert_eq!(first[1..].iter().copied().sum::<F192>(), omega_sum);
        // With `ω = θ·eq(τ, ·)` on the executed rows, factoring `eq(τ_0, X)` out gives the same polynomial.
        let theta = rng.ext();
        let omega_eq: Vec<F192> = eq[..rows].iter().map(|&e| theta * e).collect();
        assert_eq!(
            base.omega_round(&omega_eq, Some(tau[0])),
            base.omega_round(&omega_eq, None)
        );
        let mut om = omega.clone();
        let mut point = Vec::new();
        let mut explicit = 1 << m;
        for _ in 0..m {
            let mut poly = [F192::ZERO; 5];
            for k in 0..explicit / 2 {
                let mut under = [F192::ZERO; 4];
                base.pair(&base.window(2 * k, 2 * k + 2), k, true, true, &mut under, &mut poly);
                let (w0, w1) = (om[2 * k], om[2 * k] + om[2 * k + 1]);
                for j in 0..5 {
                    poly[j] += at(&under, j) * w0 + if j > 0 { under[j - 1] * w1 } else { F192::ZERO };
                }
            }
            assert_eq!(claim, poly[1..].iter().copied().sum::<F192>());
            let x = rng.ext();
            claim = poly_eval(&poly, x);
            om = (0..om.len() / 2)
                .map(|k| om[2 * k] + x * (om[2 * k] + om[2 * k + 1]))
                .collect();
            explicit /= 2;
            base.fold(explicit, x);
            point.push(x);
        }
        assert_eq!(claim, base.end(om[0]));
        let eqs = eq_table(&point);
        let mle = |f: &dyn Fn(usize) -> F192| (0..1 << m).map(|u| eqs[u] * f(u)).sum::<F192>();
        let cols: Vec<F192> = (0..n_cols).map(|c| mle(&|u| F192::from(columns[c][u]))).collect();
        let expected = row_value(&scales, mle(&|u| omega[u]), eq_eval_at(&tau, &point), &|c| cols[c]);
        assert_eq!(claim, expected);
    }

    fn eq_eval_at(a: &[F192], b: &[F192]) -> F192 {
        primitives::multilinear::eq_eval(a, b)
    }
}
