//! Hotwire's index side: the rounds over the index `j` of cycles, memory cells and instructions, lowest bit
//! first, each of degree 2.
//!
//! The summand is a sum of terms `coef·A(j)·B(j)` and `coef·A(j)` over arrays. An array stores its first entries
//! and has a closed form past them ([`Tail`]): zero for an array the pointers scatter, and the index's power or `eq`
//! and its shift by one for the tables that pair with them, the power with a step where the cells end. A pair of entries of a term is summed only where both of
//! its arrays can be nonzero, so a table need only be stored as far as its partner reaches.

use super::at;
use super::pointer::{Chunks, NO_INDEX};
use primitives::field::{F64, F64x8, F192, F192Unreduced, F192x8, Prod8, adjacent_products, fold_adjacent};
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// Rows ahead that a scatter prefetches its target.
const PREFETCH: usize = 16;

/// Pairs per task of a round.
const TASK_PAIRS: usize = 1 << 12;

/// Rows per task of a scatter.
const SCATTER_TASK: usize = 1 << 12;

/// Rows whose weights a scatter computes together, before it adds them.
const ROW_BLOCK: usize = 128;

/// The owners of a [`Scatter`]'s entries when the workers' adds outside their own ranges are made, each of every
/// `OWNERS`-th stripe of `2^STRIPE_BITS` entries.
const OWNERS: usize = 16;
const STRIPE_BITS: usize = 4;

/// Entries per task of a plain pass over an array: zeroing it, or finding its last nonzero entry.
const BLOCK: usize = 1 << 16;

/// The index of the last nonzero word, scanning from the end a vector's width at a time.
pub(super) fn last_nonzero(words: &[u64]) -> Option<usize> {
    const WIDTH: usize = 32;
    let (head, chunks) = words.split_at(words.len() % WIDTH);
    for (c, chunk) in chunks.as_chunks::<WIDTH>().0.iter().enumerate().rev() {
        if chunk.iter().fold(0, |any, &w| any | w) != 0 {
            return chunk.iter().rposition(|&w| w != 0).map(|i| head.len() + c * WIDTH + i);
        }
    }
    head.iter().rposition(|&w| w != 0)
}

/// Indices per task of [`Scatter::ranged`], and the rows it assigns to a task together.
const RANGE: usize = 1 << 15;
const BLOCK_ROWS: usize = 64;

/// A task's adds outside its range, `(index, weight)` by their owner.
type Foreign = Vec<Vec<(u32, F192)>>;

/// An access of [`Scatter::ranged`]: the array it adds into, its rows' words, their indices and its shift.
pub struct Access<'a> {
    pub target: usize,
    pub words: &'a [u64],
    pub index: &'a [u32],
    pub shift: usize,
}

/// Entries per flag of whether a [`Scatter`] block was reached.
const TOUCH_BITS: usize = 10;

/// One term of the summand, over arrays named by position.
#[derive(Clone, Copy, Debug)]
pub enum Term {
    Product { coef: F192, a: usize, b: usize },
    Single { coef: F192, a: usize },
}

/// What the index side ends at: the point `r`, every array's value there, and the claim the last round leaves.
pub struct IndexEnd {
    pub point: Vec<F192>,
    pub values: Vec<F192>,
    pub claim: F192,
}

/// What an array holds past its stored entries, at index `j` over the variables still unbound.
#[derive(Clone, Debug)]
pub enum Tail {
    Zero,
    /// `c·ratio^j`.
    Powers {
        c: F192,
        ratio: F64,
    },
    /// `c·ratio^j + d` below `end` and `c·ratio^j + edge` at `end`: powers plus a constant step, which binding the
    /// lowest variable keeps in this form with one entry at the step's edge.
    Stepped {
        c: F192,
        ratio: F64,
        d: F192,
        end: usize,
        edge: F192,
    },
    /// `a·eq(point, j) + b·eq(point, j + 1)`, the point lowest variable first.
    Eq(ShiftEq),
}

/// `eq(point, j)` as the product of two small tables, `eq` of the low half of the point's variables at `j`'s low
/// bits and of the high half at its high bits, so an array that is all tail costs no memory and no fold.
#[derive(Clone, Debug)]
struct SplitEq {
    point: Vec<F192>,
    /// The variables `low` covers.
    bits: usize,
    low: Vec<F192>,
    high: Vec<F192>,
}

impl SplitEq {
    fn new(point: Vec<F192>) -> Self {
        let bits = point.len().div_ceil(2);
        let low = primitives::multilinear::eq_table_serial(&point[..bits]);
        let high = primitives::multilinear::eq_table_serial(&point[bits..]);
        Self { point, bits, low, high }
    }

    /// The value at `j`, whose bits past the point's are ignored.
    #[inline(always)]
    fn at(&self, j: usize) -> F192 {
        self.low[j & (self.low.len() - 1)] * self.high[(j >> self.bits) & (self.high.len() - 1)]
    }
}

/// `a·eq(point, j) + b·eq(point, j + 1)`, the second term dropped at the top index: `eq(ζ, ·)` and its shift by one
/// together, which binding the lowest variable keeps in this form. A pair of entries `2i, 2i + 1` shares `eq`'s high
/// table entry with the pair's low-table values `pairs[i]`, but for the term of a run's last pair that reaches the
/// next run's first entry.
#[derive(Clone, Debug)]
pub struct ShiftEq {
    a: F192,
    b: F192,
    eq: SplitEq,
    pairs: Vec<[F192; 2]>,
}

impl ShiftEq {
    pub fn new(a: F192, b: F192, point: Vec<F192>) -> Self {
        let eq = SplitEq::new(point);
        let low = &eq.low;
        let pairs = (0..low.len() / 2)
            .map(|i| {
                let next = low.get(2 * i + 2).map_or(F192::ZERO, |&e| b * e);
                [a * low[2 * i] + b * low[2 * i + 1], a * low[2 * i + 1] + next]
            })
            .collect();
        Self { a, b, eq, pairs }
    }

    #[inline(always)]
    fn at(&self, j: usize) -> F192 {
        let next = if j + 1 < 1 << self.eq.point.len() {
            self.b * self.eq.at(j + 1)
        } else {
            F192::ZERO
        };
        self.a * self.eq.at(j) + next
    }

    /// Bound the lowest variable at `x`: `eq(z, 2j' + 1) = z_0·eq(z', j')` and `eq(z, 2j' + 2) = (1 + z_0)·eq(z', j' + 1)`.
    fn fold(&self, x: F192) -> Self {
        let z = self.eq.point[0];
        Self::new(
            self.a * (F192::ONE + z + x) + self.b * z * (F192::ONE + x),
            self.b * x * (F192::ONE + z),
            self.eq.point[1..].to_vec(),
        )
    }
}

impl Tail {
    #[inline(never)]
    fn at(&self, j: usize) -> F192 {
        match self {
            Self::Zero => F192::ZERO,
            Self::Powers { c, ratio } => c.mul_base(ratio.pow(j as u128)),
            Self::Stepped { c, ratio, d, end, edge } => {
                let step = match j.cmp(end) {
                    std::cmp::Ordering::Less => *d,
                    std::cmp::Ordering::Equal => *edge,
                    std::cmp::Ordering::Greater => F192::ZERO,
                };
                c.mul_base(ratio.pow(j as u128)) + step
            }
            Self::Eq(eq) => eq.at(j),
        }
    }

    /// The index from which the array is zero whatever its head, if there is one.
    fn extent(&self) -> Option<usize> {
        match self {
            Self::Zero => Some(0),
            Self::Stepped { c, d, end, .. } if c.is_zero() && d.is_zero() => Some(end + 1),
            _ => None,
        }
    }

    /// The tail once the lowest variable is bound at `x`.
    fn fold(&self, x: F192) -> Self {
        match self {
            Self::Zero => Self::Zero,
            Self::Powers { c, ratio } => Self::Powers {
                c: *c * (F192::ONE + x.mul_base(F64::ONE + *ratio)),
                ratio: ratio.square(),
            },
            Self::Stepped { c, ratio, d, end, edge } => {
                // Pairs `2j', 2j' + 1` below the step stay `d`; the pair holding the edge mixes `d` and `edge`.
                let one = F192::ONE + x;
                let edge = if end % 2 == 0 {
                    *edge * one
                } else {
                    *d * one + x * *edge
                };
                Self::Stepped {
                    c: *c * (F192::ONE + x.mul_base(F64::ONE + *ratio)),
                    ratio: ratio.square(),
                    d: *d,
                    end: end / 2,
                    edge,
                }
            }
            Self::Eq(eq) => Self::Eq(eq.fold(x)),
        }
    }
}

/// Writes the entries `start..start + out.len()` of an array into `out`.
pub type Fill<'a> = Box<dyn Fn(usize, &mut [MaybeUninit<F192>]) + Sync + 'a>;

/// An array's stored entries: held, computed a range at a time where the first round reads them, which saves
/// writing and reading them whole, or another array's held entries from its second, read in place.
enum Head<'a> {
    Stored(Vec<F192>),
    Lazy { len: usize, fill: Fill<'a> },
    Next { of: usize, len: usize },
}

/// An array of the summand: its stored entries, then its tail.
pub struct Array<'a> {
    head: Head<'a>,
    pub tail: Tail,
}

impl From<Vec<F192>> for Array<'_> {
    fn from(head: Vec<F192>) -> Self {
        Self::new(head, Tail::Zero)
    }
}

impl<'a> Array<'a> {
    pub fn new(head: Vec<F192>, tail: Tail) -> Self {
        Self {
            head: Head::Stored(head),
            tail,
        }
    }

    /// An array whose `len` stored entries `fill` computes.
    pub fn lazy(len: usize, fill: Fill<'a>, tail: Tail) -> Self {
        Self {
            head: Head::Lazy { len, fill },
            tail,
        }
    }

    /// An array whose stored entries are those of the array at position `of`, held, from its second.
    pub fn next(of: usize, len: usize, tail: Tail) -> Self {
        Self {
            head: Head::Next { of, len },
            tail,
        }
    }

    /// The number of stored entries.
    fn head_len(&self) -> usize {
        match &self.head {
            Head::Stored(head) => head.len(),
            Head::Lazy { len, .. } | Head::Next { len, .. } => *len,
        }
    }

    /// The indices, of `size`, where it can be nonzero.
    fn len(&self, size: usize) -> usize {
        self.tail
            .extent()
            .map_or(size, |extent| self.head_len().max(extent).min(size))
    }
}

/// The stored entries `range` of `arrays[a]`, computed into `scratch` if they are not held.
fn head_range<'s>(
    arrays: &'s [Array],
    a: usize,
    range: std::ops::Range<usize>,
    scratch: &'s mut Vec<MaybeUninit<F192>>,
) -> &'s [F192] {
    match &arrays[a].head {
        Head::Stored(head) => &head[range],
        Head::Lazy { fill, .. } => {
            scratch.resize_with(range.len(), MaybeUninit::uninit);
            fill(range.start, &mut scratch[..range.len()]);
            // SAFETY: `fill` wrote every entry.
            unsafe { scratch[..range.len()].assume_init_ref() }
        }
        Head::Next { .. } if range.is_empty() => &[],
        Head::Next { of, .. } => match &arrays[*of].head {
            Head::Stored(head) => &head[range.start + 1..range.end + 1],
            _ => panic!("the next of a held array"),
        },
    }
}

/// The value of `arrays[a]` at `j`.
fn value(arrays: &[Array], a: usize, j: usize) -> F192 {
    if j < arrays[a].head_len() {
        head_range(arrays, a, j..j + 1, &mut Vec::new())[0]
    } else {
        arrays[a].tail.at(j)
    }
}

/// The pairs a round sums, given where each array can be nonzero.
fn task_pairs(lens: &[usize], terms: &[Term]) -> usize {
    (terms.iter())
        .map(|&t| match t {
            Term::Product { a, b, .. } => lens[a].min(lens[b]),
            Term::Single { a, .. } => lens[a],
        })
        .max()
        .unwrap_or(0)
        .div_ceil(2)
}

/// A task's entries of an array, from index `offset`.
#[derive(Clone, Copy)]
struct View<'a> {
    head: &'a [F192],
    offset: usize,
    /// The indices from `offset` where the array can be nonzero.
    len: usize,
    tail: &'a Tail,
}

impl View<'_> {
    #[inline(always)]
    fn at(&self, i: usize) -> F192 {
        match self.head.get(i) {
            Some(&v) => v,
            None => self.tail.at(self.offset + i),
        }
    }

    /// The `eq` of an array that is all `eq` tail.
    #[inline(always)]
    fn eq(&self) -> Option<&ShiftEq> {
        match self.tail {
            Tail::Eq(eq) if self.head.is_empty() && eq.eq.bits > 0 => Some(eq),
            _ => None,
        }
    }

    /// The tail of an array that is all powers tail.
    #[inline(always)]
    fn powers(&self) -> Option<&Tail> {
        match self.tail {
            Tail::Powers { .. } | Tail::Stepped { .. } if self.head.is_empty() => Some(self.tail),
            _ => None,
        }
    }

    /// The pairs read from the stored entries alone.
    #[inline(always)]
    fn stored_pairs(&self) -> usize {
        match self.tail {
            Tail::Zero => self.head.len().div_ceil(2),
            _ => self.head.len() / 2,
        }
    }
}

/// A product term's sums over the pairs `k` in `pairs` of `other` and an array that is all `eq` tail: the pairs that
/// share `j`'s high bits take `pairs` of the low table alone, one product by the high table's entry per run, and the
/// run's last pair the shifted term that reaches the next run.
#[inline(always)]
fn add_eq_product(acc: &mut [F192Unreduced; 3], shift: &ShiftEq, other: View, pairs: std::ops::Range<usize>) {
    let eq = &shift.eq;
    let mask = (1 << eq.bits) - 1;
    let n = 1usize << eq.point.len();
    let mut k = pairs.start;
    while k < pairs.end {
        // `bits ≥ 1` and `offset` is even, so a pair never crosses a run.
        let j = other.offset + 2 * k;
        let next_run = k + ((mask + 1) - (j & mask)) / 2;
        let run = pairs.end.min(next_run);
        // The run's pairs that `other` stores whole, then the rest.
        let (first, full) = (
            ((other.offset + 2 * k) & mask) / 2,
            run.min((other.head.len() / 2).max(k)),
        );
        let mut sums = [F192Unreduced::ZERO; 3];
        if full > k {
            sums = adjacent_products(
                &shift.pairs.as_flattened()[2 * first..2 * (first + full - k)],
                &other.head[2 * k..2 * full],
            );
        }
        for k in full..run {
            let [p0, p1] = shift.pairs[((other.offset + 2 * k) & mask) / 2];
            let (o0, o1) = (other.at(2 * k), other.at(2 * k + 1));
            sums[0] ^= p0.mul_unreduced(o0);
            sums[1] ^= p1.mul_unreduced(o1);
            sums[2] ^= (p0 + p1).mul_unreduced(o0 + o1);
        }
        let h = eq.high[j >> eq.bits];
        for (a, s) in acc.iter_mut().zip(sums) {
            *a ^= s.reduce().mul_unreduced(h);
        }
        let across = other.offset + 2 * run;
        if run == next_run && across < n && !shift.b.is_zero() {
            let extra = shift.b * eq.low[0] * eq.high[across >> eq.bits];
            let (o0, o1) = (other.at(2 * run - 2), other.at(2 * run - 1));
            acc[1] ^= extra.mul_unreduced(o1);
            acc[2] ^= extra.mul_unreduced(o0 + o1);
        }
        k = run;
    }
}

/// A product term's sums over the pairs `k` in `pairs` of `other` and an array that is all powers tail,
/// `c·r^j + step(j)`: with `e_b = Σ w(j + b)·r^j` over the pairs' even indices `j`, a base-field power per entry, the
/// products are `c·e_0`, `c·r·e_1` and `c·(1 + r)·(e_0 + e_1)`. The step adds its constant times the entries' sums, but
/// at the pairs that reach its edge.
#[inline(always)]
fn add_powers_product(acc: &mut [F192Unreduced; 3], tail: &Tail, other: View, pairs: std::ops::Range<usize>) {
    let (c, r, step) = match *tail {
        Tail::Powers { c, ratio } => (c, ratio, None),
        Tail::Stepped { c, ratio, d, end, edge } => (c, ratio, Some((d, end, edge))),
        _ => unreachable!("a powers tail"),
    };
    if pairs.is_empty() {
        return;
    }
    // The pairs whose entries are both below the step's edge.
    let below = step.map_or(pairs.end, |(_, end, _)| {
        (end.saturating_sub(other.offset) / 2).clamp(pairs.start, pairs.end)
    });
    let (mut e0, mut e1) = (F192Unreduced::ZERO, F192Unreduced::ZERO);
    let (mut t0, mut t1) = (F192::ZERO, F192::ZERO);
    let mut edge_sums = [F192Unreduced::ZERO; 3];
    // `r^j` at the next pair's even index, eight pairs at a time where both entries are stored and below the edge.
    let r2 = r.square();
    let mut power = r.pow((other.offset + 2 * pairs.start) as u128);
    let mut k = pairs.start;
    let grouped = (other.head.len() / 2).min(below);
    if k + 8 <= grouped {
        let mut powers = [power; 8];
        for i in 1..8 {
            powers[i] = powers[i - 1] * r2;
        }
        let step8 = r2.pow(8);
        let (mut e0_8, mut e1_8) = (Prod8::ZERO, Prod8::ZERO);
        let zero = F192x8::splat(F192::ZERO);
        let (mut t0_8, mut t1_8) = (zero, zero);
        while k + 8 <= grouped {
            let h = &other.head[2 * k..2 * k + 16];
            let (even, odd) = F192x8::even_odd(
                F192x8::from_array(h[..8].try_into().unwrap()),
                F192x8::from_array(h[8..].try_into().unwrap()),
            );
            let p = F64x8::from_array(&powers);
            e0_8 ^= even.mul_base_unreduced(p);
            e1_8 ^= odd.mul_base_unreduced(p);
            t0_8 = t0_8 + even;
            t1_8 = t1_8 + odd;
            powers = powers.map(|p| p * step8);
            k += 8;
        }
        power = powers[0];
        e0 ^= F192Unreduced::from(e0_8.reduce());
        e1 ^= F192Unreduced::from(e1_8.reduce());
        t0 += t0_8.to_array().into_iter().sum::<F192>();
        t1 += t1_8.to_array().into_iter().sum::<F192>();
    }
    for k in k..pairs.end {
        let (w0, w1) = (other.at(2 * k), other.at(2 * k + 1));
        e0 ^= w0.mul_base_unreduced(power);
        e1 ^= w1.mul_base_unreduced(power);
        power *= r2;
        if k < below {
            t0 += w0;
            t1 += w1;
        } else if let Some((d, end, edge)) = step {
            let j = other.offset + 2 * k;
            let at = |j: usize| match j.cmp(&end) {
                std::cmp::Ordering::Less => d,
                std::cmp::Ordering::Equal => edge,
                std::cmp::Ordering::Greater => F192::ZERO,
            };
            let (s0, s1) = (at(j), at(j + 1));
            edge_sums[0] ^= w0.mul_unreduced(s0);
            edge_sums[1] ^= w1.mul_unreduced(s1);
            edge_sums[2] ^= (w0 + w1).mul_unreduced(s0 + s1);
        }
    }
    let (e0, e1) = (e0.reduce(), e1.reduce());
    let d = step.map_or(F192::ZERO, |(d, ..)| d);
    acc[0] ^= c.mul_unreduced(e0) ^ d.mul_unreduced(t0) ^ edge_sums[0];
    acc[1] ^= c.mul_base(r).mul_unreduced(e1) ^ d.mul_unreduced(t1) ^ edge_sums[1];
    acc[2] ^= (c + c.mul_base(r)).mul_unreduced(e0 + e1) ^ edge_sums[2];
}

/// Each term's sums over a task's pairs: `A·B` at `X = 0`, `1` and `∞` for a product (unreduced), `A` at `0` and `1`
/// for a single.
struct Sums {
    products: Vec<[F192Unreduced; 3]>,
    singles: Vec<[F192; 2]>,
}

impl Sums {
    fn new(terms: &[Term]) -> Self {
        let n_products = terms.iter().filter(|t| matches!(t, Term::Product { .. })).count();
        Self {
            products: vec![[F192Unreduced::ZERO; 3]; n_products],
            singles: vec![[F192::ZERO; 2]; terms.len() - n_products],
        }
    }

    /// Add the terms over the pairs `k` in `range` of `arrays`.
    #[inline(always)]
    fn add(&mut self, terms: &[Term], arrays: &[View], range: std::ops::Range<usize>) {
        let (mut p, mut q) = (0, 0);
        for &term in terms {
            match term {
                Term::Product { a, b, .. } => {
                    let (a, b) = (arrays[a], arrays[b]);
                    let end = range.end.min(a.len.div_ceil(2)).min(b.len.div_ceil(2)).max(range.start);
                    let acc = &mut self.products[p];
                    p += 1;
                    if let Some((eq, other)) = (a.eq().map(|e| (e, b))).or_else(|| b.eq().map(|e| (e, a))) {
                        add_eq_product(acc, eq, other, range.start..end);
                        continue;
                    }
                    if let Some((tail, other)) = (a.powers().map(|t| (t, b))).or_else(|| b.powers().map(|t| (t, a))) {
                        add_powers_product(acc, tail, other, range.start..end);
                        continue;
                    }
                    let stored = end.min(a.stored_pairs()).min(b.stored_pairs()).max(range.start);
                    let (ah, bh) = (a.head, b.head);
                    // The pairs both store whole, then the rest.
                    let full = stored.min(ah.len() / 2).min(bh.len() / 2).max(range.start);
                    if full > range.start {
                        let sums = adjacent_products(&ah[2 * range.start..2 * full], &bh[2 * range.start..2 * full]);
                        for (a, s) in acc.iter_mut().zip(sums) {
                            *a ^= s;
                        }
                    }
                    for k in full..stored {
                        let (a0, a1, b0, b1) = (ah[2 * k], at(ah, 2 * k + 1), bh[2 * k], at(bh, 2 * k + 1));
                        acc[0] ^= a0.mul_unreduced(b0);
                        acc[1] ^= a1.mul_unreduced(b1);
                        acc[2] ^= (a0 + a1).mul_unreduced(b0 + b1);
                    }
                    for k in stored..end {
                        let (a0, a1, b0, b1) = (a.at(2 * k), a.at(2 * k + 1), b.at(2 * k), b.at(2 * k + 1));
                        acc[0] ^= a0.mul_unreduced(b0);
                        acc[1] ^= a1.mul_unreduced(b1);
                        acc[2] ^= (a0 + a1).mul_unreduced(b0 + b1);
                    }
                }
                Term::Single { a, .. } => {
                    let end = range.end.min(arrays[a].len.div_ceil(2)).max(range.start);
                    let acc = &mut self.singles[q];
                    for k in range.start..end {
                        acc[0] += arrays[a].at(2 * k);
                        acc[1] += arrays[a].at(2 * k + 1);
                    }
                    q += 1;
                }
            }
        }
    }

    fn combine(mut self, other: Self) -> Self {
        for (x, y) in self.products.iter_mut().zip(other.products) {
            for (x, y) in x.iter_mut().zip(y) {
                *x ^= y;
            }
        }
        for (x, y) in self.singles.iter_mut().zip(other.singles) {
            x[0] += y[0];
            x[1] += y[1];
        }
        self
    }

    /// The round polynomial's coefficients.
    fn poly(self, terms: &[Term]) -> [F192; 3] {
        let mut poly = [F192::ZERO; 3];
        let (mut products, mut singles) = (self.products.into_iter(), self.singles.into_iter());
        for &term in terms {
            match term {
                Term::Product { coef, .. } => {
                    let [lo, hi, mixed] = products.next().expect("a product's sums").map(F192Unreduced::reduce);
                    poly[0] += coef * lo;
                    poly[1] += coef * (hi + lo + mixed);
                    poly[2] += coef * mixed;
                }
                Term::Single { coef, .. } => {
                    let [lo, hi] = singles.next().expect("a single's sums");
                    poly[0] += coef * lo;
                    poly[1] += coef * (lo + hi);
                }
            }
        }
        poly
    }
}

/// The first round's polynomial, over `size` indices.
fn first_round(arrays: &[Array], terms: &[Term], size: usize) -> [F192; 3] {
    let lens: Vec<usize> = arrays.iter().map(|a| a.len(size)).collect();
    parallel::fold_reduce(
        task_pairs(&lens, terms).div_ceil(TASK_PAIRS),
        || Sums::new(terms),
        |acc, task| {
            let offset = 2 * task * TASK_PAIRS;
            let mut scratch: Vec<Vec<MaybeUninit<F192>>> = arrays.iter().map(|_| Vec::new()).collect();
            let views: Vec<View> = (arrays.iter().enumerate().zip(&lens))
                .zip(&mut scratch)
                .map(|(((i, a), &len), scratch)| {
                    let n = a.head_len();
                    View {
                        head: head_range(arrays, i, offset.min(n)..(offset + 2 * TASK_PAIRS).min(n), scratch),
                        offset,
                        len: len.saturating_sub(offset),
                        tail: &a.tail,
                    }
                })
                .collect();
            acc.add(terms, &views, 0..TASK_PAIRS);
        },
        Sums::combine,
    )
    .poly(terms)
}

/// Bind the lowest variable of every array, of `size` indices, at `x`, and sum the next round's polynomial, in one
/// pass: a task folds its range of every array and sums the terms over it while it is in cache.
fn fold_round(arrays: &[Array], terms: &[Term], x: F192, size: usize) -> (Vec<Array<'static>>, [F192; 3]) {
    let half = size / 2;
    let tails: Vec<Tail> = arrays.iter().map(|a| a.tail.fold(x)).collect();
    let lens: Vec<usize> = arrays.iter().map(|a| a.head_len().div_ceil(2)).collect();
    let mut out: Vec<Vec<MaybeUninit<F192>>> = lens.iter().map(|&n| primitives::uninit_vec(n)).collect();
    let ptrs: Vec<parallel::SendPtr<MaybeUninit<F192>>> =
        out.iter_mut().map(|o| parallel::SendPtr(o.as_mut_ptr())).collect();
    let summed: Vec<usize> = (lens.iter().zip(&tails))
        .map(|(&n, tail)| tail.extent().map_or(half, |extent| n.max(extent)))
        .collect();
    let pairs = (lens.iter().map(|n| n.div_ceil(2)).max().unwrap_or(0)).max(task_pairs(&summed, terms));
    let sums = parallel::fold_reduce(
        pairs.div_ceil(TASK_PAIRS),
        || Sums::new(terms),
        |acc, task| {
            let range = task * TASK_PAIRS..(task + 1) * TASK_PAIRS;
            let offset = 2 * range.start;
            let mut scratch: Vec<Vec<MaybeUninit<F192>>> = arrays.iter().map(|_| Vec::new()).collect();
            let views: Vec<View> = (arrays.iter().enumerate().zip(&tails))
                .zip(ptrs.iter().zip(&lens))
                .zip(&mut scratch)
                .map(|((((i, a), tail), (ptr, &n)), scratch)| {
                    let (lo, hi) = (offset.min(n), (2 * range.end).min(n));
                    // SAFETY: entries `lo..hi` of this array are this task's alone.
                    let dst = unsafe { std::slice::from_raw_parts_mut(ptr.0.add(lo), hi - lo) };
                    // The stored entries these outputs read, from `2lo`.
                    let head_len = a.head_len();
                    let head = head_range(arrays, i, (2 * lo).min(head_len)..(2 * hi).min(head_len), scratch);
                    // The outputs of whole stored pairs, then the last one's, which can take its second from the tail.
                    let full = (head_len / 2).clamp(lo, hi);
                    let (whole, rest) = dst.split_at_mut(full - lo);
                    if full > lo {
                        fold_adjacent(whole, &head[..2 * (full - lo)], x);
                    }
                    for (j, o) in rest.iter_mut().enumerate() {
                        let i = 2 * (full + j) - 2 * lo;
                        let (a0, a1) = (
                            head[i],
                            head.get(i + 1).copied().unwrap_or_else(|| a.tail.at(2 * lo + i + 1)),
                        );
                        o.write(a0 + x * (a0 + a1));
                    }
                    // SAFETY: the loop above wrote every entry.
                    let dst = unsafe { dst.assume_init_mut() };
                    let len = match tail.extent() {
                        Some(0) => dst.len(),
                        Some(extent) => dst.len().max(extent.saturating_sub(offset)),
                        None => half.saturating_sub(offset),
                    };
                    View {
                        head: dst,
                        offset,
                        len,
                        tail,
                    }
                })
                .collect();
            // The views start at the task's first pair.
            acc.add(terms, &views, 0..TASK_PAIRS);
        },
        Sums::combine,
    );
    let arrays = out
        .into_iter()
        // SAFETY: task `t` wrote entries `2t·TASK_PAIRS..2(t + 1)·TASK_PAIRS` of each array, and the tasks reach every
        // entry: `pairs ≥ ⌈n/2⌉` for each array's `n` entries.
        .map(|head| unsafe { primitives::assume_init_vec(head) })
        .zip(tails)
        .map(|(head, tail)| Array::new(head, tail))
        .collect();
    (arrays, sums.poly(terms))
}

/// The index side over `n_vars` variables. `round` takes each round polynomial's coefficients and returns the
/// challenge.
pub fn prove(
    n_vars: usize,
    mut arrays: Vec<Array<'_>>,
    terms: &[Term],
    round: &mut dyn FnMut(&[F192]) -> F192,
) -> IndexEnd {
    assert!(
        arrays.iter().all(|a| a.head_len() <= 1 << n_vars),
        "an array past 2^{n_vars}"
    );
    let mut size = 1usize << n_vars;
    let mut point = Vec::with_capacity(n_vars);
    let mut claim = None;
    let mut poly = first_round(&arrays, terms, size);
    for _ in 0..n_vars {
        debug_assert!(claim.is_none_or(|c: F192| c == poly[1] + poly[2]));
        let x = round(&poly);
        claim = Some(primitives::multilinear::poly_eval(&poly, x));
        (arrays, poly) = fold_round(&arrays, terms, x, size);
        size /= 2;
        point.push(x);
    }
    let values: Vec<F192> = (0..arrays.len()).map(|a| value(&arrays, a, 0)).collect();
    let last = terms
        .iter()
        .map(|&term| match term {
            Term::Product { coef, a, b } => coef * values[a] * values[b],
            Term::Single { coef, a } => coef * values[a],
        })
        .sum();
    debug_assert!(claim.is_none_or(|c| c == last));
    IndexEnd {
        point,
        values,
        claim: last,
    }
}

/// An array the pointers of many columns add into at once: three `u64` limbs per entry, added by XOR, laid out
/// as [`F192`] is so the array becomes one without a copy. An index past its length sets `overflow` and adds
/// nothing, so a caller that sized it for the honest indices can redo it at full size.
pub struct Scatter {
    limbs: Vec<AtomicU64>,
    overflow: AtomicBool,
    /// Whether the pool has one worker, so no two adds run at once and an add needs no read-modify-write.
    alone: bool,
    /// Per block of `2^TOUCH_BITS` entries, whether an add reached it, so the zero tail is not searched.
    touched: Vec<AtomicBool>,
}

impl Scatter {
    pub fn new(len: usize) -> Self {
        // Zeros streamed out: the adds come after the array has left the cache.
        const ZEROS: [u64; 512] = [0; 512];
        let zero = |limbs: &mut [MaybeUninit<AtomicU64>]| {
            // SAFETY: `AtomicU64` has `u64`'s layout.
            let limbs: &mut [MaybeUninit<u64>] =
                unsafe { std::slice::from_raw_parts_mut(limbs.as_mut_ptr().cast(), limbs.len()) };
            // SAFETY: the region drops at the end of this task, before anything else reads the limbs.
            let stream = unsafe { primitives::stream::Stream::new() };
            for part in limbs.chunks_mut(ZEROS.len()) {
                stream.copy(part, &ZEROS[..part.len()]);
            }
        };
        // SAFETY: every limb is written.
        let limbs = unsafe {
            primitives::filled_vec(3 * len, |limbs| {
                parallel::chunks_mut(limbs, 3 * BLOCK, |_, chunk| zero(chunk));
            })
        };
        Self {
            limbs,
            overflow: AtomicBool::new(false),
            alone: parallel::num_threads() == 1,
            touched: (0..len.div_ceil(1 << TOUCH_BITS))
                .map(|_| AtomicBool::new(false))
                .collect(),
        }
    }

    /// `K` arrays of `lens`, filled with every access's adds in one pass over the indices: each task owns a range of
    /// indices of every array, zeroes it and adds there the rows of every block of [`BLOCK_ROWS`] rows whose middle
    /// index falls in it. Its other adds wait until every task is done. Access `a` adds its rows' weights, which
    /// `weights(a, rows, out)` writes in `out`, into array `accesses[a].target`.
    pub fn ranged<const K: usize>(
        lens: [usize; K],
        chunks: &Chunks,
        accesses: &[Access],
        weights: impl Fn(usize, std::ops::Range<usize>, &mut [F192]) + Sync,
    ) -> [Scatter; K] {
        for access in accesses {
            assert_eq!(access.words.len(), access.index.len(), "an index per word");
            assert!(access.target < K, "an access into one of the arrays");
        }
        let ranges = lens.iter().max().map_or(0, |&len| len.div_ceil(RANGE)).max(1);
        // Each block's range, from the middle of its first, middle and last index, then the blocks by range.
        let range_of: Vec<(Vec<u32>, Vec<u32>)> = parallel::map_collect(accesses.len(), |a| {
            let access = &accesses[a];
            let mut counts = vec![0; ranges];
            let of = (access.index.chunks(BLOCK_ROWS))
                .map(|rows| {
                    let mut three = [rows[0], rows[rows.len() / 2], rows[rows.len() - 1]];
                    three.sort_unstable();
                    let r = match three[1] {
                        NO_INDEX => 0,
                        j => ((j as usize + access.shift) / RANGE).min(ranges - 1),
                    };
                    counts[r] += 1;
                    r as u32
                })
                .collect();
            (of, counts)
        });
        // Where each range's blocks start, and within it each access's.
        let (mut first, mut at) = (Vec::with_capacity(ranges + 1), vec![vec![0u32; ranges]; accesses.len()]);
        let mut total = 0;
        for r in 0..ranges {
            first.push(total);
            for (at, (_, counts)) in at.iter_mut().zip(&range_of) {
                at[r] = total;
                total += counts[r];
            }
        }
        first.push(total);
        let mut blocks = primitives::uninit_vec::<(u32, u32)>(total as usize);
        let out = parallel::SendPtr(blocks.as_mut_ptr());
        parallel::for_each(accesses.len(), |a| {
            let mut at = at[a].clone();
            for (b, &r) in range_of[a].0.iter().enumerate() {
                // SAFETY: access `a`'s slots of range `r` are its own, below `total`.
                unsafe {
                    out.add(at[r as usize] as usize)
                        .write(MaybeUninit::new((a as u32, b as u32)))
                };
                at[r as usize] += 1;
            }
        });
        // SAFETY: every block has a slot, so every slot is written.
        let blocks = unsafe { primitives::assume_init_vec(blocks) };
        drop(range_of);
        let mut limbs = lens.map(|len| primitives::uninit_vec::<AtomicU64>(3 * len));
        let ptrs = limbs.each_mut().map(|l| parallel::SendPtr(l.as_mut_ptr()));
        let window = 1usize << chunks.widths[0];
        // Per task, per array, its adds outside its range by their owner, and one past the highest index it added.
        let parts: Vec<([Foreign; K], [usize; K])> = parallel::map_collect(ranges, |r| {
            let own = lens.map(|len| (r * RANGE).min(len)..((r + 1) * RANGE).min(len));
            for (ptr, own) in ptrs.iter().zip(&own) {
                // SAFETY: the range's limbs are this task's alone, inside the array, and zero is an `AtomicU64`.
                unsafe { std::ptr::write_bytes(ptr.0.add(3 * own.start), 0, 3 * own.len()) };
            }
            let mut foreign: [Foreign; K] = std::array::from_fn(|_| vec![Vec::new(); OWNERS]);
            let mut push = |k: usize, j: usize, w: F192| {
                let key = u32::try_from(j).expect("an index below 2^32");
                foreign[k][(j >> STRIPE_BITS) % OWNERS].push((key, w));
            };
            let mut top = [0; K];
            let mut block = [F192::ZERO; BLOCK_ROWS];
            for &(a, b) in &blocks[first[r] as usize..first[r + 1] as usize] {
                let access = &accesses[a as usize];
                let (k, shift) = (access.target, access.shift);
                let (own, ptr) = (&own[k], ptrs[k]);
                let rows = b as usize * BLOCK_ROWS..access.index.len().min((b as usize + 1) * BLOCK_ROWS);
                let block = &mut block[..rows.len()];
                weights(a as usize, rows.clone(), block);
                for ((&w, &j), u) in block.iter().zip(&access.index[rows.clone()]).zip(rows) {
                    if w.is_zero() {
                        continue;
                    }
                    if j == NO_INDEX {
                        chunks.indices(access.words[u], &mut |j| {
                            if let Some(j) = chunks.shifted(j, shift) {
                                push(k, j, w);
                            }
                        });
                        continue;
                    }
                    let j = j as usize;
                    // A shift past the window drops the add.
                    if (j & (window - 1)) + shift >= window {
                        continue;
                    }
                    let j = j + shift;
                    if j.wrapping_sub(own.start) < own.len() {
                        // SAFETY: `j` is in this task's range, whose limbs it zeroed above.
                        let cell = unsafe { std::slice::from_raw_parts_mut(ptr.0.add(3 * j).cast::<u64>(), 3) };
                        for (c, limb) in cell.iter_mut().zip(w.to_limbs()) {
                            *c ^= limb;
                        }
                        top[k] = top[k].max(j + 1);
                    } else {
                        push(k, j, w);
                    }
                }
            }
            (foreign, top)
        });
        let alone = parallel::num_threads() == 1;
        let arrays: [Scatter; K] = std::array::from_fn(|k| {
            let len = lens[k];
            let touched: Vec<AtomicBool> = (0..len.div_ceil(1 << TOUCH_BITS))
                .map(|_| AtomicBool::new(false))
                .collect();
            if let Some(top) = parts.iter().map(|(_, top)| top[k]).max().filter(|&top| top > 0) {
                touched[(top - 1) >> TOUCH_BITS].store(true, Ordering::Relaxed);
            }
            Scatter {
                // SAFETY: the tasks' ranges cover the array, and each task zeroed its own.
                limbs: unsafe { primitives::assume_init_vec(std::mem::take(&mut limbs[k])) },
                overflow: AtomicBool::new(false),
                alone,
                touched,
            }
        });
        for (k, array) in arrays.iter().enumerate() {
            parallel::for_each(OWNERS, |o| {
                for (foreign, _) in &parts {
                    let f = &foreign[k][o];
                    for (i, &(j, w)) in f.iter().enumerate() {
                        if let Some(&(ahead, _)) = f.get(i + PREFETCH) {
                            array.prefetch(ahead as usize);
                        }
                        array.add_owned(j as usize, w);
                    }
                }
            });
        }
        arrays
    }

    /// Prefetch entry `j` for writing: the scatters' indices land all over the arrays, and a row's target is known
    /// [`PREFETCH`] rows ahead.
    #[inline(always)]
    fn prefetch(&self, j: usize) {
        let Some(cell) = self.limbs.get(3 * j) else {
            return;
        };
        let at = std::ptr::from_ref(cell);
        // SAFETY: a prefetch never faults and writes nothing.
        #[cfg(target_arch = "aarch64")]
        unsafe {
            std::arch::asm!("prfm pstl1keep, [{0}]", in(reg) at, options(nostack, preserves_flags, readonly));
        }
        // SAFETY: as above.
        #[cfg(target_arch = "x86_64")]
        unsafe {
            std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(at.cast());
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        let _ = at;
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.limbs.len() / 3
    }

    /// Add each row's weights at its index, for rows of the `tables` whose indices `ranked` covers, where
    /// `weights(t, rows, out)` writes the weights of rows `rows` of table `t` for `targets[a]` in `out[a]`. Each worker
    /// adds into its own entry per distinct index, plainly, and the workers' entries add into the targets at the end.
    pub fn add_ranked<const K: usize>(
        targets: [&Scatter; K],
        ranked: &Ranked,
        tables: &[&[u32]],
        weights: impl Fn(usize, std::ops::Range<usize>, [&mut [F192]; K]) + Sync,
    ) {
        let tasks: Vec<(usize, usize)> = tables
            .iter()
            .enumerate()
            .flat_map(|(t, at)| (0..at.len().div_ceil(SCATTER_TASK)).map(move |r| (t, r)))
            .collect();
        let parts: Vec<Vec<[F192; K]>> = parallel::map_reduce_with_state(
            tasks.len(),
            || vec![[F192::ZERO; ROW_BLOCK]; K],
            Vec::new,
            |block, acc: &mut Vec<Vec<[F192; K]>>, task| {
                if acc.is_empty() {
                    acc.push(vec![[F192::ZERO; K]; ranked.distinct]);
                }
                let sums = &mut acc[0];
                let (t, r) = tasks[task];
                let at = tables[t];
                let rows = r * SCATTER_TASK..at.len().min((r + 1) * SCATTER_TASK);
                for first in rows.clone().step_by(ROW_BLOCK) {
                    let some = first..rows.end.min(first + ROW_BLOCK);
                    let mut out = block.iter_mut();
                    let out: [&mut [F192]; K] = std::array::from_fn(|_| &mut out.next().unwrap()[..some.len()]);
                    weights(t, some.clone(), out);
                    for u in some {
                        let sum = &mut sums[ranked.rank(at[u])];
                        for (s, b) in sum.iter_mut().zip(&*block) {
                            *s += b[u - first];
                        }
                    }
                }
            },
            |mut a, b| {
                a.extend(b);
                a
            },
        );
        // The workers' entries by index: each block of words of the index set is one task.
        const WORDS: usize = 1 << 8;
        parallel::for_each(ranked.bits.len().div_ceil(WORDS), |block| {
            let words = block * WORDS..ranked.bits.len().min((block + 1) * WORDS);
            let mut d = ranked.before[words.start] as usize;
            for w in words {
                let mut bits = ranked.bits[w];
                while bits != 0 {
                    let j = 64 * w + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    for (k, target) in targets.iter().enumerate() {
                        let sum: F192 = parts.iter().map(|p| p[d][k]).sum();
                        if !sum.is_zero() {
                            target.add_owned(j, sum);
                        }
                    }
                    d += 1;
                }
            }
        });
    }

    /// Whether an index fell past the array.
    pub fn overflowed(&self) -> bool {
        self.overflow.load(Ordering::Relaxed)
    }

    #[inline(always)]
    fn add(&self, j: usize, value: F192) {
        self.add_at(j, value, self.alone);
    }

    /// [`Self::add`] at an entry no other worker adds to meanwhile: no atomic read-modify-write.
    #[inline(always)]
    fn add_owned(&self, j: usize, value: F192) {
        self.add_at(j, value, true);
    }

    /// Add `value` at entry `j`, by a plain read and write if `owned`, else atomically.
    #[inline(always)]
    fn add_at(&self, j: usize, value: F192, owned: bool) {
        let Some(cell) = self.limbs.get(3 * j..3 * j + 3) else {
            self.overflow.store(true, Ordering::Relaxed);
            return;
        };
        // Read first: the flag is written once a block, not once an add.
        let touched = &self.touched[j >> TOUCH_BITS];
        if !touched.load(Ordering::Relaxed) {
            touched.store(true, Ordering::Relaxed);
        }
        for (c, limb) in cell.iter().zip(value.to_limbs()) {
            if owned {
                c.store(c.load(Ordering::Relaxed) ^ limb, Ordering::Relaxed);
            } else if limb != 0 {
                c.fetch_xor(limb, Ordering::Relaxed);
            }
        }
    }

    /// Add each row's weight at the index of its word plus `shift`, where `weights(rows, out)` writes the weights of
    /// `rows` in `out`, dropping an index whose shift leaves its window
    /// ([`Chunks::shifted`]), with `index` the words' indices ([`Chunks::decode_all`]). A word whose chunks are not all
    /// one-hot adds at every index of it ([`Chunks::indices`]), which is what the row side's `Φ_s` of that word sums
    /// to.
    ///
    /// For words that repeat, such as instructions: with several workers, each sums the adds to an
    /// index that rows hit again soon after, holding back up to `SLOTS` indices (`Combine`).
    pub fn add_repeated_words<const SLOTS: usize>(
        &self,
        chunks: &Chunks,
        words: &[u64],
        index: &[u32],
        shift: usize,
        weights: impl Fn(std::ops::Range<usize>, &mut [F192]) + Sync,
    ) {
        self.add_repeated_accesses::<SLOTS>(chunks, &[(words, index, shift)], |_, rows, out| weights(rows, out));
    }

    /// [`Scatter::add_repeated_words`] for several pointers into the same rows in one pass: `accesses[a]` is a pointer's words, their indices and its shift, and each row adds its weight
    /// for access `a` at that access's index, where `weights(a, rows, out)` writes the weights of `rows` in `out`.
    pub fn add_repeated_accesses<const SLOTS: usize>(
        &self,
        chunks: &Chunks,
        accesses: &[(&[u64], &[u32], usize)],
        weights: impl Fn(usize, std::ops::Range<usize>, &mut [F192]) + Sync,
    ) {
        // One worker contends with no one, so it adds each row straight in.
        if self.alone {
            self.add_words_with(chunks, accesses, weights, || Direct(self));
        } else {
            self.add_words_with(chunks, accesses, weights, || Combine::<SLOTS>::new(self));
        }
    }

    fn add_words_with<A: Adder>(
        &self,
        chunks: &Chunks,
        accesses: &[(&[u64], &[u32], usize)],
        weights: impl Fn(usize, std::ops::Range<usize>, &mut [F192]) + Sync,
        adder: impl Fn() -> A + Sync,
    ) {
        let Some(&(first, ..)) = accesses.first() else {
            return;
        };
        let rows = first.len();
        for &(words, index, _) in accesses {
            assert_eq!(words.len(), rows, "a word per row");
            assert_eq!(index.len(), rows, "an index per word");
        }
        parallel::for_each_chunk(rows.div_ceil(SCATTER_TASK), |start, end| {
            let mut adder = adder();
            let rows = start * SCATTER_TASK..rows.min(end * SCATTER_TASK);
            self.add_rows(chunks, accesses, &weights, rows, |j, w| adder.add(j, w));
            adder.flush();
        });
    }

    /// Weigh `rows` a block at a time and pass each nonzero add, its index and weight, to `add`.
    #[inline(always)]
    fn add_rows(
        &self,
        chunks: &Chunks,
        accesses: &[(&[u64], &[u32], usize)],
        weights: &impl Fn(usize, std::ops::Range<usize>, &mut [F192]),
        rows: std::ops::Range<usize>,
        mut add: impl FnMut(usize, F192),
    ) {
        let mut block = [F192::ZERO; ROW_BLOCK];
        for first in rows.clone().step_by(ROW_BLOCK) {
            let some = first..rows.end.min(first + ROW_BLOCK);
            for (a, &(words, index, shift)) in accesses.iter().enumerate() {
                let w = &mut block[..some.len()];
                weights(a, some.clone(), w);
                for (&w, u) in w.iter().zip(some.clone()) {
                    if let Some(&j) = index.get(u + PREFETCH)
                        && j != NO_INDEX
                    {
                        self.prefetch(j as usize + shift);
                    }
                    if w.is_zero() {
                        continue;
                    }
                    let mut add = |j: usize| {
                        if let Some(j) = chunks.shifted(j, shift) {
                            add(j, w);
                        }
                    };
                    match index[u] {
                        NO_INDEX => chunks.indices(words[u], &mut add),
                        j => add(j as usize),
                    }
                }
            }
        }
    }

    /// The entries, without the trailing zeros.
    pub fn into_vec(self) -> Vec<F192> {
        let mut limbs = std::mem::ManuallyDrop::new(self.limbs);
        let (len, cap) = (limbs.len() / 3, limbs.capacity());
        assert_eq!(cap % 3, 0);
        const _: () =
            assert!(align_of::<AtomicU64>() == align_of::<F192>() && 3 * size_of::<AtomicU64>() == size_of::<F192>());
        // SAFETY: `F192` is `repr(C)` over three `u64` limbs in this order, and `AtomicU64` has `u64`'s in-memory
        // representation; the allocation's size and alignment match `cap / 3` of `F192` (asserted above).
        let mut out: Vec<F192> = unsafe { Vec::from_raw_parts(limbs.as_mut_ptr().cast(), len, cap / 3) };
        // The last nonzero entry, each task searching one block from its end, up to the last block an add reached.
        let reached =
            (self.touched.iter().rposition(|t| t.load(Ordering::Relaxed))).map_or(0, |b| (b + 1) << TOUCH_BITS);
        let len = len.min(reached);
        let block = BLOCK;
        let last = parallel::map_reduce(
            len.div_ceil(block),
            || 0,
            |b| {
                let start = b * block;
                let tail: &[u64] = primitives::cast_slice(&out[start..len.min(start + block)]);
                last_nonzero(tail).map_or(0, |limb| start + limb / 3 + 1)
            },
            usize::max,
        );
        out.truncate(last);
        out
    }
}

/// The distinct indices that columns of rows hit, ranked: the rows of a program hit few of its instructions, so a
/// worker can add into a small array of one entry per distinct index and the arrays merge once.
pub struct Ranked {
    /// Bit `j` is set if some row's index is `j`.
    bits: Vec<u64>,
    /// Per word of `bits`, the set bits in the words before it.
    before: Vec<u32>,
    distinct: usize,
}

impl Ranked {
    /// The indices of `columns`, or `None` if a row has no index or one past `len`.
    pub fn new(columns: &[&[u32]], len: usize) -> Option<Self> {
        const TASK: usize = 1 << 14;
        let words = len.div_ceil(64);
        let tasks: Vec<(usize, usize)> = columns
            .iter()
            .enumerate()
            .flat_map(|(c, col)| (0..col.len().div_ceil(TASK)).map(move |t| (c, t)))
            .collect();
        let (bits, ok) = parallel::fold_reduce(
            tasks.len(),
            || (vec![0u64; words], true),
            |(bits, ok), task| {
                let (c, t) = tasks[task];
                let col = &columns[c][t * TASK..columns[c].len().min((t + 1) * TASK)];
                for &j in col {
                    let j = j as usize;
                    *ok &= j < len;
                    // An index past `len` is dropped here, and the caller falls back.
                    if let Some(word) = bits.get_mut(j / 64) {
                        *word |= 1 << (j % 64);
                    }
                }
            },
            |(mut a, ok_a), (b, ok_b)| {
                for (a, b) in a.iter_mut().zip(b) {
                    *a |= b;
                }
                (a, ok_a && ok_b)
            },
        );
        let mut distinct = 0;
        let before = bits
            .iter()
            .map(|w| {
                let before = distinct;
                distinct += w.count_ones() as usize;
                before as u32
            })
            .collect();
        ok.then_some(Self { bits, before, distinct })
    }

    /// The rank of index `j` among the distinct ones.
    #[inline(always)]
    fn rank(&self, j: u32) -> usize {
        let (word, bit) = (j as usize / 64, j % 64);
        self.before[word] as usize + (self.bits[word] & ((1u64 << bit) - 1)).count_ones() as usize
    }
}

/// Where a worker of [`Scatter::add_words_with`] sends its adds.
trait Adder {
    fn add(&mut self, j: usize, value: F192);
    fn flush(self);
}

/// Each add straight into the [`Scatter`].
struct Direct<'a>(&'a Scatter);

impl Adder for Direct<'_> {
    #[inline(always)]
    fn add(&mut self, j: usize, value: F192) {
        self.0.add(j, value);
    }

    fn flush(self) {}
}

/// The adds of one worker into a [`Scatter`], with the latest index at each of `N` slots (by its low bits) held
/// back and summed: an index that rows hit again soon after, such as a loop's instruction, takes one atomic add per run of hits instead of one per row, and the workers no longer contend
/// for its cache line.
struct Combine<'a, const N: usize> {
    scatter: &'a Scatter,
    keys: Box<[u32; N]>,
    values: Box<[F192; N]>,
}

impl<'a, const N: usize> Combine<'a, N> {
    fn new(scatter: &'a Scatter) -> Self {
        Self {
            scatter,
            keys: vec![u32::MAX; N].into_boxed_slice().try_into().unwrap(),
            values: vec![F192::ZERO; N].into_boxed_slice().try_into().unwrap(),
        }
    }
}

impl<const N: usize> Adder for Combine<'_, N> {
    #[inline(always)]
    fn add(&mut self, j: usize, value: F192) {
        let slot = j % N;
        let key = u32::try_from(j).expect("an index below 2^32");
        if self.keys[slot] == key {
            self.values[slot] += value;
            return;
        }
        if self.keys[slot] != u32::MAX {
            self.scatter.add(self.keys[slot] as usize, self.values[slot]);
        }
        self.keys[slot] = key;
        self.values[slot] = value;
    }

    /// Add what is held back.
    fn flush(self) {
        for (&key, &value) in self.keys.iter().zip(self.values.iter()) {
            if key != u32::MAX {
                self.scatter.add(key as usize, value);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::pointer::{ChunkEq, Shifts, eval_chunk};
    use super::*;
    use crate::test_rng::Rng;
    use primitives::field::F64;
    use primitives::multilinear::{eq_table, poly_eval};

    fn mle(a: &[F192], point: &[F192]) -> F192 {
        eq_table(point).iter().zip(a).map(|(&e, &v)| e * v).sum()
    }

    #[test]
    fn a_scatter_flags_an_index_past_its_length() {
        let chunks = Chunks::new(9);
        let words: Vec<u64> = [3, 7, 2].iter().map(|&s| chunks.encode(s)).collect();
        let fits = Scatter::new(8);
        let index = chunks.decode_all(&words);
        fits.add_repeated_words::<1>(&chunks, &words, &index, 0, |_, out| out.fill(F192::ONE));
        assert!(!fits.overflowed());
        let short = Scatter::new(7);
        short.add_repeated_words::<1>(&chunks, &words, &index, 0, |_, out| out.fill(F192::ONE));
        assert!(short.overflowed());
        assert_eq!(short.into_vec(), [0, 0, 1, 1].map(|b| F192::new(b, 0, 0)));
    }

    #[test]
    fn index_side_matches_the_naive_sum_and_end() {
        let mut rng = Rng::new(0x1d5);
        let n = 9;
        let lens = [512usize, 300, 1, 0, 37, 512, 2, 257];
        let arrays: Vec<Vec<F192>> = lens.iter().map(|&l| rng.ext_vec(l)).collect();
        let terms = [
            Term::Product {
                coef: rng.ext(),
                a: 0,
                b: 1,
            },
            Term::Product {
                coef: rng.ext(),
                a: 2,
                b: 1,
            },
            Term::Product {
                coef: rng.ext(),
                a: 3,
                b: 0,
            },
            Term::Product {
                coef: rng.ext(),
                a: 4,
                b: 5,
            },
            Term::Product {
                coef: rng.ext(),
                a: 6,
                b: 7,
            },
            Term::Product {
                coef: rng.ext(),
                a: 7,
                b: 7,
            },
            Term::Single { coef: rng.ext(), a: 2 },
            Term::Single { coef: rng.ext(), a: 7 },
        ];
        let value = |values: &dyn Fn(usize) -> F192| -> F192 {
            terms
                .iter()
                .map(|&t| match t {
                    Term::Product { coef, a, b } => coef * values(a) * values(b),
                    Term::Single { coef, a } => coef * values(a),
                })
                .sum()
        };
        let mut claim: F192 = (0..1 << n).map(|j| value(&|a| at(&arrays[a], j))).sum();
        let end = prove(
            n,
            arrays.iter().cloned().map(Array::from).collect(),
            &terms,
            &mut |poly| {
                assert_eq!(poly.len(), 3);
                assert_eq!(claim, poly[1] + poly[2], "a round's sum");
                let x = rng.ext();
                claim = poly_eval(poly, x);
                x
            },
        );
        assert_eq!(claim, end.claim);
        for (a, &v) in arrays.iter().zip(&end.values) {
            assert_eq!(mle(a, &end.point), v);
        }
        assert_eq!(end.claim, value(&|a| end.values[a]));
    }

    /// The ranged scatter adds what the repeated scatter adds, into several arrays and from several accesses, whatever
    /// the indices: sorted, rising, random, past the arrays or not one-hot.
    #[test]
    fn a_ranged_scatter_adds_each_row_once() {
        let mut rng = Rng::new(0x10c);
        let chunks = Chunks::new(17);
        let top = 1usize << chunks.width;
        let rows = 20_000;
        let words: Vec<Vec<u64>> = (0..4)
            .map(|a| {
                let mut sigmas: Vec<usize> = (0..rows)
                    .map(|u| match (a, u % 7) {
                        (_, 0) => rng.next_u64() as usize % top,
                        (2, _) => rng.next_u64() as usize % 40,
                        _ => (5 * u + rng.next_u64() as usize % 50) % top,
                    })
                    .collect();
                if a == 3 {
                    sigmas.sort_unstable();
                }
                (sigmas.iter().enumerate())
                    .map(|(u, &sigma)| {
                        let word = chunks.encode(sigma);
                        if u % 101 == 0 {
                            word | rng.next_u64() & rng.next_u64()
                        } else {
                            word
                        }
                    })
                    .collect()
            })
            .collect();
        let index: Vec<Vec<u32>> = words.iter().map(|w| chunks.decode_all(w)).collect();
        let weights: Vec<Vec<F192>> = (0..4)
            .map(|_| {
                (0..rows)
                    .map(|u| if u % 13 == 0 { F192::ZERO } else { rng.ext() })
                    .collect()
            })
            .collect();
        let (targets, shifts) = ([0, 1, 0, 1], [0, 1, 5, 0]);
        let accesses: Vec<Access> = (0..4)
            .map(|a| Access {
                target: targets[a],
                words: &words[a],
                index: &index[a],
                shift: shifts[a],
            })
            .collect();
        let weigh = |a: usize, rows: std::ops::Range<usize>, out: &mut [F192]| out.copy_from_slice(&weights[a][rows]);
        for len in [top, 50_000, 3 * RANGE + 5] {
            let ranged = Scatter::ranged([len, len], &chunks, &accesses, weigh);
            for (k, ranged) in ranged.into_iter().enumerate() {
                let repeated = Scatter::new(len);
                let of: Vec<(&[u64], &[u32], usize)> = (0..4)
                    .filter(|&a| targets[a] == k)
                    .map(|a| (&words[a][..], &index[a][..], shifts[a]))
                    .collect();
                let picked: Vec<usize> = (0..4).filter(|&a| targets[a] == k).collect();
                repeated.add_repeated_accesses::<4>(&chunks, &of, |a, rows, out| weigh(picked[a], rows, out));
                assert_eq!(ranged.overflowed(), repeated.overflowed());
                assert_eq!(ranged.into_vec(), repeated.into_vec(), "length {len}");
            }
        }
    }

    #[test]
    fn the_last_nonzero_word_is_found_at_every_length() {
        for len in [0usize, 1, 31, 32, 33, 64, 100] {
            assert_eq!(last_nonzero(&vec![0; len]), None);
            for at in 0..len {
                let mut words = vec![0u64; len];
                words[at] = 1;
                assert_eq!(last_nonzero(&words), Some(at), "length {len}");
                words[at / 2] = 7;
                assert_eq!(last_nonzero(&words), Some(at), "length {len}");
            }
        }
    }

    /// Adding by rank adds what the repeated scatter adds, into several targets and from several tables, and a row
    /// with no index or one past the length is refused.
    #[test]
    fn a_ranked_scatter_adds_each_row_once() {
        let mut rng = Rng::new(0x4a1);
        let chunks = Chunks::new(16);
        let len = 3000;
        let rows = [10_000usize, 300, 0, 5_000];
        let words: Vec<Vec<u64>> = rows
            .iter()
            .map(|&rows| {
                (0..rows)
                    .map(|u| {
                        chunks.encode(if u % 3 == 0 {
                            u % 7
                        } else {
                            rng.next_u64() as usize % len
                        })
                    })
                    .collect()
            })
            .collect();
        let index: Vec<Vec<u32>> = words.iter().map(|w| chunks.decode_all(w)).collect();
        let weights: Vec<[Vec<F192>; 2]> = rows
            .iter()
            .map(|&rows| [0, 1].map(|_| (0..rows).map(|_| rng.ext()).collect()))
            .collect();
        let at: Vec<&[u32]> = index.iter().map(|i| &i[..]).collect();
        let ranked = Ranked::new(&at, len).expect("every index is in range");
        let ranked_arrays = [Scatter::new(len), Scatter::new(len)];
        Scatter::add_ranked(ranked_arrays.each_ref(), &ranked, &at, |t, rows, [a, b]| {
            a.copy_from_slice(&weights[t][0][rows.clone()]);
            b.copy_from_slice(&weights[t][1][rows]);
        });
        let repeated = [Scatter::new(len), Scatter::new(len)];
        for t in 0..rows.len() {
            for a in 0..2 {
                repeated[a].add_repeated_words::<4>(&chunks, &words[t], &index[t], 0, |rows, out| {
                    out.copy_from_slice(&weights[t][a][rows])
                });
            }
        }
        let [(ra, rb), (pa, pb)] = [ranked_arrays, repeated].map(|[a, b]| (a.into_vec(), b.into_vec()));
        assert_eq!(ra, pa);
        assert_eq!(rb, pb);
        assert!(Ranked::new(&at, len - 1).is_none() || index.iter().flatten().all(|&j| (j as usize) < len - 1));
        assert!(Ranked::new(&[&[NO_INDEX]], len).is_none());
    }

    /// A scattered array at a point is the sum of its rows' `Φ_s` there, for any words: a read past its window drops
    /// on both sides.
    #[test]
    fn scatter_is_the_row_side_pointer() {
        let mut rng = Rng::new(0x5ca);
        for width in [3usize, 7, 10, 13] {
            let chunks = Chunks::new(width);
            let top = 1usize << width;
            let words: Vec<u64> = (0..300)
                .map(|u| {
                    let sigma = if u % 10 == 0 {
                        top - 1
                    } else {
                        rng.next_u64() as usize % top
                    };
                    let word = chunks.encode(sigma);
                    match u % 9 {
                        0 => word ^ 1 << (rng.next_u32() % 64),
                        1 => word | rng.next_u64() & rng.next_u64(),
                        _ => word,
                    }
                })
                .collect();
            let weights: Vec<F192> = (0..words.len())
                .map(|u| if u % 13 == 0 { F192::ZERO } else { rng.ext() })
                .collect();
            let r = rng.ext_vec(width);
            let eq = ChunkEq::at(&chunks, &r);
            let shifts = Shifts::new(&eq, 12);
            let index = chunks.decode_all(&words);
            for shift in [0, 1, 5, 12] {
                let scatter = Scatter::new(top);
                scatter.add_repeated_words::<1>(&chunks, &words, &index, shift, |rows, out| {
                    out.copy_from_slice(&weights[rows])
                });
                let array = scatter.into_vec();
                let rows: F192 = words
                    .iter()
                    .zip(&weights)
                    .map(|(&w, &weight)| {
                        let rest: F192 = (1..chunks.d()).map(|i| eq.eval(&chunks, w, i)).product();
                        weight * eval_chunk(&chunks, &shifts.tables[shift], w, 0) * rest
                    })
                    .sum();
                assert_eq!(mle(&array, &r), rows, "width {width}, shift {shift}");
            }
        }
    }

    /// The eq product of a pair range split into pieces at any pair, each piece read through a view from its own even
    /// offset as a task sees it, sums to the product over the whole range, for the shifted and the plain eq: the run
    /// that reaches the next one carries its cross term at every cut.
    #[test]
    fn an_eq_product_split_anywhere_is_the_whole_sum() {
        let mut rng = Rng::new(77);
        for (n, shifted) in [2usize, 3, 6, 10, 11].into_iter().flat_map(|n| [(n, true), (n, false)]) {
            let size = 1usize << n;
            let b = if shifted { rng.ext() } else { F192::ZERO };
            let shift = ShiftEq::new(rng.ext(), b, rng.ext_vec(n));
            let tail = Tail::Eq(shift.clone());
            let other: Vec<F192> = (0..size).map(|_| rng.ext()).collect();
            let mut whole = [F192::ZERO; 3];
            for k in 0..size / 2 {
                let (s0, s1, o0, o1) = (tail.at(2 * k), tail.at(2 * k + 1), other[2 * k], other[2 * k + 1]);
                whole[0] += s0 * o0;
                whole[1] += s1 * o1;
                whole[2] += (s0 + s1) * (o0 + o1);
            }
            for trial in 0..50 {
                let mut cuts: Vec<usize> = (0..trial % 6)
                    .map(|_| rng.next_u64() as usize % (size / 2 + 1))
                    .collect();
                cuts.extend([0, size / 2]);
                cuts.sort_unstable();
                let mut acc = [F192Unreduced::ZERO; 3];
                for piece in cuts.windows(2) {
                    let (lo, hi) = (piece[0], piece[1]);
                    // A view from the array's start or from the piece's first pair.
                    let base = if trial % 2 == 0 { 0 } else { lo };
                    let view = View {
                        head: &other[2 * base..],
                        offset: 2 * base,
                        len: size - 2 * base,
                        tail: &Tail::Zero,
                    };
                    add_eq_product(&mut acc, &shift, view, lo - base..hi - base);
                }
                assert_eq!(acc.map(F192Unreduced::reduce), whole, "n {n}, b {b:?}, cuts {cuts:?}");
            }
        }
    }

    /// At every size from one variable up, an eq tail with `a = 0, b = 1` holds `eq(j + 1)`, and arrays with zero,
    /// shifted eq, plain eq and powers tails, stored up to any length or read from another's second entry, prove as
    /// the arrays they stand for. At 15 variables a round's fold spans several tasks.
    #[test]
    fn tails_prove_as_their_stored_arrays_at_every_size() {
        for n in [1usize, 2, 3, 4, 5, 6, 7, 8, 11, 15] {
            let mut rng = Rng::new(0x7a1 + n as u64);
            let size = 1usize << n;
            let (c, zeta) = (rng.ext(), rng.ext_vec(n));
            let tails = [
                Tail::Zero,
                Tail::Eq(ShiftEq::new(c, rng.ext(), zeta.clone())),
                Tail::Eq(ShiftEq::new(F192::ZERO, F192::ONE, zeta.clone())),
                Tail::Eq(ShiftEq::new(c, F192::ZERO, zeta.clone())),
                Tail::Powers {
                    c,
                    ratio: F64::G.pow(5),
                },
                Tail::Stepped {
                    c,
                    ratio: F64::G.pow(3),
                    d: rng.ext(),
                    end: size / 3 + 1,
                    edge: rng.ext(),
                },
                Tail::Stepped {
                    c,
                    ratio: F64::G.pow(3),
                    d: rng.ext(),
                    end: size / 3 + 2,
                    edge: F192::ZERO,
                },
                // One nonzero entry at the step's edge and zero elsewhere.
                Tail::Stepped {
                    c: F192::ZERO,
                    ratio: F64::G,
                    d: F192::ZERO,
                    end: size / 3 + 1,
                    edge: rng.ext(),
                },
            ];
            let eq = eq_table(&zeta);
            for j in 0..size {
                assert_eq!(
                    tails[2].at(j),
                    eq.get(j + 1).copied().unwrap_or(F192::ZERO),
                    "n {n}, j {j}"
                );
            }
            let lens = [
                (0, size),
                (0, size / 2 + 1),
                (0, 3),
                (1, 0),
                (2, 0),
                (1, 5),
                (3, 0),
                (0, size - 1),
                (0, 1),
                (4, 0),
                (4, 3),
                (5, 0),
                (5, size / 3),
                (6, 0),
                (6, size / 3 + 3),
                (7, size / 3 + 1),
                (7, 0),
                (7, size / 3),
            ];
            let mut heads: Vec<Array> = lens
                .iter()
                .map(|&(t, len)| {
                    let tail = &tails[t];
                    let head: Vec<F192> = (0..len.min(size))
                        .map(|j| if t == 0 || j % 7 == 3 { rng.ext() } else { tail.at(j) })
                        .collect();
                    Array::new(head, tail.clone())
                })
                .collect();
            // Array 0 from its second entry, then one entry at the step's edge.
            let edge = Tail::Stepped {
                c: F192::ZERO,
                ratio: F64::G,
                d: F192::ZERO,
                end: size - 1,
                edge: rng.ext(),
            };
            heads.push(Array::next(0, size - 1, edge));
            let full: Vec<Vec<F192>> = (0..heads.len())
                .map(|a| match heads[a].tail {
                    Tail::Zero => (0..heads[a].head_len()).map(|j| value(&heads, a, j)).collect(),
                    _ => (0..size).map(|j| value(&heads, a, j)).collect(),
                })
                .collect();
            let terms = [
                (3, 0),
                (4, 0),
                (1, 4),
                (4, 1),
                (5, 2),
                (4, 7),
                (8, 3),
                (4, 6),
                (3, 8),
                (4, 4),
                (9, 4),
                (10, 1),
                (11, 4),
                (12, 3),
                (13, 4),
                (14, 3),
                (15, 4),
                (16, 3),
                (17, 15),
                (18, 4),
                (18, 11),
                // All powers tail against stored entries.
                (9, 0),
                (11, 1),
                (13, 7),
                (16, 0),
            ]
            .map(|(a, b)| Term::Product { coef: rng.ext(), a, b })
            .into_iter()
            .chain([Term::Single { coef: rng.ext(), a: 4 }])
            .collect::<Vec<_>>();
            let run = |arrays: Vec<Array>| {
                let (mut rng, mut polys) = (Rng::new(0x7a2), Vec::new());
                let end = prove(n, arrays, &terms, &mut |poly| {
                    polys.push(poly.to_vec());
                    rng.ext()
                });
                (polys, end.values, end.claim)
            };
            let stored = run(full.into_iter().map(Array::from).collect());
            // The same arrays, their stored entries computed a range at a time.
            let lazy = (heads.iter().enumerate())
                .map(|(i, a)| {
                    let held: Vec<F192> = (0..a.head_len()).map(|j| value(&heads, i, j)).collect();
                    let fill: Fill = Box::new(move |start, out| {
                        for (o, &v) in out.iter_mut().zip(&held[start..]) {
                            o.write(v);
                        }
                    });
                    Array::lazy(a.head_len(), fill, a.tail.clone())
                })
                .collect();
            assert_eq!(run(lazy), stored, "lazy, n {n}");
            assert_eq!(run(heads), stored, "n {n}");
        }
    }
}
