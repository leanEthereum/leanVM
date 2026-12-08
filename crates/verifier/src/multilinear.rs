//! Multilinear and stacking helpers.

use crate::field::{E, K, Scaled};
use crate::{VerifierError, require};

/// `eq(i, point)` for every index `i`, LSB-first, at one product per entry: `v * (1 + r) = v + v * r`.
pub fn eq_kernel(point: &[E]) -> Vec<E> {
    let mut out = vec![E::ZERO; 1 << point.len()];
    out[0] = E::ONE;
    for (k, &r) in point.iter().enumerate() {
        let (low, high) = out[..2 << k].split_at_mut(1 << k);
        let scale = Scaler::new(r, low.len());
        for (v, h) in low.iter_mut().zip(high) {
            *h = scale.mul(*v);
            *v += *h;
        }
    }
    out
}

/// Multiplication by `r`, through [`Scaled`] once it multiplies enough values to repay the table.
enum Scaler {
    Table(Scaled),
    Plain(E),
}

impl Scaler {
    fn new(r: E, uses: usize) -> Self {
        if uses >= 256 {
            Self::Table(Scaled::new(r))
        } else {
            Self::Plain(r)
        }
    }

    #[inline]
    fn mul(&self, value: E) -> E {
        match self {
            Self::Table(table) => table.mul(value),
            Self::Plain(r) => value * *r,
        }
    }
}

pub fn multilinear_eval<T: Copy + Into<E>>(mle: &[T], point: &[E]) -> Result<E, VerifierError> {
    require(
        point.len() < 64 && mle.len() == 1 << point.len(),
        VerifierError::MultilinearSize,
    )?;
    let mut cur: Vec<E> = mle.iter().map(|&value| value.into()).collect();
    for &r in point {
        let scale = Scaler::new(r, cur.len() / 2);
        for i in 0..cur.len() / 2 {
            cur[i] = cur[2 * i] + scale.mul(cur[2 * i] + cur[2 * i + 1]);
        }
        cur.truncate(cur.len() / 2);
    }
    Ok(cur[0])
}

pub const fn log2_ceil(value: u64) -> usize {
    (64 - value.saturating_sub(1).leading_zeros()) as usize
}

pub fn log2_strict(value: u64) -> Result<usize, VerifierError> {
    require(value.is_power_of_two(), VerifierError::NotPowerOfTwo)?;
    Ok(value.trailing_zeros() as usize)
}

pub fn eq_eval(left: &[E], right: &[E]) -> E {
    assert_eq!(left.len(), right.len());
    let mut result = E::ONE;
    for (&x, &y) in left.iter().zip(right) {
        result *= E::ONE + x + y;
    }
    result
}

pub fn dot(left: &[E], right: &[E]) -> E {
    assert_eq!(left.len(), right.len());
    let mut result = E::ZERO;
    for (&x, &y) in left.iter().zip(right) {
        result += x * y;
    }
    result
}

/// `pad_n(point)`, the multilinear extension of `[z >= n]`, `n <= 2^len(point)` (lemma lem:suffix).
pub fn padding_weight(point: &[E], n: u64) -> E {
    let bit = |k: usize| E::new(n >> k & 1, 0);
    let low = point.iter().enumerate().fold(E::ONE, |pad, (k, &r)| {
        (E::ONE + bit(k)) * r + (E::ONE + bit(k) + r) * pad
    });
    (E::ONE + bit(point.len())) * low
}

/// The multilinear of the `RANGE16` words at `point`: row `v` holds the word whose bit `k` is bit `k` of `v`, linear in
/// the row's bits.
pub fn range_mle(point: &[E]) -> E {
    point.iter().enumerate().map(|(k, &z)| z * K(1 << k)).sum()
}

/// MLE of `[1, g, g^2, ...]` at an LSB-first point.
pub fn index_mle(point: &[E]) -> E {
    let mut result = E::ONE;
    let mut generator_power = E::GEN;
    for &challenge in point {
        result *= E::ONE + challenge * (E::ONE + generator_power);
        generator_power = generator_power.square();
    }
    result
}

/// The successor multilinear at `(x, t)`, both LSB-first: 1 on the cube when `t = x + 1`, 0 elsewhere, `x + 1` wrapping
/// to nothing. `x + 1 = t` when, for some `k`, `x`'s bits below `k` are 1 and `t`'s 0, `x_k = 0`, `t_k = 1`, and they agree above.
pub fn next_eval(x: &[E], t: &[E]) -> E {
    assert_eq!(x.len(), t.len());
    let mut above = vec![E::ONE; x.len() + 1];
    for k in (0..x.len()).rev() {
        above[k] = above[k + 1] * (x[k] * t[k] + (E::ONE + x[k]) * (E::ONE + t[k]));
    }
    let mut below = E::ONE;
    let mut sum = E::ZERO;
    for k in 0..x.len() {
        sum += below * (E::ONE + x[k]) * t[k] * above[k + 1];
        below *= x[k] * (E::ONE + t[k]);
    }
    sum
}

/// A polynomial at `point`, by Horner over its coefficients, constant first.
pub fn poly_eval(coefficients: &[E], point: E) -> E {
    coefficients.iter().rev().fold(E::ZERO, |acc, &c| acc * point + c)
}

/// Where something sits in the stacked cube: a claim's point fills the low `variables` coordinates, the bits of `index` fixing the rest.
#[derive(Clone, Copy, Debug)]
pub struct Placement {
    pub variables: usize,
    pub index: u64,
}

impl Placement {
    pub fn stack_point(&self, point: &[E], stack_log: usize) -> Vec<E> {
        let above = selector_point(self.index >> self.variables, stack_log - self.variables);
        [point, &above].concat()
    }

    /// eq weight of the coordinates above the window.
    pub fn eq_above(&self, point: &[E]) -> E {
        let bits = selector_point(self.index >> self.variables, point.len() - self.variables);
        eq_eval(&bits, &point[self.variables..])
    }
}

/// Blocks of `2^size` laid end to end, largest first, ties by index: their offsets, and the total's `log2`, rounded up.
pub fn stack_offsets(sizes: &[usize]) -> (Vec<u64>, usize) {
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_by_key(|&index| (std::cmp::Reverse(sizes[index]), index));
    let mut offsets = vec![0; sizes.len()];
    let mut total = 0;
    for index in order {
        offsets[index] = total;
        total += 1 << sizes[index];
    }
    (offsets, log2_ceil(total))
}

fn selector_point(selector: u64, length: usize) -> Vec<E> {
    (0..length).map(|bit| E::new(selector >> bit & 1, 0)).collect()
}
