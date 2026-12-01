//! Polynomials of degree at most two in a table's columns, with coefficients in `K`.
//!
//! Every constraint, bus coordinate and gate of a circuit is one.
//! The field has characteristic two, so subtraction is addition.
//! Terms are kept merged and sorted, so two equal polynomials are equal values.

use std::ops::{Add, AddAssign, Mul};

use crate::field::{E, K, ZERO};

/// A monomial of degree at most two: the constant `1`, a column, or the product of two columns (`a <= b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Monomial {
    One,
    Linear(usize),
    Quadratic(usize, usize),
}

impl Monomial {
    /// Zero, one or two.
    pub fn degree(self) -> usize {
        match self {
            Self::One => 0,
            Self::Linear(_) => 1,
            Self::Quadratic(..) => 2,
        }
    }

    /// The product of two monomials, `None` past degree two.
    fn times(self, other: Self) -> Option<Self> {
        use Monomial::*;
        Some(match (self, other) {
            (One, m) | (m, One) => m,
            (Linear(a), Linear(b)) => Quadratic(a.min(b), a.max(b)),
            _ => return None,
        })
    }

    /// The columns it reads.
    pub fn columns(self) -> impl Iterator<Item = usize> {
        let (a, b) = match self {
            Self::One => (None, None),
            Self::Linear(a) => (Some(a), None),
            Self::Quadratic(a, b) => (Some(a), Some(b)),
        };
        a.into_iter().chain(b)
    }
}

/// `sum_i c_i * m_i`, degree at most two, its terms sorted by monomial with no zero coefficient.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Expr {
    terms: Vec<(Monomial, K)>,
}

impl Expr {
    /// The zero polynomial.
    pub fn zero() -> Self {
        Self::default()
    }

    /// A constant.
    pub fn constant(value: K) -> Self {
        Self::from_terms([(Monomial::One, value)])
    }

    /// The constant one.
    pub fn one() -> Self {
        Self::constant(K(1))
    }

    /// Column `index` of the table.
    pub fn col(index: usize) -> Self {
        Self::from_terms([(Monomial::Linear(index), K(1))])
    }

    /// The terms, merged and sorted.
    pub fn from_terms(terms: impl IntoIterator<Item = (Monomial, K)>) -> Self {
        let mut terms: Vec<(Monomial, K)> = terms.into_iter().collect();
        terms.sort_unstable_by_key(|&(m, _)| m);
        let mut merged: Vec<(Monomial, K)> = Vec::with_capacity(terms.len());
        for (m, c) in terms {
            match merged.last_mut() {
                Some((last, sum)) if *last == m => *sum = *sum + c,
                _ => merged.push((m, c)),
            }
        }
        merged.retain(|&(_, c)| c != K(0));
        Self { terms: merged }
    }

    /// The terms, merged and sorted.
    pub fn terms(&self) -> &[(Monomial, K)] {
        &self.terms
    }

    /// Whether it is the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Its highest monomial degree, zero for a constant.
    pub fn degree(&self) -> usize {
        self.terms.iter().map(|&(m, _)| m.degree()).max().unwrap_or(0)
    }

    /// The columns it reads, each once, in order.
    pub fn columns(&self) -> Vec<usize> {
        let mut columns: Vec<usize> = self.terms.iter().flat_map(|&(m, _)| m.columns()).collect();
        columns.sort_unstable();
        columns.dedup();
        columns
    }

    /// The value at a row whose columns are `column(i)`.
    pub fn eval(&self, column: impl Fn(usize) -> E) -> E {
        self.terms.iter().fold(ZERO, |acc, &(m, c)| {
            acc + match m {
                Monomial::One => E::from(c),
                Monomial::Linear(a) => column(a) * c,
                Monomial::Quadratic(a, b) => column(a) * column(b) * c,
            }
        })
    }

    /// The value at a row of `K` values.
    pub fn eval_k(&self, column: impl Fn(usize) -> K) -> K {
        self.terms.iter().fold(K(0), |acc, &(m, c)| {
            acc + match m {
                Monomial::One => c,
                Monomial::Linear(a) => column(a) * c,
                Monomial::Quadratic(a, b) => column(a) * column(b) * c,
            }
        })
    }

    /// The polynomial with every column index mapped by `f`.
    pub fn map_columns(&self, f: impl Fn(usize) -> usize) -> Self {
        Self::from_terms(self.terms.iter().map(|&(m, c)| {
            let m = match m {
                Monomial::One => Monomial::One,
                Monomial::Linear(a) => Monomial::Linear(f(a)),
                Monomial::Quadratic(a, b) => {
                    let (a, b) = (f(a), f(b));
                    Monomial::Quadratic(a.min(b), a.max(b))
                }
            };
            (m, c)
        }))
    }
}

impl From<K> for Expr {
    fn from(value: K) -> Self {
        Self::constant(value)
    }
}

impl Add for Expr {
    type Output = Expr;
    fn add(self, other: Expr) -> Expr {
        Expr::from_terms(self.terms.into_iter().chain(other.terms))
    }
}

impl Add<&Expr> for &Expr {
    type Output = Expr;
    fn add(self, other: &Expr) -> Expr {
        Expr::from_terms(self.terms.iter().chain(&other.terms).copied())
    }
}

impl Add<K> for Expr {
    type Output = Expr;
    fn add(self, other: K) -> Expr {
        self + Expr::constant(other)
    }
}

impl AddAssign for Expr {
    fn add_assign(&mut self, other: Expr) {
        *self = std::mem::take(self) + other;
    }
}

impl Mul<K> for Expr {
    type Output = Expr;
    fn mul(self, scale: K) -> Expr {
        Expr::from_terms(self.terms.into_iter().map(|(m, c)| (m, c * scale)))
    }
}

impl Mul<K> for &Expr {
    type Output = Expr;
    fn mul(self, scale: K) -> Expr {
        self.clone() * scale
    }
}

/// The product of two polynomials.
///
/// # Panics
///
/// If it has degree above two: every polynomial of a circuit is of degree at most two.
impl Mul for &Expr {
    type Output = Expr;
    fn mul(self, other: &Expr) -> Expr {
        Expr::from_terms(self.terms.iter().flat_map(|&(m, c)| {
            other.terms.iter().map(move |&(n, d)| {
                let product = m.times(n).expect("a circuit's polynomials have degree at most two");
                (product, c * d)
            })
        }))
    }
}

impl Mul for Expr {
    type Output = Expr;
    fn mul(self, other: Expr) -> Expr {
        &self * &other
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terms_merge_and_cancel() {
        let x = Expr::col(3);
        let y = Expr::col(1);
        assert!((x.clone() + x.clone()).is_zero(), "characteristic two");
        let p = (x.clone() + Expr::one()) * (y.clone() + Expr::constant(K(5)));
        assert_eq!(p.degree(), 2);
        assert_eq!(p.terms()[0], (Monomial::One, K(5)));
        assert_eq!(p.columns(), vec![1, 3]);
        let at = |i: usize| E::from(K([0, 7, 0, 9][i]));
        let direct = (E::from(K(9)) + E::from(K(1))) * (E::from(K(7)) + E::from(K(5)));
        assert_eq!(p.eval(at), direct);
    }

    #[test]
    #[should_panic(expected = "degree at most two")]
    fn degree_three_is_refused() {
        let x = Expr::col(0);
        let _ = &(&x * &x) * &x;
    }
}
