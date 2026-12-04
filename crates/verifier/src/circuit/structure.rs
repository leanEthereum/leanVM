//! Structure columns: public columns that are functions of the row index alone, never committed.
//!
//! A structure column is a short sum of separable terms.
//! A separable term is `c * prod_k f_k(z_k)`, where `z_k` is bit `k` of the row index and `f_k` takes the value
//! `a_k` at 0 and `b_k` at 1.
//! Its multilinear extension at `r` is `c * prod_k ((1 + r_k) a_k + r_k b_k)`, so the verifier evaluates it in
//! `O(terms * log height)` field operations.
//!
//! The family holds `g^(l(z))` for every affine `l` of the row bits (an identifier, its successor, a position inside a
//! block, a group's index), every indicator of a fixed pattern of bits, and their short sums: a value per class of
//! row, as a per-class constant times the class's indicator.
//!
//! A column that follows no such formula, a recursion circuit's wiring for one, is *registered*: its values on the
//! active rows are part of the circuit, zero on the padding rows, and the verifier evaluates its extension from them
//! in time linear in the rows, as leanVM's verifier evaluates its bytecode's.

use std::sync::Arc;

use crate::field::{E, K, ONE, ZERO};
use crate::multilinear::eq_kernel;

/// `c * prod_k f_k(z_k)`, `factors[k] = (f_k(0), f_k(1))`, with `f_k = 1` past the factors given.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Separable {
    /// The constant `c`.
    pub coeff: K,
    /// `(f_k(0), f_k(1))` for each low bit `k`.
    pub factors: Vec<(K, K)>,
}

impl Separable {
    /// Its value at row `z`.
    pub fn at(&self, z: u64) -> K {
        self.factors.iter().enumerate().fold(self.coeff, |acc, (k, &(a, b))| {
            acc * if z >> k & 1 == 0 { a } else { b }
        })
    }

    /// The pointwise product of two separable terms.
    pub fn times(&self, other: &Separable) -> Separable {
        let n = self.factors.len().max(other.factors.len());
        let factor = |s: &Separable, k: usize| s.factors.get(k).copied().unwrap_or((K(1), K(1)));
        Separable {
            coeff: self.coeff * other.coeff,
            factors: (0..n)
                .map(|k| {
                    let ((a, b), (c, d)) = (factor(self, k), factor(other, k));
                    (a * c, b * d)
                })
                .collect(),
        }
    }

    /// Its factors' values at `point`, each weighted by the factor of `eq(point, .)` on that bit: what a sum over the
    /// rows weighted by `eq` multiplies.
    fn eq_weighted(&self, point: &[E]) -> Vec<(E, E)> {
        point
            .iter()
            .enumerate()
            .map(|(k, &r)| {
                let (a, b) = self.factors.get(k).copied().unwrap_or((K(1), K(1)));
                ((ONE + r) * a, r * b)
            })
            .collect()
    }
}

/// The values of a registered column on a table's active rows, and their digest, which the circuit's Fiat-Shamir IV
/// binds in their place, computed once when first asked: it is part of the circuit's key, not of a proof.
#[derive(Debug)]
pub struct Registered {
    values: Vec<u64>,
    digest: std::sync::OnceLock<[u8; 32]>,
}

impl PartialEq for Registered {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl Eq for Registered {}

impl std::hash::Hash for Registered {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.values.hash(state);
    }
}

impl Registered {
    /// The values, one per active row.
    pub fn values(&self) -> &[u64] {
        &self.values
    }

    /// The Keccak-256 of the values' little-endian bytes.
    pub fn digest(&self) -> [u8; 32] {
        *self.digest.get_or_init(|| {
            let bytes: Vec<u8> = self.values.iter().flat_map(|v| v.to_le_bytes()).collect();
            crate::hash::keccak_hash(&bytes).0
        })
    }
}

/// A structure column: `sum_t terms[t]`, plus a registered column if there is one.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Structure {
    /// The separable terms it sums.
    pub terms: Vec<Separable>,
    /// Values on the first rows, zero past them.
    pub registered: Option<Arc<Registered>>,
}

/// `g`, the generator of `K^*` every identifier is a power of.
pub const G: K = K(2);

/// `g^e`.
pub fn gpow(e: u64) -> K {
    let mut result = K(1);
    let mut base = G;
    let mut e = e % (u64::MAX);
    while e > 0 {
        if e & 1 == 1 {
            result = result * base;
        }
        base = base.square();
        e >>= 1;
    }
    result
}

impl Structure {
    /// The constant column.
    pub fn constant(c: K) -> Self {
        Self::separable(vec![Separable {
            coeff: c,
            factors: Vec::new(),
        }])
    }

    /// The sum of separable terms.
    pub fn separable(terms: Vec<Separable>) -> Self {
        Self {
            terms,
            registered: None,
        }
    }

    /// The registered column of these values on the first rows, zero past them.
    pub fn registered(values: Vec<u64>) -> Self {
        Self {
            terms: Vec::new(),
            registered: Some(Arc::new(Registered {
                values,
                digest: std::sync::OnceLock::new(),
            })),
        }
    }

    /// Whether the column is zero on every row from `n` on, so that it adds nothing to a sum over the padding rows of
    /// a table of `n` active rows: true of a registered column no longer than `n` with no separable terms.
    pub fn vanishes_from(&self, n: u64) -> bool {
        self.terms.is_empty() && self.registered.as_ref().is_none_or(|r| r.values.len() as u64 <= n)
    }

    /// `g^(base + sum_k steps[k] z_k)`: an identifier affine in the row bits.
    pub fn gpow_affine(base: u64, steps: &[u64]) -> Self {
        Self::separable(vec![Separable {
            coeff: gpow(base),
            factors: steps.iter().map(|&s| (K(1), gpow(s))).collect(),
        }])
    }

    /// `g^(base + stride * z)` over `bits` bits of the row index.
    pub fn gpow_index(base: u64, stride: u64, bits: usize) -> Self {
        let steps: Vec<u64> = (0..bits).map(|k| stride << k).collect();
        Self::gpow_affine(base, &steps)
    }

    /// The indicator of the rows whose low bits are `pattern`'s low `bits` bits.
    pub fn pattern(pattern: u64, bits: usize) -> Self {
        Self::separable(vec![Separable {
            coeff: K(1),
            factors: (0..bits)
                .map(|k| {
                    if pattern >> k & 1 == 0 {
                        (K(1), K(0))
                    } else {
                        (K(0), K(1))
                    }
                })
                .collect(),
        }])
    }

    /// `sum_v values[v] * [low bits of z == v]`, a value per class of row, `values.len()` a power of two.
    pub fn by_low_bits(values: &[K]) -> Self {
        let bits = values.len().trailing_zeros() as usize;
        assert!(values.len().is_power_of_two(), "a value per class of the low bits");
        let mut out = Self::default();
        for (v, &value) in values.iter().enumerate() {
            if value != K(0) {
                out = out + Self::pattern(v as u64, bits).scaled(value);
            }
        }
        out
    }

    /// The indicator of the rows below `t`, over `bits` bits of the row index.
    ///
    /// A row is below `t` when, at the highest bit where they differ, `t` has a 1: a term per set bit of `t`, that
    /// bit 0 in the row, every higher bit equal to `t`'s, the lower bits free.
    pub fn less_than(t: u64, bits: usize) -> Self {
        assert!(bits < 64 && t <= 1 << bits, "a threshold within the rows");
        if t == 1 << bits {
            return Self::constant(K(1));
        }
        let mut out = Self::default();
        for k in (0..bits).filter(|&k| t >> k & 1 == 1) {
            let factors = (0..bits)
                .map(|i| match i.cmp(&k) {
                    std::cmp::Ordering::Less => (K(1), K(1)),
                    std::cmp::Ordering::Equal => (K(1), K(0)),
                    std::cmp::Ordering::Greater if t >> i & 1 == 0 => (K(1), K(0)),
                    std::cmp::Ordering::Greater => (K(0), K(1)),
                })
                .collect();
            out.terms.push(Separable { coeff: K(1), factors });
        }
        out
    }

    /// Whether every value on the `2^log_height` rows is 0 or 1.
    pub fn is_boolean(&self, log_height: usize) -> bool {
        self.values(log_height).iter().all(|&v| v <= 1)
    }

    /// The column times a constant.
    ///
    /// # Panics
    ///
    /// On a registered column, which has no use for it.
    pub fn scaled(mut self, c: K) -> Self {
        assert!(self.registered.is_none(), "a registered column is scaled in its values");
        for term in &mut self.terms {
            term.coeff = term.coeff * c;
        }
        self.terms.retain(|t| t.coeff != K(0));
        self
    }

    /// The pointwise product of two columns.
    ///
    /// # Panics
    ///
    /// On a registered column: a product with one is a registered column of its own, which the verifier never needs,
    /// since it reads registered columns only at the sumcheck's point and on padding rows, where they vanish.
    pub fn times(&self, other: &Structure) -> Structure {
        assert!(
            self.registered.is_none() && other.registered.is_none(),
            "no product of registered columns"
        );
        Structure::separable(
            self.terms
                .iter()
                .flat_map(|s| other.terms.iter().map(move |t| s.times(t)))
                .collect(),
        )
    }

    /// The number of row bits any of its terms, or its registered values, reads.
    pub fn bits(&self) -> usize {
        let registered = self
            .registered
            .as_ref()
            .map_or(0, |r| crate::multilinear::log2_ceil(r.values.len() as u64));
        self.terms
            .iter()
            .map(|t| t.factors.len())
            .max()
            .unwrap_or(0)
            .max(registered)
    }

    /// Its value at row `z`.
    pub fn at(&self, z: u64) -> K {
        let registered = self
            .registered
            .as_ref()
            .and_then(|r| r.values.get(z as usize))
            .map_or(K(0), |&v| K(v));
        self.terms.iter().fold(registered, |acc, t| acc + t.at(z))
    }

    /// Its `2^log_height` values, row by row, each separable term's values built as a tensor product.
    pub fn values(&self, log_height: usize) -> Vec<u64> {
        let mut out = vec![0u64; 1 << log_height];
        for term in &self.terms {
            let mut values = vec![term.coeff];
            for k in 0..log_height {
                let (a, b) = term.factors.get(k).copied().unwrap_or((K(1), K(1)));
                let low: Vec<K> = values.iter().map(|&v| v * a).collect();
                values.extend(values.iter().map(|&v| v * b).collect::<Vec<_>>());
                values[..low.len()].copy_from_slice(&low);
            }
            for (slot, v) in out.iter_mut().zip(values) {
                *slot ^= v.0;
            }
        }
        if let Some(r) = &self.registered {
            for (slot, &v) in out.iter_mut().zip(&r.values) {
                *slot ^= v;
            }
        }
        out
    }

    /// Its multilinear extension at `point`, one coordinate per row bit.
    pub fn mle(&self, point: &[E]) -> E {
        let registered = self
            .registered
            .as_ref()
            .map_or(ZERO, |r| registered_mle(&r.values, &eq_kernel(point)));
        self.separable_mle(point) + registered
    }

    /// Its multilinear extension at the point of `eq_kernel`, given that kernel, the registered values' extension a
    /// dot product with it: the verifier builds the kernel once per table.
    pub fn mle_with_kernel(&self, point: &[E], kernel: &[E]) -> E {
        let registered = self
            .registered
            .as_ref()
            .map_or(ZERO, |r| registered_mle(&r.values, kernel));
        self.separable_mle(point) + registered
    }

    fn separable_mle(&self, point: &[E]) -> E {
        E::sum(self.terms.iter().map(|t| {
            t.eq_weighted(point)
                .into_iter()
                .fold(E::from(t.coeff), |acc, (a, b)| acc * (a + b))
        }))
    }

    /// `sum_{n <= z < 2^len(point)} eq(point, z) * self(z)`: its weight on the rows past the first `n`.
    pub fn suffix_sum(&self, point: &[E], n: u64) -> E {
        let registered = self.registered.as_ref().map_or(ZERO, |r| {
            if r.values.len() as u64 <= n {
                return ZERO;
            }
            let kernel = eq_kernel(point);
            E::sum((n as usize..r.values.len()).map(|z| kernel[z] * K(r.values[z])))
        });
        registered
            + E::sum(
                self.terms
                    .iter()
                    .map(|t| E::from(t.coeff) * suffix_sum(&t.eq_weighted(point), n)),
            )
    }
}

/// `sum_z kernel[z] * values[z]`, the values zero past their end.
/// Most registered values are gates and unit coefficients: a zero adds nothing and a one adds the kernel's entry.
fn registered_mle(values: &[u64], kernel: &[E]) -> E {
    assert!(values.len() <= kernel.len(), "registered values fit the table");
    let mut total = ZERO;
    for (&v, &e) in values.iter().zip(kernel) {
        match v {
            0 => {}
            1 => total += e,
            _ => total += e * K(v),
        }
    }
    total
}

impl std::ops::Add for Structure {
    type Output = Structure;
    /// # Panics
    ///
    /// If both are registered.
    fn add(mut self, other: Structure) -> Structure {
        self.terms.extend(other.terms);
        assert!(
            self.registered.is_none() || other.registered.is_none(),
            "one registered part"
        );
        self.registered = self.registered.or(other.registered);
        self
    }
}

/// `sum_{n <= z < 2^len(w)} prod_k w_k(z_k)`, `w[k] = (w_k(0), w_k(1))`.
///
/// From the low bit up, `suffix` sums over the low `k` bits the values at least `n`'s low `k` bits.
/// `all` sums over every value of them.
/// Bit `k` above `n`'s takes every lower value, equal to it takes the suffix, below it takes none.
/// With `w_k = (1 + r_k, r_k)` it is the multilinear extension of `[z >= n]`.
fn suffix_sum(w: &[(E, E)], n: u64) -> E {
    if w.len() < 64 && n >= 1 << w.len() {
        return ZERO;
    }
    let (mut suffix, mut all) = (ONE, ONE);
    for (k, &(w0, w1)) in w.iter().enumerate() {
        suffix = if n >> k & 1 == 0 {
            w1 * all + w0 * suffix
        } else {
            w1 * suffix
        };
        all *= w0 + w1;
    }
    suffix
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::multilinear::padding_weight;

    fn point(n: usize, seed: u64) -> Vec<E> {
        (0..n as u64)
            .map(|i| E::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ i, i.wrapping_mul(seed) | 1))
            .collect()
    }

    fn sample() -> Structure {
        Structure::gpow_affine(7, &[1, 58, 3])
            + Structure::pattern(0b10, 2).scaled(K(0xabc))
            + Structure::constant(K(9))
    }

    #[test]
    fn mle_and_suffix_sums_match_their_definitions() {
        let s = sample();
        for tau in [3usize, 5] {
            let r = point(tau, tau as u64 + 3);
            let values = s.values(tau);
            assert!(values.iter().enumerate().all(|(z, &v)| K(v) == s.at(z as u64)));
            let eq = eq_kernel(&r);
            let mle = E::sum(values.iter().zip(&eq).map(|(&v, &e)| e * K(v)));
            assert_eq!(s.mle(&r), mle);
            for n in [0u64, 1, 5, (1 << tau) - 1, 1 << tau] {
                let direct = E::sum((n as usize..1 << tau).map(|z| eq[z] * K(values[z])));
                assert_eq!(s.suffix_sum(&r, n), direct, "tau {tau} n {n}");
                assert_eq!(
                    Structure::constant(K(1)).suffix_sum(&r, n),
                    padding_weight(&r, n),
                    "the constant one's suffix is the padding weight"
                );
            }
        }
    }

    #[test]
    fn products_and_classes() {
        let (a, b) = (sample(), Structure::gpow_index(2, 3, 4));
        let p = a.times(&b);
        assert!((0..32).all(|z| p.at(z) == a.at(z) * b.at(z)));
        for (t, bits) in [(0, 3), (5, 3), (8, 3), (13, 5), (1, 0)] {
            let below = Structure::less_than(t, bits);
            assert!((0..1u64 << bits).all(|z| below.at(z) == K(u64::from(z < t))), "t {t}");
        }
        let classes = Structure::by_low_bits(&[K(3), K(0), K(5), K(6)]);
        assert_eq!(
            [0, 1, 2, 3, 4, 6].map(|z| classes.at(z)),
            [K(3), K(0), K(5), K(6), K(3), K(5)]
        );
        assert_eq!(gpow(64) * gpow(u64::MAX - 64), K(1), "g has order 2^64 - 1");
    }

    /// A registered column, alone and with separable terms, against its values: extension, suffix sums, digest.
    #[test]
    fn registered_columns() {
        let values = vec![5u64, 0, 9, 1 << 63, 7];
        let r = Structure::registered(values.clone());
        let s = r.clone() + sample();
        let tau = 3;
        let p = point(tau, 11);
        let eq = eq_kernel(&p);
        for column in [&r, &s] {
            let all = column.values(tau);
            assert!(all.iter().enumerate().all(|(z, &v)| K(v) == column.at(z as u64)));
            assert_eq!(column.mle(&p), E::sum(all.iter().zip(&eq).map(|(&v, &e)| e * K(v))));
            assert_eq!(column.mle_with_kernel(&p, &eq), column.mle(&p));
            for n in [0u64, 3, 5, 8] {
                let direct = E::sum((n as usize..8).map(|z| eq[z] * K(all[z])));
                assert_eq!(column.suffix_sum(&p, n), direct, "n {n}");
            }
        }
        assert_eq!(r.values(tau)[5..], [0, 0, 0], "zero past the registered rows");
        assert!(r.vanishes_from(5) && !r.vanishes_from(4) && !s.vanishes_from(8));
        assert_eq!(r.bits(), 3);
        assert_ne!(
            Structure::registered(vec![5, 0, 9, 1 << 63, 6]),
            r,
            "the values are part of the column"
        );
    }
}
