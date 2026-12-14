// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! [`F64`] is `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and [`F192`] is `E = K[y]/(y^3 + y + 1)`. Addresses,
//! pc/fp, counters, and physical committed columns are K-valued. A machine word is `c0 + c1*y + c2*y^2 ∈ E` with
//! `c0,c1,c2 ∈ K`; challenges, sumcheck/GKR values, and transcript scalars are E-valued.
//!
//! - [`F192Unreduced`]: its deferred-reduction accumulator, for full and mixed products alike
//! - [`lanes`]: eight elements at a time, the one SIMD layer

pub mod gf2_64;
pub mod gf2_64x3;
pub mod lanes;

pub use gf2_64::F64;
use gf2_64::R64;
pub use gf2_64x3::{F192, F192Unreduced};
pub use lanes::{Acc8, F64x8, F192x8, clmul8_low};

/// Multiply by `x = g` in `K`: a shift, and a fold of bit 64 by `x^64 = x^4 + x^3 + x + 1`. `const` for tables of
/// `g^k` built at compile time.
#[inline]
pub const fn mul_by_g(a: F64) -> F64 {
    let carry = a.0 >> 63;
    F64((a.0 << 1) ^ (R64 * carry))
}

/// Divide by `x = g` in `K`, the inverse of the product by `g`.
///
/// Bit 0 of the input says whether that product folded: if so, unfold it and set bit 63.
#[inline(always)]
pub const fn div_by_g(a: F64) -> F64 {
    F64(if a.0 & 1 == 1 {
        (a.0 ^ R64) >> 1 | 1 << 63
    } else {
        a.0 >> 1
    })
}

/// `[x^0, x^1, …, x^{n-1}]`: the weights of a random linear combination batched with the powers of one challenge.
pub fn powers(x: F192, n: usize) -> Vec<F192> {
    let mut out = Vec::with_capacity(n);
    let mut p = F192::ONE;
    for _ in 0..n {
        out.push(p);
        p *= x;
    }
    out
}

/// The powers one task of the `g_powers` dispatch writes: one square-and-multiply, then a shift per power.
const G_POWERS_CHUNK: usize = 1 << 12;

/// `[g^0, g^1, …, g^{n-1}]`, built in parallel: each chunk starts at its own power and steps by `g`.
pub fn g_powers(n: usize) -> Vec<F64> {
    let mut out = parallel::filled(n, F64::ZERO);
    parallel::chunks_mut(&mut out, G_POWERS_CHUNK, |c, chunk| {
        let mut power = g_pow(c * G_POWERS_CHUNK);
        for slot in chunk {
            *slot = power;
            power = mul_by_g(power);
        }
    });
    out
}

/// `g^i = x^i` in the monomial basis of `K` by square-and-multiply: domain separators, opcodes, and the g-power
/// encoding of index `i` (§sec:vm).
#[inline]
pub fn g_pow(i: usize) -> F64 {
    F64::G.pow(i as u128)
}

/// `sum_i a[i] b[i]` over `E`, reduced once; zero if either is empty.
pub fn dot(a: &[F192], b: &[F192]) -> F192 {
    if a.is_empty() || b.is_empty() {
        return F192::ZERO;
    }
    assert_eq!(a.len(), b.len());
    let ((a8, a1), (b8, b1)) = (a.as_chunks::<8>(), b.as_chunks::<8>());
    let acc = a8.iter().zip(b8).fold(Acc8::ZERO, |acc, (a, b)| {
        acc + F192x8::from_array(a).mul_unreduced(F192x8::from_array(b))
    });
    a1.iter().zip(b1).fold(acc.sum(), |sum, (&a, &b)| sum + a * b)
}

/// `sum_i a[i] k[i]` over `E` times `K`, reduced once.
pub fn dot_base(a: &[F192], k: &[F64]) -> F192 {
    assert_eq!(a.len(), k.len());
    let ((a8, a1), (k8, k1)) = (a.as_chunks::<8>(), k.as_chunks::<8>());
    let acc = a8.iter().zip(k8).fold(Acc8::ZERO, |acc, (a, k)| {
        acc + F192x8::from_array(a).mul_base_unreduced(F64x8::from_array(k))
    });
    a1.iter().zip(k1).fold(acc.sum(), |sum, (&a, &k)| sum + a.mul_base(k))
}

/// MLE of the index column `[g^0, …, g^{2^n−1}]` over the `n`-variable cube, evaluated at an `E`-point:
/// `∏_k (1 + ζ_k·(1 + g^{2^k}))` (§sec:idxcol), one mixed product per term.
pub fn index_mle(zeta: &[F192]) -> F192 {
    let mut acc = F192::ONE;
    let mut g2k = F64::G; // g^{2^0} = g
    for &z in zeta {
        acc *= F192::ONE + z.mul_base(F64::ONE + g2k);
        g2k = g2k * g2k;
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::{E, K};

    /// Elements whose products drive every reduction spill: all-ones, top bits only, the modulus tail, identities.
    const CORNERS: [u64; 6] = [0, 1, u64::MAX, 1 << 63, 0xF000_0000_0000_0000, gf2_64::R64];

    /// Random pairs, then every pair of elements whose coefficients are corners.
    fn pairs() -> Vec<(F192, F192)> {
        let mut rng = StdRng::seed_from_u64(1);
        let corners: Vec<F192> = CORNERS
            .iter()
            .flat_map(|&c0| {
                CORNERS
                    .iter()
                    .flat_map(move |&c1| CORNERS.iter().map(move |&c2| F192::new(c0, c1, c2)))
            })
            .collect();
        let corner_pairs = corners.iter().flat_map(|&a| corners.iter().map(move |&b| (a, b)));
        (0..10_000).map(|_| rng.random()).chain(corner_pairs).collect()
    }

    #[test]
    fn g_powers_match_a_running_product() {
        // The oracle: a running product by `g = x` in the verifier's field, over three chunks and a partial one.
        let want: Vec<u64> = std::iter::successors(Some(K(1)), |&p| Some(p * K(2)))
            .take(3 * G_POWERS_CHUNK + 5)
            .map(|p| p.0)
            .collect();
        // Empty, one element, and every chunk boundary of the longest.
        for n in [0, 1, want.len()] {
            let got: Vec<u64> = g_powers(n).iter().map(|p| p.0).collect();
            assert_eq!(got, want[..n]);
        }
    }

    /// Both fields compute what the verifier's do, whose tests hold them to independent reference vectors. The
    /// inverse is the verifier's: zero maps to zero.
    #[test]
    fn fields_match_the_verifier() {
        for (a, b) in pairs() {
            let (ea, eb, k) = (E::from(a), E::from(b), K(b.c2));
            assert_eq!(E::from(a * b), ea * eb);
            assert_eq!(E::from(a.square()), ea.square());
            assert_eq!(E::from(a.mul_base(F64(k.0))), ea * k);
            assert_eq!(E::from(a.mul_base_unreduced(F64(k.0)).reduce()), ea * k);
            let (x, y) = (F64(a.c0), F64(b.c0));
            assert_eq!((x * y).0, (K(x.0) * K(y.0)).0);
            assert_eq!(x.square().0, K(x.0).square().0);
        }
        assert_eq!(F192::ZERO.inv(), F192::ZERO);
        assert_eq!(F64::ZERO.inv(), F64::ZERO);
    }
}
