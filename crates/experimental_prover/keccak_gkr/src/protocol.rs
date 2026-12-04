//! The claims the layers pass along, and what forming the next one takes.
//!
//! A [`Claim`] is a weighted sum of the bits of one state per segment. With `bit(y, j, i)` the
//! bit at position `j` of instance `i` of pack `y`, the claimed value is
//!
//! ```text
//!     sum over segments, packs y, positions j, instances i of
//!         eq(point, (y, segment)) * weights[j] * mu[i] * bit(y, j, i)
//! ```
//!
//! One layer turns a claim on the states after a round into a claim on the states before it.
//! The weights are the verifier's (`crates/verifier`'s `keccak.rs`), computed in its field.

use primitives::field::F128;
use primitives::multilinear::eq_table;
use verifier::E;
use verifier::keccak::{self, BITS, PACK, along, linear_transpose};

use crate::witness::Shape;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub value: F128,
    /// The weight of each instance of a pack.
    pub mu: [F128; PACK],
    /// A pack index, then a segment index.
    pub point: Vec<F128>,
    /// The weight of each bit position.
    pub weights: Vec<F128>,
}

/// The instance weights of a claim made at the polynomial point `s`.
pub fn mu_at(s: F128) -> [F128; PACK] {
    keccak::instance_weights(s.into()).map(F128::from)
}

pub fn dot(a: &[F128], b: &[F128]) -> F128 {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}

/// The position weights of the claim a layer leaves, whose bit-position sumcheck ended at
/// `local`: the verifier's `next_weights`, on this crate's products, which every layer runs.
///
/// The layer ends with `t[k] = sum_j eq[j] * T[j + k]` for `k` in `0..3`, which `beta` batches
/// into one weighted sum of `T`, then moved through the linear map.
pub fn next_weights(local: &[F128], beta: F128) -> Vec<F128> {
    let eq = eq_table(local);
    let mut out = vec![F128::ZERO; BITS];
    for j in 0..BITS {
        out[j] += eq[j];
        out[along(j, 1)] += beta * eq[j];
        out[along(j, 2)] += beta.square() * eq[j];
    }
    linear_transpose(&out)
}

/// The claim the layers start from, once its challenges are drawn, valued at zero: a random
/// combination of the output lanes as words.
pub fn first_claim(shape: Shape, r_low: &[F128], point: Vec<F128>, r_lane: &[F128]) -> Claim {
    let mu: [F128; PACK] = eq_table(r_low).try_into().expect("four low variables");
    assert_eq!(point.len(), shape.y_vars());
    let lanes: Vec<E> = eq_table(r_lane).into_iter().map(E::from).collect();
    Claim {
        value: F128::ZERO,
        mu,
        point,
        weights: keccak::first_weights(&lanes).into_iter().map(F128::from).collect(),
    }
}

#[cfg(test)]
mod tests {
    use primitives::test_rng::Rng;
    use verifier::keccak::LOCAL_BITS;

    use super::*;

    #[test]
    fn next_weights_are_the_verifiers() {
        // Fixture state: a random end point of the bit-position sumcheck and a random `beta`.
        // The expected weights are the verifier's, from the same coefficients.
        let mut rng = Rng::new(3);
        for _ in 0..4 {
            let (local, beta) = (rng.ext_vec(LOCAL_BITS), rng.ext());
            let verifier_local: Vec<E> = local.iter().copied().map(E::from).collect();
            let expected: Vec<F128> = keccak::next_weights(&verifier_local, beta.into())
                .into_iter()
                .map(F128::from)
                .collect();
            // Every one of the 1600 position weights agrees.
            assert_eq!(next_weights(&local, beta), expected);
        }
    }
}
