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

use primitives::field::{F192, powers};
use primitives::multilinear::eq_table;
use verifier::keccak::{BITS, along};

use crate::rmfe::RMFE;
use crate::witness::Shape;
use verifier::keccak::{EMBED_BITS, PACK};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub value: F192,
    /// The weight of each instance of a pack.
    pub mu: [F192; PACK],
    /// A pack index, then a segment index.
    pub point: Vec<F192>,
    /// The weight of each bit position.
    pub weights: Vec<F192>,
}

/// The instance weights of a claim made at the polynomial point `s`: the value at `s` of each
/// unit vector's embedding.
pub fn mu_at(s: F192) -> [F192; PACK] {
    let powers = powers(s, EMBED_BITS);
    std::array::from_fn(|i| {
        (0..EMBED_BITS)
            .filter(|b| RMFE.emb[i] >> b & 1 == 1)
            .map(|b| powers[b])
            .sum()
    })
}

/// The weights of the claim a layer leaves on the state before `chi`.
///
/// The layer ends with `t[k] = sum_j eq[j] * T[j + k]` for `k` in `0..3`, which `beta` batches
/// into one weighted sum of `T`.
pub fn chi_weights(eq: &[F192], beta: F192) -> Vec<F192> {
    let mut out = vec![F192::ZERO; BITS];
    for j in 0..BITS {
        out[j] += eq[j];
        out[along(j, 1)] += beta * eq[j];
        out[along(j, 2)] += beta.square() * eq[j];
    }
    out
}

/// The claim the layers start from, once its challenges are drawn, valued at zero: the caller's position `weights`.
pub fn first_claim(shape: Shape, r_low: &[F192], point: Vec<F192>, weights: Vec<F192>) -> Claim {
    assert_eq!(point.len(), shape.y_vars());
    assert_eq!(weights.len(), BITS);
    Claim {
        value: F192::ZERO,
        mu: eq_table(r_low).try_into().expect("four low variables"),
        point,
        weights,
    }
}
