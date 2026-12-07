//! The claims the layers pass along, and what forming the next one takes.
//!
//! A [`Claim`] is a weighted sum of the bits of one state. With `bit(y, j, i)` the bit at
//! position `j` of instance `i` of pack `y`, the claimed value is
//!
//! ```text
//!     sum over packs y, positions j, instances i of
//!         eq(point, y) * weights[j] * mu[i] * bit(y, j, i)
//! ```
//!
//! One layer turns a claim on the states after a round into a claim on the states before it.

use primitives::field::{F128, powers};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use verifier::keccak::{BITS, along, piece_of_bit};

use crate::rmfe::RMFE;
use crate::witness::Shape;
use verifier::keccak::{EMBED_BITS, PACK};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub value: F128,
    /// The weight of each instance of a pack.
    pub mu: [F128; PACK],
    /// A pack index.
    pub point: Vec<F128>,
    /// The weight of each bit position.
    pub weights: Vec<F128>,
}

/// The instance weights of a claim made at the polynomial point `s`: the value at `s` of each
/// unit vector's embedding.
pub fn mu_at(s: F128) -> [F128; PACK] {
    let powers = powers(s, EMBED_BITS);
    std::array::from_fn(|i| {
        (0..EMBED_BITS)
            .filter(|b| RMFE.emb[i] >> b & 1 == 1)
            .map(|b| powers[b])
            .sum()
    })
}

pub fn dot(a: &[F128], b: &[F128]) -> F128 {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}

/// The weights of the claim a layer leaves on the state before `chi`.
///
/// The layer ends with `t[k] = sum_j eq[j] * T[j + k]` for `k` in `0..3`, which `beta` batches
/// into one weighted sum of `T`.
pub fn chi_weights(eq: &[F128], beta: F128) -> Vec<F128> {
    let mut out = vec![F128::ZERO; BITS];
    for j in 0..BITS {
        out[j] += eq[j];
        out[along(j, 1)] += beta * eq[j];
        out[along(j, 2)] += beta.square() * eq[j];
    }
    out
}

/// The claim the layers start from, once its challenges are drawn, valued at zero: a random
/// combination of the output words, bit `z` of a word weighing `x^z`. Bit `j` lies in lane
/// `j / 64` and, within a value, in piece `piece_of_bit(j)`.
pub fn first_claim(shape: Shape, r_low: &[F128], point: Vec<F128>, r_word: &[F128]) -> Claim {
    let mu: [F128; PACK] = eq_table(r_low).try_into().expect("four low variables");
    assert_eq!(point.len(), shape.pack_vars());
    let words = eq_table(r_word);
    let weight = |j: usize| {
        let lane = words[j / 64] * F128::new(1 << (j % 64), 0);
        match piece_of_bit(j) {
            Some(p) => lane + words[STATE_LANES + p] * F128::new(1 << (j % 16), 0),
            None => lane,
        }
    };
    Claim {
        value: F128::ZERO,
        mu,
        point,
        weights: (0..BITS).map(weight).collect(),
    }
}
