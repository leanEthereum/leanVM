//! The claims the layers pass along (Annex C, `keccak:claims`): with `bit(y, j, i)` bit `j` of instance `i` of pack
//! `y`, in the state the claim is on, a claim says
//!
//! ```text
//!     value = sum over packs y, positions j, instances i of eq(point, y) * weights[j] * mu[i] * bit(y, j, i)
//! ```

use primitives::field::{F128, powers};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use verifier::keccak::{BITS, EMBED_BITS, PACK, RMFE_EMBED, along, linear_transpose, piece_of_bit};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    /// The weight of each instance of a pack.
    pub mu: [F128; PACK],
    /// A pack index.
    pub point: Vec<F128>,
    /// The weight of each bit position.
    pub weights: Vec<F128>,
}

/// The first claim's weights: on the outputs at the caller's `instance` point, a random combination
/// of the output words, bit `z` of a word weighing `x^z`: bit `j` lies in lane `j / 64` and, within a value, in
/// piece `piece_of_bit(j)`.
pub fn first_claim(instance: &[F128], r_word: &[F128]) -> Claim {
    let words = eq_table(r_word);
    let weight = |j: usize| {
        let lane = words[j / 64] * F128::new(1 << (j % 64), 0);
        match piece_of_bit(j) {
            Some(p) => lane + words[STATE_LANES + p] * F128::new(1 << (j % 16), 0),
            None => lane,
        }
    };
    Claim {
        mu: eq_table(&instance[..4]).try_into().expect("four low variables"),
        point: instance[4..].to_vec(),
        weights: (0..BITS).map(weight).collect(),
    }
}

/// The instance weights of a claim made at the polynomial point `s`: each unit vector's embedding at `s`.
pub fn instance_weights(s: F128) -> [F128; PACK] {
    let powers = powers(s, EMBED_BITS);
    std::array::from_fn(|i| {
        (0..EMBED_BITS)
            .filter(|b| RMFE_EMBED[i] >> b & 1 == 1)
            .map(|b| powers[b])
            .sum()
    })
}

/// The position weights of the claim a layer leaves, whose bit-position sumcheck ended at `local`: on the state
/// before `chi`, `t[k] = sum_j eq(local, j) * u[j + k]` batched by `beta`, then moved through the linear map.
pub fn next_weights(local: &[F128], beta: F128) -> Vec<F128> {
    let eq = eq_table(local);
    let mut w = vec![F128::ZERO; BITS];
    for j in 0..BITS {
        w[j] += eq[j];
        w[along(j, 1)] += beta * eq[j];
        w[along(j, 2)] += beta.square() * eq[j];
    }
    linear_transpose(&w)
}
