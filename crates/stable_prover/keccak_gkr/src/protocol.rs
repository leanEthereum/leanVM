//! The claims the layers pass along (Annex C, `keccak:claims`): with `bit(y, j, i)` bit `j` of instance `i` of pack
//! `y`, in the state each segment's claim is on, a claim says
//!
//! ```text
//!     value = sum over segments m, packs y, positions j, instances i of
//!                 eq(point, (y, m)) * weights[j] * mu[i] * bit(y, j, i)
//! ```
//!
//! The weights are the verifier's (`crates/verifier`'s `keccak.rs`), computed in its field.

use primitives::field::F128;
use primitives::multilinear::eq_table;
use verifier::E;
use verifier::keccak::{self, PACK};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    /// The weight of each instance of a pack.
    pub mu: [F128; PACK],
    /// A pack index, then a segment index.
    pub point: Vec<F128>,
    /// The weight of each bit position.
    pub weights: Vec<F128>,
}

/// The first claim: on the outputs at the caller's `instance` point and a random segment, a random combination of
/// the lanes as words.
pub fn first_claim(instance: &[F128], segment: &[F128], r_lane: &[F128]) -> Claim {
    let lanes: Vec<E> = eq_table(r_lane).into_iter().map(E::from).collect();
    Claim {
        mu: eq_table(&instance[..4]).try_into().expect("four low variables"),
        point: [&instance[4..], segment].concat(),
        weights: keccak::first_weights(&lanes).into_iter().map(F128::from).collect(),
    }
}

/// The instance weights of a claim made at the polynomial point `s`.
pub fn instance_weights(s: F128) -> [F128; PACK] {
    keccak::instance_weights(s.into()).map(F128::from)
}

/// The position weights of the claim a layer leaves, whose bit-position sumcheck ended at `local`.
pub fn next_weights(local: &[F128], beta: F128) -> Vec<F128> {
    let local: Vec<E> = local.iter().copied().map(E::from).collect();
    keccak::next_weights(&local, beta.into())
        .into_iter()
        .map(F128::from)
        .collect()
}
