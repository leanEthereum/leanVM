//! The zero-knowledge mode of leanPCS ([`lean_pcs_verifier::zk`]): the data is committed inside a table four times
//! larger whose other words are uniform, and a claim on the data is an ordinary claim on the table.

use lean_pcs_verifier::zk::{MIN_VARIABLES, data_index, good_commitment, good_opening, hides, point};
use lean_pcs_verifier::{MAX_VARIABLES, PcsClaim};
use primitives::field::F64;
use rand::{CryptoRng, Rng};
use verifier::E;

/// A commitment in the zero-knowledge layout, and the prover's state for [`open`].
pub struct Committed(crate::Committed);

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> lean_pcs_verifier::Commitment {
        self.0.commitment()
    }
}

/// Commits to `2^(n-2)` words of data inside a table of `2^n` words, `18 <= n <= 32`, whose other words are drawn
/// from `rng`. It draws the table again until the commitment's out-of-domain point has no coordinate in `K`.
///
/// Use true randomness, fresh for each commitment.
///
/// # Panics
///
/// If the length of the data is not an admitted power of two.
pub fn commit(data: &[F64], rng: &mut impl CryptoRng) -> Committed {
    assert!(data.len().is_power_of_two(), "2^(n-2) words");
    let n = data.len().trailing_zeros() as usize + 2;
    assert!(
        (MIN_VARIABLES..=MAX_VARIABLES).contains(&n),
        "a supported number of words"
    );
    loop {
        let mut table: Vec<F64> = (0..1usize << n).map(|_| F64(rng.random())).collect();
        for (j, &word) in data.iter().enumerate() {
            table[data_index(n, j)] = word;
        }
        let committed = crate::commit(table);
        if good_commitment(n, &committed.commitment().root) {
            return Committed(committed);
        }
    }
}

/// Opens the data at the point `p` of `n - 2` coordinates: the claim on the table at [`point`]`(p)` and its proof.
/// It gives `None`, and the caller commits again, if a fold challenge of level 0 lies in `K`. It gives `None` for a
/// point that does not hide the data ([`hides`]).
///
/// One opening per commitment.
///
/// # Panics
///
/// If `p` does not have `n - 2` coordinates, or a grind finds no nonce below
/// [`fiat_shamir_prover::GRIND_TRIES`], which a grind of at most 17 bits does with probability below `2^-300`.
pub fn open(committed: Committed, p: &[E]) -> Option<(PcsClaim, Vec<u8>)> {
    if !hides(p) {
        return None;
    }
    let (claim, proof) = crate::open(committed.0, &point(p));
    let good = good_opening(&claim, &proof).expect("an honest opening verifies");
    good.then_some((claim, proof))
}

/// Commits to the data and opens it at `p`, again until [`open`] gives an opening. `None` for a point that does not
/// hide the data.
///
/// # Panics
///
/// As [`open`], and if the length of the data is not an admitted power of two.
pub fn prove(data: &[F64], p: &[E], rng: &mut impl CryptoRng) -> Option<(PcsClaim, Vec<u8>)> {
    if !hides(p) {
        return None;
    }
    loop {
        if let Some(opening) = open(commit(data, rng), p) {
            return Some(opening);
        }
    }
}
