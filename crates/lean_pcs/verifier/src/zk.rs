//! The zero-knowledge layout of leanPCS: data of `2^(n-2)` words inside a committed table of `2^n` words whose other
//! words are uniform in `K`.
//!
//! The table has `64` lanes of `2^(n-6)` cells. The data lies in the lanes of even index, in the half of their cells
//! whose top bit is one. A claim on the data at a point `p` is the claim on the table at [`point`]`(p)`, and its
//! opening is an ordinary opening: [`crate::verify`] checks it.
//!
//! `doc/lean_pcs/zk_for_free.tex` states and proves that an opening made in this layout hides the data beyond the
//! claim's value. Its theorem covers one opening per commitment, in a model where the hash functions are random oracles
//! and the sponge's permutation is a random permutation, and bounds the statistical distance under its hypotheses on
//! the number of variables, the number of queries and the rate. It takes a prover that makes another commitment if the
//! commitment's out-of-domain point has a coordinate in `K` ([`good_commitment`]), and gives no opening if `p` does not
//! satisfy [`hides`] or a fold challenge of level 0 lies in `K` ([`good_opening`]).

use verifier::{E, INITIAL_FOLDING_FACTOR, VerifierError};

use crate::hash::ShakeTree;
use crate::{Digest, LOG_INV_RATE, PcsClaim, config, ood_point, verify_folds};

/// The least number of variables `n` of a table in the layout.
pub const MIN_VARIABLES: usize = 18;

/// Whether `x` lies in `K`.
fn in_k(x: E) -> bool {
    x.c1 == 0 && x.c2 == 0
}

/// The index in a table of `2^n` words of word `j` of the data: cell `x + 2^(n-7)` of lane `2 u`, for
/// `j = x + 2^(n-7) u` with `x < 2^(n-7)`.
///
/// # Panics
///
/// With overflow checks, if `n < 7` or `n >= 70`, or if `n = 7` and `j >= 2^63`. Without them, the index such a call
/// returns has no meaning.
pub fn data_index(n: usize, j: usize) -> usize {
    let half = 1 << (n - INITIAL_FOLDING_FACTOR - 1);
    (j % half + half) + ((2 * (j / half)) << (n - INITIAL_FOLDING_FACTOR))
}

/// The point of the table at which it takes the value of the data at `p`: `p` with the coordinate one at the top
/// cell bit and the coordinate zero at the first lane bit, before its last five coordinates.
///
/// # Panics
///
/// If `p` has fewer than 5 coordinates.
pub fn point(p: &[E]) -> Vec<E> {
    let cells = p.len() - (INITIAL_FOLDING_FACTOR - 1);
    [&p[..cells], &[E::ONE, E::ZERO], &p[cells..]].concat()
}

/// Whether an opening at the data point `p` hides the data: two of the cell coordinates of `p`, all but its last
/// five, are outside `K`.
pub fn hides(p: &[E]) -> bool {
    let cells = p.len().saturating_sub(INITIAL_FOLDING_FACTOR - 1);
    p[..cells].iter().filter(|&&x| !in_k(x)).count() >= 2
}

/// Whether the out-of-domain point of a commitment to `2^n` words has no coordinate in `K`.
pub fn good_commitment(n: usize, root: &Digest) -> bool {
    !ood_point(n as u8, root).into_iter().any(in_k)
}

/// Whether no fold challenge of level 0 of an opening lies in `K`.
///
/// # Errors
///
/// Returns the error of the first check of the opening that fails.
pub fn good_opening(claim: &PcsClaim, proof: &[u8]) -> Result<bool, VerifierError> {
    let config = config(claim.n(), LOG_INV_RATE).ok_or(VerifierError::WhirShape)?;
    let (folds, _) = verify_folds::<ShakeTree>(claim, &config, proof)?;
    Ok(!folds[..INITIAL_FOLDING_FACTOR].iter().copied().any(in_k))
}
