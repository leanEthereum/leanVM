//! Prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves the value of their multilinear
//! extension at a point of `E^n`, a [`PcsClaim`]. The commitment and the opening are leanVM's WHIR prover (`pcs`), in
//! a Merkle tree of SHAKE256-320.

pub mod zk;

#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::mem::MaybeUninit;
use std::sync::OnceLock;

use fiat_shamir_prover::ProverState;
use lean_pcs_verifier::{Commitment, DIGEST_BYTES, Digest, LOG_INV_RATE, PcsClaim, claim_seed, config, ood_point};
pub use pcs::LaneShape;
use pcs::{Oracle, ProverData, StackClaim, TreeHash, commit_oracle, open_points, project_claim};
use primitives::field::{F64, F192};
use primitives::hash::{STATE_LANES, shake256_hash_many_from_state_uninit};
use primitives::multilinear::mle_eval_par;
use verifier::{E, INITIAL_FOLDING_FACTOR, WhirConfig};

/// The trees of leanPCS, of SHAKE256-320.
struct ShakeTree;

impl TreeHash<DIGEST_BYTES> for ShakeTree {
    fn hash_many(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]) {
        shake256_hash_many_from_state_uninit(data, len, state, out, DIGEST_BYTES);
    }

    /// A root travels as two scalars: its first three words, then its last two and a zero word.
    fn add_root(ps: &mut ProverState, root: &[u8; DIGEST_BYTES]) {
        let [w0, w1, w2, w3, w4] = Digest(*root).words();
        ps.add_scalars(&[F192::new(w0, w1, w2), F192::new(w3, w4, 0)]);
    }
}

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    commitment: Commitment,
    config: WhirConfig,
    /// The leading words, whole blocks of the table's lanes: the table is zero past them.
    words: Vec<F64>,
    /// The out-of-domain point of the commitment.
    ood_point: Vec<F192>,
    oracle: ProverData<DIGEST_BYTES, ShakeTree>,
    /// The out-of-domain claim's projection onto the table's lanes, which every opening by reference shares.
    ood_projection: OnceLock<Vec<F192>>,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }
}

/// What [`open`] takes: a commitment, which the opening consumes, or a reference to one, which it leaves for another
/// opening.
pub enum Source<'a> {
    Owned(Box<Committed>),
    Borrowed(&'a Committed),
}

impl From<Committed> for Source<'_> {
    fn from(committed: Committed) -> Self {
        Self::Owned(Box::new(committed))
    }
}

impl<'a> From<&'a Committed> for Source<'a> {
    fn from(committed: &'a Committed) -> Self {
        Self::Borrowed(committed)
    }
}

/// Commits to `2^n` words at rate `1/2`, for `16 <= n <= 32`.
///
/// # Panics
///
/// If the length is not an admitted power of two.
pub fn commit(words: Vec<F64>) -> Committed {
    commit_at_rate(words, LOG_INV_RATE)
}

/// Commits to the table of `2^n` words whose first words are `words` and the rest zero, for `16 <= n <= 32`. Only the
/// leading lanes are encoded: `words` is a whole number of the `2^(n - 6)` words of a lane, at most `2^n`. The
/// commitment and the openings are those of the table with its zeros written out.
///
/// `shapes` is empty, or the shape of each leading lane, lane `i` being words `i * 2^(n - 6)` to `(i + 1) * 2^(n - 6)`
/// and its row `r` the word `r` of it. The encode skips transforms of the zeros a shape promises, and the commitment
/// does not depend on the shapes as long as each lane has its shape. A lane that does not gives a commitment to other
/// words, whose openings fail to verify.
///
/// # Panics
///
/// If `n` is unsupported, `words` is not such a length, `shapes` is neither empty nor one per lane, or, with debug
/// assertions, a lane does not have its shape.
pub fn commit_leading(words: Vec<F64>, n: usize, shapes: &[LaneShape]) -> Committed {
    commit_leading_at_rate(words, n, shapes, LOG_INV_RATE)
}

/// Commits at rate `2^-log_inv_rate`.
///
/// # Panics
///
/// If the size or rate is unsupported.
#[doc(hidden)]
pub fn commit_at_rate(words: Vec<F64>, log_inv_rate: usize) -> Committed {
    assert!(words.len().is_power_of_two(), "2^n words");
    let n = words.len().trailing_zeros() as usize;
    commit_leading_at_rate(words, n, &[], log_inv_rate)
}

/// [`commit_leading`] at rate `2^-log_inv_rate`.
#[doc(hidden)]
pub fn commit_leading_at_rate(words: Vec<F64>, n: usize, shapes: &[LaneShape], log_inv_rate: usize) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    let config = config(n, log_inv_rate).expect("a supported number of words");
    let lane = 1usize << (n - INITIAL_FOLDING_FACTOR);
    assert!(
        !words.is_empty() && words.len() <= 1 << n && words.len().is_multiple_of(lane),
        "whole lanes of the table"
    );
    assert!(
        shapes.is_empty() || shapes.len() == words.len() / lane,
        "a shape for each lane"
    );
    let oracle: ProverData<DIGEST_BYTES, ShakeTree> = commit_oracle(&words, shapes, n, log_inv_rate);
    let root = Digest(oracle.root());
    let ood_point: Vec<F192> = ood_point(n as u8, &root).into_iter().map(F192::from).collect();
    let ood = tracing::info_span!("OOD").in_scope(|| mle_eval_par(&words, &ood_point));
    Committed {
        commitment: Commitment {
            root,
            ood: E::from(ood),
        },
        config,
        words,
        ood_point,
        oracle,
        ood_projection: OnceLock::new(),
    }
}

/// Opens the committed polynomial at `point` and returns the evaluation claim and its proof: one WHIR opening of the
/// claim and of the commitment's out-of-domain claim, batched by a challenge. A reference to the commitment leaves it
/// for more openings, which read its words and oracle in place.
///
/// # Panics
///
/// If `point` does not have `n` coordinates.
pub fn open<'a>(committed: impl Into<Source<'a>>, point: &[E]) -> (PcsClaim, Vec<u8>) {
    match committed.into() {
        Source::Owned(committed) => {
            let Committed {
                commitment,
                config,
                words,
                ood_point,
                oracle,
                ood_projection: _,
            } = *committed;
            open_oracle(
                commitment,
                &config,
                Cow::Owned(words),
                ood_point,
                Oracle::Owned(oracle),
                None,
                point,
            )
        }
        Source::Borrowed(committed) => open_oracle(
            committed.commitment,
            &committed.config,
            Cow::Borrowed(&committed.words),
            committed.ood_point.clone(),
            Oracle::Borrowed(&committed.oracle),
            Some(&committed.ood_projection),
            point,
        ),
    }
}

/// Opens the commitment at each of `points`: the proofs [`open`] gives alone, in order. What an opening shares with
/// the others, the out-of-domain claim's projection onto the table's lanes, is computed once.
///
/// # Panics
///
/// If a point does not have `n` coordinates.
pub fn open_many<P: AsRef<[E]>>(committed: &Committed, points: &[P]) -> Vec<(PcsClaim, Vec<u8>)> {
    points.iter().map(|point| open(committed, point.as_ref())).collect()
}

fn open_oracle(
    commitment: Commitment,
    config: &WhirConfig,
    words: Cow<'_, [F64]>,
    ood_point: Vec<F192>,
    oracle: Oracle<'_, DIGEST_BYTES, ShakeTree>,
    shared: Option<&OnceLock<Vec<F192>>>,
    point: &[E],
) -> (PcsClaim, Vec<u8>) {
    let n = ood_point.len();
    assert_eq!(point.len(), n, "a point of n coordinates");
    let field_point: Vec<F192> = point.iter().map(|&x| F192::from(x)).collect();
    let value = tracing::info_span!("Evaluate").in_scope(|| mle_eval_par(&words, &field_point));
    let claim = PcsClaim {
        commitment,
        point: point.to_vec(),
        value: E::from(value),
    };
    let [iv, public_input] = claim_seed(&claim).map(|half| half.words());
    let mut ps = ProverState::new(iv, public_input);
    let epsilon = ps.sample();
    let claims =
        [(field_point, value), (ood_point, F192::from(commitment.ood))].map(|(low_point, value)| StackClaim::Point {
            offset: 0,
            low_point,
            value,
        });
    let lanes = 1 << INITIAL_FOLDING_FACTOR;
    let ood = shared.map(|cell| cell.get_or_init(|| project_claim(&words, config, &claims[1])));
    let known = [None, ood.map(Vec::as_slice)];
    open_points(
        &mut ps,
        config,
        oracle,
        words,
        lanes,
        &claims,
        &[F192::ONE, epsilon],
        &known,
    );
    (claim, ps.into_proof())
}
