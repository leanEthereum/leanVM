//! The prover of leanPCS on `pcs` itself, in the build's own CPU tier, with the options of a commitment: the shapes of
//! its lanes, a first lane, no kept codeword, parts, words lent. An opening can leave the commitment for more. The
//! roots and the opening proofs are those of [`commit`](crate::commit) and [`open`](crate::open) on the whole table.

#[cfg(test)]
mod first_lane_tests;

use std::borrow::Cow;

use fiat_shamir_prover::ProverState;
use pcs::merkle::Shake256_320;
use pcs::stack_open::{StackClaim, open_oracle, project_claims};
use pcs::whir::{Oracle, ProverData, commit_oracle_with};
use primitives::field::{F64, F192};
use primitives::multilinear::eq_table;
use verifier::{E, INITIAL_FOLDING_FACTOR, WhirConfig};

pub use pcs::ntt::{LaneShape, hold_one_coset};
pub use pcs::whir::CommitOptions;

use crate::{Commitment, DIGEST_BYTES, Digest, LOG_INV_RATE, LeanPcsClaim, claim_seed, config};

/// The largest codeword of a level past the first that an opening keeps, in bytes. The opening rebuilds the rows that
/// its queries read of a larger one from its message.
const KEEP_DEEPER_MAX_BYTES: usize = 1 << 26;

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    oracle: CommittedOracle,
    /// The words from the commitment's first lane on, whole lanes of the table: the table is zero before and past them.
    words: Vec<F64>,
}

/// The prover's state of a commitment apart from its words, which [`Committed::from_parts`] takes back.
pub struct CommittedOracle {
    commitment: Commitment,
    config: WhirConfig,
    /// The number of committed words.
    len: usize,
    /// The lane of the table that the committed words start at.
    first_lane: usize,
    prover: ProverData<DIGEST_BYTES, Shake256_320>,
}

impl CommittedOracle {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }

    /// The lane of the table that the committed words start at.
    pub fn first_lane(&self) -> usize {
        self.first_lane
    }
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.oracle.commitment
    }

    /// The lane of the table that the committed words start at.
    pub fn first_lane(&self) -> usize {
        self.oracle.first_lane
    }

    /// Returns the committed words: the lanes that [`commit_leading_with`] got.
    pub fn words(&self) -> &[F64] {
        &self.words
    }

    /// Returns the committed words and drops the rest of the commitment.
    pub fn into_words(self) -> Vec<F64> {
        self.words
    }

    /// Splits the commitment into its prover's state and its words.
    pub fn into_parts(self) -> (CommittedOracle, Vec<F64>) {
        (self.oracle, self.words)
    }

    /// The commitment whose parts [`Committed::into_parts`] gave. `words` must be the words that it gave back: other
    /// words of their length give openings that do not verify.
    ///
    /// # Panics
    ///
    /// If `words` is not as long as the committed words.
    pub fn from_parts(oracle: CommittedOracle, words: Vec<F64>) -> Self {
        assert_eq!(words.len(), oracle.len, "the committed words");
        Self { oracle, words }
    }
}

/// Commits to the table of `2^n` words that is zero except for `words`, whole lanes of `2^(n - 6)` words from lane
/// `options.first_lane` on. The commitment and the openings are those of the whole table. The other options do not
/// change them ([`CommitOptions`]).
///
/// # Panics
///
/// If `n` is not supported, if `words` are not whole lanes inside the table, if the shapes are neither none nor one
/// for each lane, or, with debug assertions, if a lane does not have its shape.
pub fn commit_leading_with(words: Vec<F64>, n: usize, options: &CommitOptions<'_>) -> Committed {
    let oracle = commit_words(&words, n, options);
    Committed { oracle, words }
}

/// [`commit_leading_with`] of lent words (a file mapping, for example), which it does not keep: the commitment's
/// oracle, which [`open_claim_parts`] opens with the same words lent again.
///
/// # Panics
///
/// As [`commit_leading_with`].
pub fn commit_leading_lent(words: &[F64], n: usize, options: &CommitOptions<'_>) -> CommittedOracle {
    commit_words(words, n, options)
}

fn commit_words(words: &[F64], n: usize, options: &CommitOptions<'_>) -> CommittedOracle {
    let _span = tracing::info_span!("Commit").entered();
    let config = config(n).expect("a supported number of words");
    let lane = 1usize << (n - INITIAL_FOLDING_FACTOR);
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && options.first_lane * lane + words.len() <= 1 << n,
        "whole lanes of the table"
    );
    let prover: ProverData<DIGEST_BYTES, Shake256_320> = commit_oracle_with(words, n, LOG_INV_RATE, options);
    CommittedOracle {
        commitment: Commitment {
            root: Digest(prover.root()),
        },
        config,
        len: words.len(),
        first_lane: options.first_lane,
        prover,
    }
}

/// Opens the committed polynomial at `point` and returns the claim and its opening proof, as [`open`](crate::open)
/// does.
///
/// # Panics
///
/// If `point` does not have `n` coordinates, or if a grind finds no nonce below `fiat_shamir_prover::GRIND_TRIES`.
pub fn open(committed: Committed, point: &[E]) -> (LeanPcsClaim, Vec<u8>) {
    let Committed { oracle, words } = committed;
    let (projection, value) = project(&oracle, &words, point);
    let claim = LeanPcsClaim {
        commitment: oracle.commitment,
        point: point.to_vec(),
        value: E::from(value),
    };
    let CommittedOracle { config, prover, .. } = oracle;
    let proof = prove(&config, prover.into(), words.into(), &claim, &projection);
    (claim, proof)
}

/// Opens the commitment at the point of `claim`, with the value of the claim, and leaves the commitment for more
/// openings: the proof that [`open`] gives at that point if the value is correct. A wrong value fails a debug
/// assertion, and in release gives a proof that does not verify.
///
/// # Panics
///
/// If `claim` is on another commitment, if its point does not have `n` coordinates, or if a grind finds no nonce
/// below `fiat_shamir_prover::GRIND_TRIES`.
pub fn open_claim(committed: &Committed, claim: &LeanPcsClaim) -> Vec<u8> {
    open_claim_parts(&committed.oracle, &committed.words, claim)
}

/// [`open_claim`] on the commitment of `oracle` and its words, lent again (a file mapping, for example). `words` must
/// be the committed words: other words of their length give an opening that does not verify.
///
/// # Panics
///
/// As [`open_claim`], and if `words` is not as long as the committed words.
pub fn open_claim_parts(oracle: &CommittedOracle, words: &[F64], claim: &LeanPcsClaim) -> Vec<u8> {
    assert_eq!(claim.commitment, oracle.commitment, "a claim on this commitment");
    assert_eq!(words.len(), oracle.len, "the committed words");
    let (projection, value) = project(oracle, words, &claim.point);
    debug_assert_eq!(value, F192::from(claim.value), "the claim's value");
    let CommittedOracle { config, prover, .. } = oracle;
    prove(config, prover.into(), words.into(), claim, &projection)
}

/// The projection of the weight of `point` onto each lane of `words`, and the value at `point` of the table that is
/// zero except for `words`: the projections weighted by the point's lane coordinates.
///
/// # Panics
///
/// If `point` does not have `n` coordinates.
fn project(oracle: &CommittedOracle, words: &[F64], point: &[E]) -> (Vec<F192>, F192) {
    assert_eq!(point.len(), oracle.config.log_n, "a point of n coordinates");
    let point: Vec<F192> = point.iter().map(|&x| F192::from(x)).collect();
    let lanes = eq_table(&point[point.len() - INITIAL_FOLDING_FACTOR..]);
    let claim = StackClaim::Point {
        offset: 0,
        low_point: point,
        value: F192::ZERO,
    };
    let shapes = oracle.prover.shapes();
    let projection = tracing::info_span!("Project")
        .in_scope(|| project_claims(words, shapes, &oracle.config, &[claim]))
        .remove(0);
    let lanes = &lanes[oracle.first_lane..];
    let value = lanes.iter().zip(&projection).map(|(&l, &p)| l * p).sum();
    (projection, value)
}

/// The opening proof of `claim` on `oracle` and its words, whose projection onto the point of `claim` is `projection`.
fn prove(
    config: &WhirConfig,
    oracle: Oracle<'_, DIGEST_BYTES, Shake256_320>,
    words: Cow<'_, [F64]>,
    claim: &LeanPcsClaim,
    projection: &[F192],
) -> Vec<u8> {
    let [iv, public_input] = claim_seed(claim).map(|half| half.words());
    let mut ps = ProverState::new(iv, public_input);
    let claim = StackClaim::Point {
        offset: 0,
        low_point: claim.point.iter().map(|&x| F192::from(x)).collect(),
        value: F192::from(claim.value),
    };
    let keep_deeper = Some(KEEP_DEEPER_MAX_BYTES);
    open_oracle(&mut ps, config, oracle, words, claim, Some(projection), keep_deeper).expect("a grind finds a nonce");
    ps.into_proof()
}
