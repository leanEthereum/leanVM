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
pub use pcs::{CommitOptions, LaneShape};
use pcs::{Oracle, PointOpening, ProverData, StackClaim, TreeHash, commit_oracle, open_points, project_claims};
use primitives::field::{F64, F192};
use primitives::hash::{STATE_LANES, shake256_hash_many_from_state_uninit};
use primitives::multilinear::{eq_table, mle_eval_par};
use verifier::{E, INITIAL_FOLDING_FACTOR, WhirConfig};

/// The trees of leanPCS, of SHAKE256-320.
struct ShakeTree;

// SAFETY: `shake256_hash_many_from_state_uninit` writes every byte of `out`, or panics on inputs of the wrong length.
unsafe impl TreeHash<DIGEST_BYTES> for ShakeTree {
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

    /// Returns the committed words: the leading lanes [`commit_leading`] was given, or the whole table.
    pub fn words(&self) -> &[F64] {
        &self.words
    }

    /// Returns the committed words, dropping the rest of the commitment.
    pub fn into_words(self) -> Vec<F64> {
        self.words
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
/// # Panics
///
/// If `n` is unsupported or `words` is not such a length.
pub fn commit_leading(words: Vec<F64>, n: usize) -> Committed {
    commit_leading_with(words, n, &CommitOptions::default())
}

/// [`commit_leading`] with `options`, which do not change the commitment or its openings.
///
/// - `options.shapes` is empty, or the shape of each leading lane, lane `i` being words `i * 2^(n - 6)` to
///   `(i + 1) * 2^(n - 6)` and its row `r` the word `r` of it. The encode skips transforms of the zeros a shape
///   promises. A lane that does not have its shape gives a commitment to other words, whose openings fail to verify.
/// - `options.keep_codeword` false keeps no codeword, `2^(n + 1)` words at rate `1/2`, where the encode can rebuild the
///   rows an opening reads from the words: each opening then encodes again the sub-blocks of the codeword its queries
///   read, a few hundred of them.
///
/// # Panics
///
/// As [`commit_leading`], if the shapes are neither none nor one per lane, or, with debug assertions, if a lane does
/// not have its shape.
pub fn commit_leading_with(words: Vec<F64>, n: usize, options: &CommitOptions<'_>) -> Committed {
    commit_leading_at_rate(words, n, LOG_INV_RATE, options)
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
    commit_leading_at_rate(words, n, log_inv_rate, &CommitOptions::default())
}

/// [`commit_leading_with`] at rate `2^-log_inv_rate`.
#[doc(hidden)]
pub fn commit_leading_at_rate(
    words: Vec<F64>,
    n: usize,
    log_inv_rate: usize,
    options: &CommitOptions<'_>,
) -> Committed {
    let _span = tracing::info_span!("Commit").entered();
    let config = config(n, log_inv_rate).expect("a supported number of words");
    let lane = 1usize << (n - INITIAL_FOLDING_FACTOR);
    assert!(
        !words.is_empty() && words.len() <= 1 << n && words.len().is_multiple_of(lane),
        "whole lanes of the table"
    );
    assert!(
        options.shapes.is_empty() || options.shapes.len() == words.len() / lane,
        "a shape for each lane"
    );
    let oracle: ProverData<DIGEST_BYTES, ShakeTree> = commit_oracle(&words, n, log_inv_rate, options);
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
/// If `point` does not have `n` coordinates, or if a grind finds no nonce below
/// [`fiat_shamir_prover::GRIND_TRIES`], which a grind of at most 17 bits does with probability below `2^-300`.
pub fn open<'a>(committed: impl Into<Source<'a>>, point: &[E]) -> (PcsClaim, Vec<u8>) {
    let mut opened = match committed.into() {
        Source::Owned(committed) => {
            let Committed {
                commitment,
                config,
                words,
                ood_point,
                oracle,
                ood_projection,
            } = *committed;
            let oracle = Oracle::Owned(oracle);
            open_oracle(
                commitment,
                &config,
                Cow::Owned(words),
                &ood_point,
                oracle,
                &ood_projection,
                &[(point, None)],
            )
        }
        Source::Borrowed(committed) => open_many(committed, &[point]),
    };
    opened.pop().expect("one opening")
}

/// Opens the commitment at each of `points`: the proofs [`open`] gives alone, in order. The openings share their reads
/// of the words: one sweep projects every point and gives its value, and one sweep folds the lanes of every opening.
/// The out-of-domain claim's projection is computed once per commitment.
///
/// # Panics
///
/// If a point does not have `n` coordinates, or if a grind finds no nonce below
/// [`fiat_shamir_prover::GRIND_TRIES`], which a grind of at most 17 bits does with probability below `2^-300`.
pub fn open_many<P: AsRef<[E]>>(committed: &Committed, points: &[P]) -> Vec<(PcsClaim, Vec<u8>)> {
    let points: Vec<(&[E], Option<E>)> = points.iter().map(|point| (point.as_ref(), None)).collect();
    open_by_reference(committed, &points)
}

/// Opens the commitment at the point of `claim`, its value taken as given, and returns the proof: when the value is
/// right, the proof [`open`] gives at that point. A wrong value fails a debug assertion, and in release gives a proof
/// of the wrong claim, which does not verify.
///
/// # Panics
///
/// If `claim` is on another commitment, its point does not have `n` coordinates, or a grind finds no nonce below
/// [`fiat_shamir_prover::GRIND_TRIES`], which a grind of at most 17 bits does with probability below `2^-300`.
pub fn open_claim(committed: &Committed, claim: &PcsClaim) -> Vec<u8> {
    assert_eq!(claim.commitment, committed.commitment, "a claim on this commitment");
    let (_, proof) = open_by_reference(committed, &[(&claim.point, Some(claim.value))])
        .pop()
        .expect("one opening");
    proof
}

/// The openings of `committed` at each point, its value given or computed.
fn open_by_reference(committed: &Committed, points: &[(&[E], Option<E>)]) -> Vec<(PcsClaim, Vec<u8>)> {
    open_oracle(
        committed.commitment,
        &committed.config,
        Cow::Borrowed(&committed.words),
        &committed.ood_point,
        Oracle::Borrowed(&committed.oracle),
        &committed.ood_projection,
        points,
    )
}

fn open_oracle(
    commitment: Commitment,
    config: &WhirConfig,
    words: Cow<'_, [F64]>,
    ood_point: &[F192],
    oracle: Oracle<'_, DIGEST_BYTES, ShakeTree>,
    ood_projection: &OnceLock<Vec<F192>>,
    points: &[(&[E], Option<E>)],
) -> Vec<(PcsClaim, Vec<u8>)> {
    let n = ood_point.len();
    let at = |low_point: &[F192], value| StackClaim::Point {
        offset: 0,
        low_point: low_point.to_vec(),
        value,
    };
    let field_points: Vec<Vec<F192>> = points
        .iter()
        .map(|(point, _)| {
            assert_eq!(point.len(), n, "a point of n coordinates");
            point.iter().map(|&x| F192::from(x)).collect()
        })
        .collect();
    // One sweep projects every point, and the out-of-domain point unless an earlier opening did.
    let cached = ood_projection.get();
    let mut swept: Vec<StackClaim> = field_points.iter().map(|p| at(p, F192::ZERO)).collect();
    if cached.is_none() {
        swept.push(at(ood_point, F192::ZERO));
    }
    let mut projections = tracing::info_span!("Project").in_scope(|| project_claims(&words, config, &swept));
    let ood = match cached {
        Some(ood) => ood,
        None => {
            let computed = projections.pop().expect("the out-of-domain projection");
            ood_projection.get_or_init(|| computed)
        }
    };
    let ood_claim = at(ood_point, F192::from(commitment.ood));
    let mut claims = Vec::with_capacity(points.len());
    let mut openings = Vec::with_capacity(points.len());
    for ((&(point, given), field_point), projection) in points.iter().zip(&field_points).zip(&projections) {
        // The value is the projection's lanes weighted by the point's lane coordinates.
        let lanes = eq_table(&field_point[n - INITIAL_FOLDING_FACTOR..]);
        let computed: F192 = lanes.iter().zip(projection).map(|(&l, &p)| l * p).sum();
        debug_assert!(given.is_none_or(|v| F192::from(v) == computed), "the claim's value");
        let value = given.map_or(computed, F192::from);
        let claim = PcsClaim {
            commitment,
            point: point.to_vec(),
            value: E::from(value),
        };
        let [iv, public_input] = claim_seed(&claim).map(|half| half.words());
        let mut ps = ProverState::new(iv, public_input);
        let epsilon = ps.sample();
        openings.push(PointOpening {
            ps,
            claims: vec![at(field_point, value), ood_claim.clone()],
            scalars: vec![F192::ONE, epsilon],
            projections: vec![projection, ood],
        });
        claims.push(claim);
    }
    open_points(config, oracle, words, 1 << INITIAL_FOLDING_FACTOR, &mut openings).expect("a grind finds a nonce");
    claims
        .into_iter()
        .zip(openings)
        .map(|(claim, opening)| (claim, opening.ps.into_proof()))
        .collect()
}
