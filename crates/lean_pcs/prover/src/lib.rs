//! Prover of leanPCS. [`commit`] commits to `2^n` words of `K`. [`open`] proves the value of their multilinear
//! extension at a point of `E^n`, a [`PcsClaim`]. The commitment and the opening are leanVM's WHIR prover (`pcs`), in
//! a Merkle tree of SHAKE256-320.

pub mod zk;

#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::mem::MaybeUninit;

use fiat_shamir_prover::ProverState;
use lean_pcs_verifier::{Commitment, DIGEST_BYTES, Digest, LOG_INV_RATE, PcsClaim, claim_seed, config, ood_point};
pub use pcs::{CommitOptions, LaneShape};
use pcs::{Oracle, PointOpening, ProverData, StackClaim, TreeHash, commit_oracle, open_points, project_claims};
use primitives::field::{F64, F192};
use primitives::hash::{STATE_LANES, shake256_hash_many_from_state_uninit};
use primitives::multilinear::eq_table;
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

/// The largest codeword of a level past the first an opening keeps, in bytes: a larger one is rebuilt from its
/// message on the rows the queries read.
const KEEP_DEEPER_MAX_BYTES: usize = 1 << 26;

/// The committed words and the prover's state for [`open`].
pub struct Committed {
    oracle: CommittedOracle,
    /// The leading words, whole blocks of the table's lanes: the table is zero past them.
    words: Vec<F64>,
}

/// The prover's state of a commitment apart from its words, which [`CommittedOracle::open`] takes back.
pub struct CommittedOracle {
    head: Head,
    prover: ProverData<DIGEST_BYTES, ShakeTree>,
}

/// What an opening reads of a commitment besides its words and its tree.
struct Head {
    commitment: Commitment,
    config: WhirConfig,
    /// The out-of-domain point of the commitment.
    ood_point: Vec<F192>,
    /// The out-of-domain claim's projection onto the table's lanes, which gave its value and serves every opening.
    ood_projection: Vec<F192>,
    /// The number of committed words.
    len: usize,
}

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.oracle.head.commitment
    }

    /// Returns the committed words: the leading lanes [`commit_leading`] was given, or the whole table.
    pub fn words(&self) -> &[F64] {
        &self.words
    }

    /// Returns the committed words, dropping the rest of the commitment.
    pub fn into_words(self) -> Vec<F64> {
        self.words
    }

    /// Splits the commitment into its prover's state and its words.
    pub fn into_parts(self) -> (CommittedOracle, Vec<F64>) {
        (self.oracle, self.words)
    }

    /// The commitment whose parts [`Committed::into_parts`] gave. `words` must be the words it gave back: other words
    /// fail a debug assertion and, in release, give openings that do not verify.
    ///
    /// # Panics
    ///
    /// If `words` is not as long as the committed words.
    pub fn from_parts(oracle: CommittedOracle, words: Vec<F64>) -> Self {
        oracle.head.check(&words);
        Self { oracle, words }
    }
}

impl CommittedOracle {
    /// Returns the public commitment.
    pub fn commitment(&self) -> Commitment {
        self.head.commitment
    }

    /// Opens the commitment at `point`, the words given back: the opening [`open`] gives of the whole commitment.
    /// `words` must be the committed words, as [`Committed::from_parts`] says.
    ///
    /// # Panics
    ///
    /// As [`Committed::from_parts`] and [`open`].
    pub fn open(&self, words: &[F64], point: &[E]) -> (PcsClaim, Vec<u8>) {
        self.open_many(words, &[point]).pop().expect("one opening")
    }

    /// [`open_many`] with the words given back, as [`CommittedOracle::open`].
    ///
    /// # Panics
    ///
    /// As [`Committed::from_parts`] and [`open_many`].
    pub fn open_many<P: AsRef<[E]>>(&self, words: &[F64], points: &[P]) -> Vec<(PcsClaim, Vec<u8>)> {
        self.head.check(words);
        let points: Vec<(&[E], Option<E>)> = points.iter().map(|point| (point.as_ref(), None)).collect();
        open_oracle(
            &self.head,
            Oracle::Borrowed(&self.prover),
            Cow::Borrowed(words),
            &points,
        )
    }
}

impl Head {
    /// Checks that `words` can be the committed words: their length, and with debug assertions their out-of-domain
    /// projection, a sweep of them.
    fn check(&self, words: &[F64]) {
        assert_eq!(words.len(), self.len, "the committed words");
        debug_assert!(
            project_claims(words, &self.config, &[point_claim(&self.ood_point, F192::ZERO)])[0] == self.ood_projection,
            "the committed words"
        );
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
/// - `options.parts`, with no codeword kept, encodes each coset in that many pieces, one at a time: less memory, the
///   gathered pass of the encode run again for each piece.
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
    // One sweep of the words projects the out-of-domain point onto the lanes, which gives its value.
    let ood_projection = tracing::info_span!("OOD").in_scope(|| {
        let claim = point_claim(&ood_point, F192::ZERO);
        project_claims(&words, &config, &[claim]).pop().expect("one projection")
    });
    let ood = lanes_value(&ood_point, &ood_projection);
    let head = Head {
        commitment: Commitment {
            root,
            ood: E::from(ood),
        },
        config,
        ood_point,
        ood_projection,
        len: words.len(),
    };
    Committed {
        oracle: CommittedOracle { head, prover: oracle },
        words,
    }
}

/// The claim of the value `value` at the point `low_point` of the stack.
fn point_claim(low_point: &[F192], value: F192) -> StackClaim {
    StackClaim::Point {
        offset: 0,
        low_point: low_point.to_vec(),
        value,
    }
}

/// The value at `point` of the table whose lanes project onto `point` as `projection`: the projection's lanes weighted
/// by the point's lane coordinates.
fn lanes_value(point: &[F192], projection: &[F192]) -> F192 {
    let lanes = eq_table(&point[point.len() - INITIAL_FOLDING_FACTOR..]);
    lanes.iter().zip(projection).map(|(&l, &p)| l * p).sum()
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
                oracle: CommittedOracle { head, prover },
                words,
            } = *committed;
            open_oracle(&head, Oracle::Owned(prover), Cow::Owned(words), &[(point, None)])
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
    assert_eq!(claim.commitment, committed.commitment(), "a claim on this commitment");
    let (_, proof) = open_by_reference(committed, &[(&claim.point, Some(claim.value))])
        .pop()
        .expect("one opening");
    proof
}

/// The openings of `committed` at each point, its value given or computed.
fn open_by_reference(committed: &Committed, points: &[(&[E], Option<E>)]) -> Vec<(PcsClaim, Vec<u8>)> {
    let CommittedOracle { head, prover } = &committed.oracle;
    open_oracle(head, Oracle::Borrowed(prover), Cow::Borrowed(&committed.words), points)
}

fn open_oracle(
    head: &Head,
    oracle: Oracle<'_, DIGEST_BYTES, ShakeTree>,
    words: Cow<'_, [F64]>,
    points: &[(&[E], Option<E>)],
) -> Vec<(PcsClaim, Vec<u8>)> {
    let Head {
        commitment,
        ref config,
        ref ood_point,
        ref ood_projection,
        ..
    } = *head;
    let n = ood_point.len();
    let field_points: Vec<Vec<F192>> = points
        .iter()
        .map(|(point, _)| {
            assert_eq!(point.len(), n, "a point of n coordinates");
            point.iter().map(|&x| F192::from(x)).collect()
        })
        .collect();
    // One sweep projects every point.
    let swept: Vec<StackClaim> = field_points.iter().map(|p| point_claim(p, F192::ZERO)).collect();
    let projections = tracing::info_span!("Project").in_scope(|| project_claims(&words, config, &swept));
    let ood_claim = point_claim(ood_point, F192::from(commitment.ood));
    let mut claims = Vec::with_capacity(points.len());
    let mut openings = Vec::with_capacity(points.len());
    for ((&(point, given), field_point), projection) in points.iter().zip(&field_points).zip(&projections) {
        let computed = lanes_value(field_point, projection);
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
            claims: vec![point_claim(field_point, value), ood_claim.clone()],
            scalars: vec![F192::ONE, epsilon],
            projections: vec![projection, ood_projection],
        });
        claims.push(claim);
    }
    let lanes = 1 << INITIAL_FOLDING_FACTOR;
    open_points(config, oracle, words, lanes, Some(KEEP_DEEPER_MAX_BYTES), &mut openings)
        .expect("a grind finds a nonce");
    claims
        .into_iter()
        .zip(openings)
        .map(|(claim, opening)| (claim, opening.ps.into_proof()))
        .collect()
}
