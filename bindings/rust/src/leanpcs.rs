//! leanPCS: a polynomial commitment on leanVM's WHIR, to `2^n` words of 64 bits, `16 <= n <= 32`.
//!
//! A claim states that the words' multilinear polynomial takes a value at a point, an opening proof
//! proves a claim, and a statement is the hash of an ordered list of 1 to 255 claims.
//! `bindings/README.md`, "leanPCS", gives the bytes of each.

use std::fmt;
use std::sync::{Mutex, PoisonError};

use lean_vm::lean_pcs::{self, LeanPcsClaim, E};

use crate::aggregate::{
    lock, memory, on_library_thread, on_own_thread, release_freed, start, Proving,
};
use crate::{Encoding, Error};

/// The fewest variables of a committed polynomial: a commitment binds at least `2^16` words.
pub const MIN_VARIABLES: usize = lean_pcs::MIN_VARIABLES;

/// The most variables of a committed polynomial: a commitment binds at most `2^32` words.
pub const MAX_VARIABLES: usize = lean_pcs::MAX_VARIABLES;

/// The most claims in a statement.
pub const MAX_CLAIMS_PER_STATEMENT: usize = lean_pcs::MAX_CLAIMS_PER_STATEMENT;

/// The most raw opening proofs of an aggregation, the claims of its one raw statement. A larger
/// statement is a merge of two ([`aggregate`](crate::aggregate)).
pub const MAX_RAW_CLAIMS: usize = lean_vm::MAX_RAW_LEAN_PCS_CLAIMS;

/// Byte length of an element: a coordinate of a point, a value.
pub const ELEMENT_LEN: usize = 24;

/// Byte length of a commitment's Merkle root.
const ROOT_LEN: usize = lean_pcs::DIGEST_BYTES;

/// Byte length of a [`Commitment`].
pub const COMMITMENT_LEN: usize = ROOT_LEN + ELEMENT_LEN;

/// Byte length of a [`Statement`].
pub const STATEMENT_LEN: usize = lean_pcs::STATEMENT_BYTES;

/// A commitment: the Merkle root of the encoded words, then the polynomial's value at the
/// out-of-domain point that the root fixes.
pub type Commitment = [u8; COMMITMENT_LEN];

/// The hash of an ordered list of claims, which an aggregate proves.
pub type Statement = [u8; STATEMENT_LEN];

/// A claim's hash, what a statement hashes of it ([`claim_hash`]).
pub type ClaimHash = lean_pcs::ClaimHash;

// `Statement` is `lean_vm::LeanPcsStatement`: this fails to compile otherwise.
const _: fn(lean_vm::LeanPcsStatement) -> Statement = |statement| statement;

/// A value of the committed polynomial or a coordinate of a point.
type Element = [u8; ELEMENT_LEN];

fn element_bytes(element: E) -> Element {
    let mut bytes = element.to_bytes();
    bytes.reverse();
    bytes
}

fn element(bytes: &Element) -> E {
    let word = |i: usize| {
        let limb = bytes[8 * i..8 * i + 8].try_into().expect("eight bytes");
        u64::from_be_bytes(limb)
    };
    E::new(word(2), word(1), word(0))
}

/// Commits to `2^n` words, `16 <= n <= 32`.
///
/// It runs one prover call at a time, as an aggregation does, and starts the prover if nothing did:
/// call [`setup`](crate::setup) first to choose the thread count.
///
/// # Errors
///
/// - Fails when the number of words is not `2^n` with `16 <= n <= 32`.
/// - Fails in a process forked while or after its parent started the pool.
/// - Fails when the library's thread does not start.
pub fn commit(words: Vec<u64>) -> Result<Committed, Error> {
    let count = words.len();
    let variables = count.trailing_zeros() as usize;
    if !count.is_power_of_two() || !(MIN_VARIABLES..=MAX_VARIABLES).contains(&variables) {
        return Err(Error::InvalidLeanpcsWords { count });
    }
    on_library_thread(move || {
        start(0)?;
        let _proving = Proving(memory());
        let committed = lean_pcs::commit(words);
        Ok(Committed {
            variables,
            commitment: commitment_bytes(&committed.commitment()),
            unopened: Mutex::new(Some(committed)),
        })
    })
}

fn commitment_bytes(commitment: &lean_pcs::Commitment) -> Commitment {
    let mut bytes = [0; COMMITMENT_LEN];
    bytes[..ROOT_LEN].copy_from_slice(&commitment.root.0);
    bytes[ROOT_LEN..].copy_from_slice(&element_bytes(commitment.ood));
    bytes
}

/// A commitment's words and their encoding, held until it is opened or dropped.
pub struct Committed {
    variables: usize,
    commitment: Commitment,
    /// `None` once opened.
    unopened: Mutex<Option<lean_pcs::Committed>>,
}

impl Committed {
    /// Returns the public commitment.
    #[must_use]
    pub fn commitment(&self) -> Commitment {
        self.commitment
    }

    /// Opens the committed polynomial at `point`, `n` elements, and returns the claim and its
    /// opening proof. A commitment opens once: the call frees the words and their encoding.
    ///
    /// It runs as [`commit`] does.
    ///
    /// # Errors
    ///
    /// - Fails when the point is not `24 n` bytes long: the commitment is then still to open.
    /// - Fails with [`Error::LeanpcsOpened`] once a call has opened the commitment, or failed in one of
    ///   the two ways below.
    /// - Fails in a process forked while or after its parent started the pool.
    /// - Fails when the library's thread does not start.
    pub fn open(&self, point: &[u8]) -> Result<(Claim, Vec<u8>), Error> {
        let (coordinates, rest) = point.as_chunks::<ELEMENT_LEN>();
        if coordinates.len() != self.variables || !rest.is_empty() {
            return Err(Error::InvalidLength {
                encoding: Encoding::LeanpcsPoint,
                expected: ELEMENT_LEN * self.variables,
                actual: point.len(),
            });
        }
        let point: Vec<E> = coordinates.iter().map(element).collect();
        let committed = lock(&self.unopened).take().ok_or(Error::LeanpcsOpened)?;
        on_library_thread(move || {
            start(0)?;
            let _proving = Proving(memory());
            let (claim, opening_proof) = lean_pcs::open(committed, &point);
            Ok((Claim(claim), opening_proof))
        })
    }
}

impl Drop for Committed {
    fn drop(&mut self) {
        let unopened = self.unopened.get_mut();
        // Unopened, the words are freed here, outside a prover call.
        if let Some(committed) = unopened.unwrap_or_else(PoisonError::into_inner).take() {
            drop(committed);
            release_freed();
        }
    }
}

impl fmt::Debug for Committed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The words would drown a log line: the size identifies it.
        f.debug_struct("Committed")
            .field("variables", &self.variables)
            .finish_non_exhaustive()
    }
}

/// A claim: the polynomial of the `2^n` words under a commitment takes a value at a point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim(pub(crate) LeanPcsClaim);

impl Claim {
    /// Decodes a claim from its bytes ([`Self::to_bytes`]).
    ///
    /// # Errors
    ///
    /// Fails when the bytes are not `1 | n` with `16 <= n <= 32`, then `64 + 24 n + 24` bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        LeanPcsClaim::decode(bytes)
            .map(Self)
            .ok_or(Error::MalformedLeanpcsClaim)
    }

    /// Encodes the claim: its version, `n`, the commitment, the point and the value, which is its
    /// last 24 bytes.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        self.0.encode()
    }

    /// Checks an opening proof of this claim, on a thread of the library's own: the caller's stack does
    /// not matter.
    ///
    /// # Errors
    ///
    /// - Fails when the opening proof does not verify.
    /// - Fails with [`Error::Thread`] when the verifying thread does not start.
    pub fn verify(&self, opening_proof: &[u8]) -> Result<(), Error> {
        on_own_thread(|| {
            if lean_pcs::verify(&self.0, opening_proof) {
                Ok(())
            } else {
                Err(Error::LeanpcsVerify)
            }
        })
    }
}

/// The statement of a list of claims, which keeps their order and their repeats. It does not check
/// the claims.
///
/// # Errors
///
/// Fails for no claim or more than 255.
pub fn statement(claims: &[Claim]) -> Result<Statement, Error> {
    statement_of(claims.iter())
}

pub(crate) fn statement_of<'a>(
    claims: impl ExactSizeIterator<Item = &'a Claim>,
) -> Result<Statement, Error> {
    let count = claims.len();
    lean_pcs::statement(claims.map(|claim| &claim.0)).ok_or(Error::LeanpcsClaimCount { count })
}

/// A claim's hash, which [`statement_of_hashes`] and an aggregation's merge take.
#[must_use]
pub fn claim_hash(claim: &Claim) -> ClaimHash {
    lean_pcs::claim_hash(&claim.0)
}

/// The statement of the claims whose hashes are `hashes`: [`statement`] of those claims.
///
/// # Errors
///
/// Fails for no hash or more than 255.
pub fn statement_of_hashes(hashes: &[ClaimHash]) -> Result<Statement, Error> {
    let count = hashes.len();
    lean_pcs::statement_of_hashes(hashes).ok_or(Error::LeanpcsClaimCount { count })
}

/// Checks the raw opening proofs of an aggregation, on one thread of the library's own, naming the
/// first that does not verify by its index.
pub(crate) fn verify_opening_proofs(
    leanpcs_opening_proofs: &[(Claim, Vec<u8>)],
) -> Result<(), Error> {
    if leanpcs_opening_proofs.is_empty() {
        return Ok(());
    }
    on_own_thread(|| {
        for (index, (claim, opening_proof)) in leanpcs_opening_proofs.iter().enumerate() {
            if !lean_pcs::verify(&claim.0, opening_proof) {
                return Err(Error::InvalidLeanpcsInput { index });
            }
        }
        Ok(())
    })
}
