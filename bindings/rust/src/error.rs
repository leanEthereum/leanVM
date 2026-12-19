//! The error type of every fallible operation.

use std::fmt;

use crate::vrf::Slot;
use crate::xmss::LeafIndex;

/// Why a lean-pq operation failed.
///
/// Each message is self-contained: it includes the underlying reason.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
    /// A byte encoding does not have its fixed length.
    #[error("{encoding} must be {expected} bytes, got {actual}")]
    InvalidLength {
        /// The encoding that was being decoded.
        encoding: Encoding,
        /// The only length that encoding has.
        expected: usize,
        /// The length that was supplied.
        actual: usize,
    },

    /// A pruned leanXMSS key was asked for over an empty range of leaf indices.
    #[error("leanXMSS leaf-index range from {first} to {last} is empty")]
    InvalidXmssRange {
        /// The range's first leaf index.
        first: LeafIndex,
        /// The range's last leaf index.
        last: LeafIndex,
    },

    /// Bytes handed to [`SecretKey::from_cache_bytes`](crate::xmss::SecretKey::from_cache_bytes),
    /// or read by [`SecretKey::from_cache_file`](crate::xmss::SecretKey::from_cache_file), are not
    /// this key's tree cache: a wrong length, or nodes that do not match its public key.
    #[error("not this leanXMSS key's tree cache")]
    InvalidXmssCache,

    /// The tree cache file of a key loaded by
    /// [`SecretKey::from_cache_file`](crate::xmss::SecretKey::from_cache_file) cannot be opened or
    /// read, or changed since the key was loaded.
    #[error("leanXMSS tree cache file: {reason}")]
    XmssCacheFile {
        /// The operating system's error, or the change found.
        reason: String,
    },

    /// A leanXMSS signature was asked for outside the key's range.
    #[error("leanXMSS leaf index {leaf_index} is outside the key's range")]
    XmssLeafIndex {
        /// The leaf index.
        leaf_index: LeafIndex,
    },

    /// A leanXMSS signature does not verify.
    #[error("leanXMSS signature at leaf index {leaf_index} does not verify")]
    XmssVerify {
        /// The leaf index the signature claims.
        leaf_index: LeafIndex,
    },

    /// A leanSPHINCS signature does not verify.
    #[error("leanSPHINCS signature does not verify")]
    SphincsVerify,

    /// A pruned VRF key was asked for over an empty range of slots.
    #[error("VRF slot range from {first} to {last} is empty")]
    InvalidVrfRange {
        /// The range's first slot.
        first: Slot,
        /// The range's last slot.
        last: Slot,
    },

    /// Bytes handed to [`Key::from_cache_bytes`](crate::vrf::Key::from_cache_bytes) are not this
    /// key's cache: malformed, or not leading to its root.
    #[error("not this VRF key's cache")]
    InvalidVrfCache,

    /// A VRF proof was asked for outside the key's range.
    #[error("VRF slot {slot} is outside the key's range")]
    VrfSlot {
        /// The slot.
        slot: Slot,
    },

    /// A VRF proof does not open.
    #[error("VRF proof for slot {slot} does not open under the root")]
    VrfVerify {
        /// The slot the proof was checked at.
        slot: u64,
    },

    /// The prover already runs with another thread count.
    #[error("the prover already started with {running} threads, not {threads} (0: one per physical core)")]
    SetupThreads {
        /// The thread count it started with.
        running: usize,
        /// The thread count asked for.
        threads: usize,
    },

    /// More threads were asked for than the machine runs in parallel.
    #[error("{threads} prover threads asked for, but this machine runs at most {max} in parallel")]
    TooManyThreads {
        /// The thread count asked for.
        threads: usize,
        /// The machine's parallelism.
        max: usize,
    },

    /// A raw leanXMSS signature handed to aggregation does not verify.
    #[error("leanXMSS input {index} (leaf index {leaf_index}) does not verify")]
    InvalidXmssInput {
        /// Position of the input in the leanXMSS list.
        index: usize,
        /// The leaf index the signature claims.
        leaf_index: LeafIndex,
    },

    /// A raw leanSPHINCS signature handed to aggregation does not verify.
    #[error("leanSPHINCS input {index} does not verify")]
    InvalidSphincsInput {
        /// Position of the input in the leanSPHINCS list.
        index: usize,
    },

    /// One aggregation was given more children than one proof can recurse over.
    #[error("aggregation takes at most {max} children, got {count}")]
    TooManyChildren {
        /// The number of children supplied.
        count: usize,
        /// The most children one proof accepts.
        max: usize,
    },

    /// The prover refused to aggregate, and says why.
    ///
    /// Empty input and too many signers for one proof both land here.
    #[error("aggregation failed: {reason}")]
    Aggregation {
        /// The prover's reason.
        reason: String,
    },

    /// `warm_memory` could not reserve the memory.
    #[error("cannot allocate {bytes} bytes to warm memory")]
    WarmMemory {
        /// The bytes asked for.
        bytes: usize,
    },

    /// The bytes do not start with an aggregate proof's deferred claim. A damaged proof past it is [`Error::AggregateRejected`].
    #[error("malformed aggregate: the bytes are not a leanVM aggregate proof")]
    MalformedAggregate,

    /// An aggregate proof does not prove the claims it was checked against.
    #[error("the aggregate does not prove the given claims")]
    AggregateRejected,

    /// The thread that proves or verifies an aggregate did not start.
    #[error("cannot start a thread: {reason}")]
    Thread {
        /// The operating system's reason.
        reason: String,
    },

    /// The process was forked while or after its parent started the prover or built the aggregation guest.
    #[error("this process was forked while or after its parent started the prover or built its guest: prove in the parent, or in a process started without forking")]
    ForkedAfterSetup,
}

/// A fixed-length byte encoding this crate decodes.
///
/// It names the culprit of a length error.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Encoding {
    /// A 40-byte leanXMSS public key.
    XmssPublicKey,
    /// A 32-byte leanXMSS secret key, its seed.
    XmssSecretKey,
    /// A 2264-byte leanXMSS signature.
    XmssSignature,
    /// A 40-byte leanSPHINCS public key.
    SphincsPublicKey,
    /// A 32-byte leanSPHINCS secret key, its seed.
    SphincsSecretKey,
    /// A 6772-byte leanSPHINCS signature.
    SphincsSignature,
}

impl fmt::Display for Encoding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Human names, as they read inside a length error message.
        f.write_str(match self {
            Self::XmssPublicKey => "leanXMSS public key",
            Self::XmssSecretKey => "leanXMSS secret key",
            Self::XmssSignature => "leanXMSS signature",
            Self::SphincsPublicKey => "leanSPHINCS public key",
            Self::SphincsSecretKey => "leanSPHINCS secret key",
            Self::SphincsSignature => "leanSPHINCS signature",
        })
    }
}
