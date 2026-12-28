//! Why [`aggregate`](super::aggregate) made no proof.

/// Why [`aggregate`](super::aggregate) made no proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggregateError {
    /// The request is inconsistent: too many children, a raw leanPCS statement of more than 16 claims, a merge of an
    /// empty list, of more than 255 claims or of statements no child publishes, a node past the size budget, a rate out
    /// of range, nothing to publish, or [`OutputClaims::Only`](super::OutputClaims::Only) asking for lists that are not
    /// strictly sorted, or for a claim or DA root the inputs do not cover. The message says which.
    InvalidInput(&'static str),
    /// A raw signature is one the native verifier refuses.
    InvalidSignature,
    /// A raw leanPCS opening proof is one the native verifier refuses.
    InvalidOpeningProof,
    /// A child is invalid: its claim lists are not strictly sorted, or its deferred value is not the one its point
    /// gives. Other invalid children make proving fail ([`Self::ProvingFailed`]).
    InvalidChild,
    /// No proof was made: a child that passed the checks above is invalid, the node is too large for one proof, or a
    /// proof-of-work search finds no nonce.
    ProvingFailed,
}

impl std::fmt::Display for AggregateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidInput(reason) => write!(f, "invalid input: {reason}"),
            Self::InvalidSignature => write!(f, "a raw signature is invalid"),
            Self::InvalidOpeningProof => write!(f, "a raw leanPCS opening proof is invalid"),
            Self::InvalidChild => write!(f, "a child is invalid"),
            Self::ProvingFailed => write!(f, "proving failed"),
        }
    }
}

impl std::error::Error for AggregateError {}
