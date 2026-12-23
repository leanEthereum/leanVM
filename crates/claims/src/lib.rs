//! The claims an aggregate proof attests, and their byte form.

use lean_sphincs::LeanSphincsPublicKey;
use lean_xmss::LeanXmssPublicKey;

/// One leanXMSS claim: a pubkey, and the message it signed at whatever leaf index its
/// signature carries.
pub type LeanXmssClaim = (LeanXmssPublicKey, lean_xmss::Message);

/// One leanSPHINCS claim: a pubkey, and the message it signed.
pub type LeanSphincsClaim = (LeanSphincsPublicKey, lean_sphincs::Message);

/// The statement of a list of leanPCS claims (`lean_pcs_verifier::statement`).
pub type LeanPcsStatement = [u8; 40];

/// The claims of an aggregate proof. It proves that every `(pubkey, message)` claim of two lists, one of leanXMSS and
/// one of leanSPHINCS, had a valid signature, and, optionally, that a commitment is the root of a well-formed matrix of
/// blobs (`lean_da::BlobMatrix`).
///
/// It also carries a list of leanPCS statements: the proof attests that each is the statement
/// (`lean_pcs_verifier::statement`) of a list of claims that all had a valid opening.
///
/// Each list is strictly sorted (so without duplicates), and may be empty.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AggregateClaims {
    pub lean_xmss: Vec<LeanXmssClaim>,
    pub lean_sphincs: Vec<LeanSphincsClaim>,
    pub lean_pcs: Vec<LeanPcsStatement>,
    /// `None` for no blobs.
    pub da_commitment: Option<[u8; 32]>,
}

/// Which covered claims an aggregation proves.
#[derive(Clone, Copy, Debug)]
pub enum OutputClaims<'a> {
    /// Every covered signature claim and leanPCS statement. The DA root is `blobs`' if any, otherwise the first
    /// child's that has one, otherwise none.
    All,
    /// Exactly these, each covered by the inputs, each list strictly sorted.
    Only(&'a AggregateClaims),
}

// Decoding is canonical: it rejects any other flag and trailing bytes. Order is kept, sorted or not.

fn encode_claims<K, const P: usize, const M: usize>(
    out: &mut Vec<u8>,
    claims: &[(K, [u8; M])],
    pk_bytes: impl Fn(&K) -> [u8; P],
) {
    out.extend((claims.len() as u64).to_le_bytes());
    for (pk, message) in claims {
        out.extend(pk_bytes(pk));
        out.extend(message);
    }
}

/// Reads a count and that many `(pubkey, message)` pairs off the front of `bytes`. A forged count allocates nothing.
fn decode_claims<K, const P: usize, const M: usize>(
    bytes: &mut &[u8],
    pk: impl Fn(&[u8; P]) -> K,
) -> Option<Vec<(K, [u8; M])>> {
    let (count, rest) = bytes.split_first_chunk::<8>()?;
    let count = usize::try_from(u64::from_le_bytes(*count)).ok()?;
    let (pairs, rest) = rest.split_at_checked(count.checked_mul(P + M)?)?;
    *bytes = rest;
    let pair = |pair: &[u8]| {
        let (key, message) = pair.split_first_chunk::<P>().unwrap();
        (pk(key), message.try_into().unwrap())
    };
    Some(pairs.chunks_exact(P + M).map(pair).collect())
}

fn encode_statements(out: &mut Vec<u8>, statements: &[LeanPcsStatement]) {
    out.extend((statements.len() as u64).to_le_bytes());
    out.extend(statements.iter().flatten());
}

/// Reads a count and that many 40-byte items off the front of `bytes`. A forged count allocates nothing.
fn decode_statements(bytes: &mut &[u8]) -> Option<Vec<LeanPcsStatement>> {
    let (count, rest) = bytes.split_first_chunk::<8>()?;
    let count = usize::try_from(u64::from_le_bytes(*count)).ok()?;
    let (items, rest) = rest.split_at_checked(count.checked_mul(40)?)?;
    *bytes = rest;
    Some(items.as_chunks().0.to_vec())
}

impl AggregateClaims {
    /// The number of `(pubkey, message)` claims, not of distinct signers: a pubkey may sign
    /// several messages.
    pub fn num_signature_claims(&self) -> usize {
        self.lean_xmss.len() + self.lean_sphincs.len()
    }

    /// Encode claims, which [`Self::from_bytes`] reads back: for leanXMSS, then leanSPHINCS, a little-endian `u64`
    /// count and that many pubkey ([`lean_xmss::PUB_KEY_SIZE`] or [`lean_sphincs::PUB_KEY_SIZE`] bytes) and message
    /// ([`lean_xmss::MESSAGE_LEN`] or [`lean_sphincs::MESSAGE_LEN`] bytes) pairs; then for the leanPCS statements, a
    /// count and that many 40-byte items; then `0`, or `1` and the 32-byte DA root.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        encode_claims(&mut out, &self.lean_xmss, LeanXmssPublicKey::to_bytes);
        encode_claims(&mut out, &self.lean_sphincs, LeanSphincsPublicKey::to_bytes);
        encode_statements(&mut out, &self.lean_pcs);
        match self.da_commitment {
            None => out.push(0),
            Some(root) => {
                out.push(1);
                out.extend(root);
            }
        }
        out
    }

    /// Decode claims, `None` if the bytes are not exactly one encoding.
    pub fn from_bytes(mut bytes: &[u8]) -> Option<Self> {
        let lean_xmss = decode_claims(&mut bytes, LeanXmssPublicKey::from_bytes)?;
        let lean_sphincs = decode_claims(&mut bytes, LeanSphincsPublicKey::from_bytes)?;
        let lean_pcs = decode_statements(&mut bytes)?;
        let da_commitment = match bytes {
            [0] => None,
            [1, root @ ..] => Some(<[u8; 32]>::try_from(root).ok()?),
            _ => return None,
        };
        Some(Self {
            lean_xmss,
            lean_sphincs,
            lean_pcs,
            da_commitment,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_round_trip_and_decode_canonically() {
        let claims = AggregateClaims {
            lean_xmss: vec![(
                LeanXmssPublicKey::from_bytes(&[1; lean_xmss::PUB_KEY_SIZE]),
                [2; lean_xmss::MESSAGE_LEN],
            )],
            lean_sphincs: vec![(
                LeanSphincsPublicKey::from_bytes(&[3; lean_sphincs::PUB_KEY_SIZE]),
                [4; lean_sphincs::MESSAGE_LEN],
            )],
            lean_pcs: vec![[6; 40], [7; 40]],
            da_commitment: Some([5; 32]),
        };
        let bytes = claims.to_bytes();
        let lists = 3 * 8
            + 2 * 40
            + lean_xmss::PUB_KEY_SIZE
            + lean_xmss::MESSAGE_LEN
            + lean_sphincs::PUB_KEY_SIZE
            + lean_sphincs::MESSAGE_LEN;
        assert_eq!(bytes.len(), lists + 1 + 32);
        let decoded = AggregateClaims::from_bytes(&bytes).unwrap();
        assert_eq!(decoded.to_bytes(), bytes);
        assert!(AggregateClaims::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        assert!(AggregateClaims::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none());
        // A forged count allocates nothing.
        let mut forged = bytes.clone();
        let count_at = 8 + lean_xmss::PUB_KEY_SIZE + lean_xmss::MESSAGE_LEN;
        forged[count_at..count_at + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(AggregateClaims::from_bytes(&forged).is_none());
        // The leanPCS list's: a count whose byte length overflows, and one past the bytes.
        let pcs_count_at = lists - 2 * 40 - 8;
        assert_eq!(bytes[pcs_count_at..pcs_count_at + 8], 2u64.to_le_bytes());
        for count in [u64::MAX, 1 << 40] {
            let mut forged = bytes.clone();
            forged[pcs_count_at..pcs_count_at + 8].copy_from_slice(&count.to_le_bytes());
            assert!(AggregateClaims::from_bytes(&forged).is_none());
        }
        let mut flag = bytes;
        flag[lists] = 2;
        assert!(AggregateClaims::from_bytes(&flag).is_none());
    }
}
