//! The claims an aggregate proof attests, and their byte form.

use lean_sphincs::LeanSphincsPublicKey;
use lean_xmss::LeanXmssPublicKey;

/// One leanXMSS claim: a pubkey, and the message it signed at whatever leaf index its
/// signature carries.
pub type LeanXmssClaim = (LeanXmssPublicKey, lean_xmss::Message);

/// One leanSPHINCS claim: a pubkey, the message it signed, and the Keccak-256 of that signature's bytes
/// ([`lean_sphincs::LeanSphincsSignature::hash`]).
pub type LeanSphincsClaim = (LeanSphincsPublicKey, lean_sphincs::Message, [u8; 32]);

/// What an aggregate proof proves: every claim of two lists, one of leanXMSS `(pubkey, message)` and one of
/// leanSPHINCS `(pubkey, message, signature hash)`, had a valid signature, and, optionally, a commitment is the root
/// of a well-formed matrix of blobs (`lean_da::BlobMatrix`).
///
/// Each list is strictly sorted (so without duplicates), and may be empty.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AggregateClaims {
    pub lean_xmss: Vec<LeanXmssClaim>,
    pub lean_sphincs: Vec<LeanSphincsClaim>,
    /// `None` for no blobs.
    pub da_commitment: Option<[u8; 32]>,
}

/// Which covered claims an aggregation proves.
#[derive(Clone, Copy, Debug)]
pub enum OutputClaims<'a> {
    /// Every covered signature claim. The DA root is `blobs`' if any, otherwise the first
    /// child's that has one, otherwise none.
    All,
    /// Exactly these, each covered by the inputs, each list strictly sorted.
    Only(&'a AggregateClaims),
}

// Decoding is canonical: it rejects any other flag and trailing bytes. Order is kept, sorted or not.

const _: () = assert!(lean_xmss::PUB_KEY_SIZE == 32 && lean_sphincs::PUB_KEY_SIZE == 32);
const _: () = assert!(lean_xmss::MESSAGE_LEN == 32 && lean_sphincs::MESSAGE_LEN == 32);

fn encode_claims<C, const W: usize>(out: &mut Vec<u8>, claims: &[C], words: impl Fn(&C) -> [[u8; 32]; W]) {
    out.extend((claims.len() as u64).to_le_bytes());
    for claim in claims {
        out.extend(words(claim).as_flattened());
    }
}

/// Reads a count and that many claims of `W` 32-byte words off the front of `bytes`. A forged count allocates nothing.
fn decode_claims<C, const W: usize>(bytes: &mut &[u8], claim: impl Fn(&[[u8; 32]; W]) -> C) -> Option<Vec<C>> {
    let (count, rest) = bytes.split_first_chunk::<8>()?;
    let count = usize::try_from(u64::from_le_bytes(*count)).ok()?;
    let (claims, rest) = rest.split_at_checked(count.checked_mul(32 * W)?)?;
    *bytes = rest;
    let claims = claims.as_chunks::<32>().0.as_chunks::<W>().0;
    Some(claims.iter().map(claim).collect())
}

impl AggregateClaims {
    /// The number of signature claims, not of distinct signers: a pubkey may sign
    /// several messages.
    pub fn num_signature_claims(&self) -> usize {
        self.lean_xmss.len() + self.lean_sphincs.len()
    }

    /// Encode claims, which [`Self::from_bytes`] reads back: for leanXMSS, a little-endian `u64` count and that
    /// many 32-byte pubkey, 32-byte message pairs; for leanSPHINCS, the same with a 32-byte signature hash after
    /// each message; then `0`, or `1` and the 32-byte DA root.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        encode_claims(&mut out, &self.lean_xmss, |(pk, message)| [pk.to_bytes(), *message]);
        encode_claims(&mut out, &self.lean_sphincs, |(pk, message, sig_hash)| {
            [pk.to_bytes(), *message, *sig_hash]
        });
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
        let lean_xmss = decode_claims(&mut bytes, |[pk, message]| {
            (LeanXmssPublicKey::from_bytes(pk), *message)
        })?;
        let lean_sphincs = decode_claims(&mut bytes, |[pk, message, sig_hash]| {
            (LeanSphincsPublicKey::from_bytes(pk), *message, *sig_hash)
        })?;
        let da_commitment = match bytes {
            [0] => None,
            [1, root @ ..] => Some(<[u8; 32]>::try_from(root).ok()?),
            _ => return None,
        };
        Some(Self {
            lean_xmss,
            lean_sphincs,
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
            lean_xmss: vec![(LeanXmssPublicKey::from_bytes(&[1; 32]), [2; 32])],
            lean_sphincs: vec![(LeanSphincsPublicKey::from_bytes(&[3; 32]), [4; 32], [6; 32])],
            da_commitment: Some([5; 32]),
        };
        let bytes = claims.to_bytes();
        assert_eq!(bytes.len(), (8 + 64) + (8 + 96) + 1 + 32);
        let decoded = AggregateClaims::from_bytes(&bytes).unwrap();
        assert_eq!(decoded.to_bytes(), bytes);
        assert!(AggregateClaims::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        assert!(AggregateClaims::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none());
        let mut flag = bytes;
        flag[(8 + 64) + (8 + 96)] = 2;
        assert!(AggregateClaims::from_bytes(&flag).is_none());
    }
}
