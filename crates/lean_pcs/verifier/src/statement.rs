//! The statement of a list of claims, the 40-byte value an aggregate proof attests.

use crate::PcsClaim;
use verifier::keccak_hash;

/// The most claims in a statement.
pub const MAX_CLAIMS_PER_STATEMENT: usize = 16;

/// The bytes of a [`Statement`].
pub const STATEMENT_BYTES: usize = 40;

/// The statement of a list of claims, [`statement`].
pub type Statement = [u8; STATEMENT_BYTES];

/// The tag of a claim's hash in a statement.
pub const CLAIM_TAG: &[u8] = b"leanPCS-claim";

/// The tag of a statement's hash.
pub const STATEMENT_TAG: &[u8] = b"leanPCS-statement";

/// `keccak256(tag32 || x || 0x00)` followed by the first 8 bytes of `keccak256(tag32 || x || 0x01)`, where `tag32` is
/// the tag then zeros to 32 bytes, so that `x` starts on a word of the hash.
///
/// # Panics
///
/// If the tag is longer than 32 bytes.
pub fn h40(tag: &[u8], x: &[u8]) -> [u8; 40] {
    let mut tag32 = [0; 32];
    tag32[..tag.len()].copy_from_slice(tag);
    let hash = |counter: u8| keccak_hash(&[&tag32, x, &[counter]].concat()).0;
    let mut out = [0; 40];
    out[..32].copy_from_slice(&hash(0));
    out[32..].copy_from_slice(&hash(1)[..8]);
    out
}

/// The statement of `claims`, in order and with duplicates: `h40("leanPCS-statement", c_1 || ... || c_k)`, where
/// `c_i = h40("leanPCS-claim", claim_i.encode())`. `None` for no claim or more than [`MAX_CLAIMS_PER_STATEMENT`].
///
/// It does not check the claims: [`PcsClaim::encode`] gives the bytes of a claim that [`verify`](crate::verify)
/// refuses too.
pub fn statement<'a>(claims: impl IntoIterator<Item = &'a PcsClaim, IntoIter: ExactSizeIterator>) -> Option<Statement> {
    let claims = claims.into_iter();
    if !(1..=MAX_CLAIMS_PER_STATEMENT).contains(&claims.len()) {
        return None;
    }
    let hashes: Vec<u8> = claims.flat_map(|claim| h40(CLAIM_TAG, &claim.encode())).collect();
    Some(h40(STATEMENT_TAG, &hashes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Commitment, shake256_320};
    use verifier::E;

    /// The claim `0x0101 || root || 0 || i || 0`: one variable, the point `i`, a zero answer and value.
    fn claim(i: u64) -> PcsClaim {
        let root = shake256_320(&[shake256_320(&[0]).0, shake256_320(&[1]).0].concat());
        PcsClaim {
            commitment: Commitment { root, ood: E::ZERO },
            point: vec![E::new(i, 0, 0)],
            value: E::ZERO,
        }
    }

    fn claims() -> [PcsClaim; 2] {
        [claim(0), claim(1)]
    }

    // Computed by an independent Keccak-256.
    #[test]
    fn known_answers() {
        let [first, second] = claims();
        assert_eq!(
            hex(&h40(b"leanPCS-claim", &first.encode())),
            "e492ca525574599df56ba2ddab42882716d52b8b2b78f252811a161be3214effebf6f003d733d13a"
        );
        assert_eq!(
            hex(&h40(b"leanPCS-claim", &second.encode())),
            "17c42bbb9ef3c50d2fe850a2a1c5e0b0139c00362adff0e7e1fe2534706725ff3a2509ca80f2a645"
        );
        assert_eq!(
            hex(&statement(&[first.clone(), second.clone()]).unwrap()),
            "49fe0bede534054fd55b8e441715107e6fe215c2cd3a406e14a2d3cb8d32a1e8ca1bce959d40f626"
        );
        assert_eq!(
            hex(&statement(&[second, first]).unwrap()),
            "f7ae4cbd9da1b9f93ba9b48e3d6738880b1d5f4addf78b290b1367a4934d89b9b19114b20c92ecfa"
        );
        // Claims of 7, 24 and 32 variables, zero but for the version and the number of variables.
        for (n, hash) in [
            (
                7,
                "fe4117485213d8154f80f78e11ed35da59b99ec230cc7c66820eebf084201282d2b63a9ec8974bea",
            ),
            (
                24,
                "1ffda4e41aed05b5e22559919af35e7ea396ef013a0ed2138f060ce758f5ba47dd1649a9daf61202",
            ),
            (
                32,
                "4992e6b78a21fe6db7a75187a46c2ba26832b767a921af6dab5faa0fa49d87f409316bc7cb52970e",
            ),
        ] {
            let mut bytes = vec![0; 90 + 24 * n];
            bytes[..2].copy_from_slice(&[1, n as u8]);
            assert_eq!(hex(&h40(b"leanPCS-claim", &bytes)), hash, "n = {n}");
        }
    }

    #[test]
    fn order_and_duplicates_count() {
        let [first, second] = claims();
        let both = statement(&[first.clone(), second.clone()]);
        assert_ne!(both, statement(&[second, first.clone()]));
        assert_ne!(
            statement(std::slice::from_ref(&first)),
            statement(&[first.clone(), first])
        );
    }

    #[test]
    fn the_number_of_claims_is_bounded() {
        let [first, _] = claims();
        assert_eq!(statement(&[]), None);
        assert!(statement(&vec![first.clone(); MAX_CLAIMS_PER_STATEMENT]).is_some());
        assert_eq!(statement(&vec![first; MAX_CLAIMS_PER_STATEMENT + 1]), None);
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }
}
