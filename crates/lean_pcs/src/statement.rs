//! The statement of a list of claims, the 40-byte value an aggregate proof attests.

use crate::LeanPcsClaim;

/// The most claims in a statement.
pub const MAX_CLAIMS_PER_STATEMENT: usize = 64;

/// The bytes of a [`statement`].
pub const STATEMENT_BYTES: usize = 40;

/// The tag of a claim's hash in a statement.
pub const CLAIM_TAG: &[u8] = b"leanPCS-claim";

/// The tag of a statement's hash.
pub const STATEMENT_TAG: &[u8] = b"leanPCS-statement";

/// The tag then zeros to 32 bytes.
///
/// # Panics
///
/// If the tag is longer than 32 bytes.
#[doc(hidden)]
pub fn tag32(tag: &[u8]) -> [u8; 32] {
    let mut padded = [0; 32];
    padded[..tag.len()].copy_from_slice(tag);
    padded
}

/// SHAKE256-320 of `tag32(tag) || x` ([`tag32`]), so that `x` starts on a word of the hash.
fn h40(tag: &[u8], x: &[u8]) -> [u8; 40] {
    crate::shake256_320(&[&tag32(tag), x].concat()).0
}

/// The statement of `claims`, in order and with duplicates: `h40("leanPCS-statement", c_1 || ... || c_k || k)`, where
/// `c_i = h40("leanPCS-claim", claim_i.encode())` and `k` is the count, one byte. `None` for no claim or more than
/// [`MAX_CLAIMS_PER_STATEMENT`]. It does not check the claims.
pub fn statement<'a>(
    claims: impl IntoIterator<Item = &'a LeanPcsClaim, IntoIter: ExactSizeIterator>,
) -> Option<[u8; STATEMENT_BYTES]> {
    let claims = claims.into_iter();
    let count = claims.len();
    if !(1..=MAX_CLAIMS_PER_STATEMENT).contains(&count) {
        return None;
    }
    let mut input: Vec<u8> = claims.flat_map(|claim| h40(CLAIM_TAG, &claim.encode())).collect();
    input.push(count as u8);
    Some(h40(STATEMENT_TAG, &input))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Commitment, hex, shake256_320};
    use verifier::E;

    /// The claim `0x0101 || root || i || 0`: one variable, the point `i`, a zero value.
    fn claim(i: u64) -> LeanPcsClaim {
        let root = shake256_320(&[shake256_320(&[0]).0, shake256_320(&[1]).0].concat());
        LeanPcsClaim {
            commitment: Commitment { root },
            point: vec![E::new(i, 0, 0)],
            value: E::ZERO,
        }
    }

    fn claims() -> [LeanPcsClaim; 2] {
        [claim(0), claim(1)]
    }

    // Computed by an independent SHAKE256 (Python's `hashlib.shake_256`).
    #[test]
    fn known_answers() {
        let [first, second] = claims();
        assert_eq!(
            hex(&h40(b"leanPCS-claim", &first.encode())),
            "216e28a72fb4119c7f78f67d1dbfb9a99876cdd6d23eb0c23ed8823d1ad95aab3179d4f4bc221282"
        );
        assert_eq!(
            hex(&h40(b"leanPCS-claim", &second.encode())),
            "cdd49cacd9ac7d4d5c3cc55b7b597f313e79670489eeb71f043c2f60f11d71b01f110f4e5b15866d"
        );
        assert_eq!(
            hex(&statement(&[first.clone(), second.clone()]).unwrap()),
            "fbeb5dd013e4b4b471722c8991a01f47d446eee089206b2bc3217e5ad15cd5321885a84edcd6f45b"
        );
        assert_eq!(
            hex(&statement(&[second, first]).unwrap()),
            "784421a5fab121871622ba3a2b477f8bf63fddf923239fe952ec6488f3f27301450ee10f7c67c65c"
        );
        // Claims of 7, 24 and 32 variables, zero but for the version and the number of variables.
        for (n, hash) in [
            (
                7,
                "e010b498406741f08848556a0ad92911efa9b045cbcb9c4d1aa53e86607e9e39c87de616f127206a",
            ),
            (
                24,
                "4e0630e5aae8b71b748eaf8b557917dc953cee838abb9d75007f57a9eefc6a059c043fe2979d6a7e",
            ),
            (
                32,
                "3aefa646ecc35969276cf80e93659fdfe8000b2a048956f1fc6514d74e1cd7d7efec294be0081e0f",
            ),
        ] {
            let mut bytes = vec![0; crate::claim_len(n)];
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
}
