//! The statement of a list of claims, the 40-byte value an aggregate proof attests.

use crate::LeanPcsClaim;

/// The most claims in a statement.
pub const MAX_CLAIMS_PER_STATEMENT: usize = 16;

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

/// SHAKE256-320 ([`crate::shake256_320`]) of `tag32(tag) || x` ([`tag32`]), so that `x` starts on a word of the hash.
fn h40(tag: &[u8], x: &[u8]) -> [u8; 40] {
    crate::shake256_320(&[&tag32(tag), x].concat()).0
}

/// The statement of `claims`, in order and with duplicates: `h40("leanPCS-statement", c_1 || ... || c_k || k)`, where
/// `c_i = h40("leanPCS-claim", claim_i.encode())` and `k` is the count, one byte, so the input, `33 + 40 k` bytes,
/// never ends on a block of the hash. `None` for no claim or more than [`MAX_CLAIMS_PER_STATEMENT`].
///
/// It does not check the claims: [`LeanPcsClaim::encode`] gives the bytes of a claim that [`verify`](crate::verify)
/// refuses too.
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

    /// The claim `0x0101 || root || 0 || i || 0`: one variable, the point `i`, zeros for `ood` and `value`.
    fn claim(i: u64) -> LeanPcsClaim {
        let root = shake256_320(&[shake256_320(&[0]).0, shake256_320(&[1]).0].concat());
        LeanPcsClaim {
            commitment: Commitment { root, ood: E::ZERO },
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
            "5eb39581ed6702bfe0351b3a7b7ffa019b8ac2850af80928bdb61ed3857875914fc0b6a7120ecc13"
        );
        assert_eq!(
            hex(&h40(b"leanPCS-claim", &second.encode())),
            "5fbcf7e1f601d6677db864eb513a1e1fab67fd6565ce603514b6ed97e458b269132473a2c3794962"
        );
        assert_eq!(
            hex(&statement(&[first.clone(), second.clone()]).unwrap()),
            "e7c231278fbd573505a1dc6b740905dbe19601d092e561ea6349100f87a3c129a452ac976c344f52"
        );
        assert_eq!(
            hex(&statement(&[second, first]).unwrap()),
            "c56c57aefc96f6c4a9c4a135a3ded5a05957402a628d9e0b05c606a7c6fa610d7a75566af3cfe131"
        );
        // Claims of 7, 24 and 32 variables, zero but for the version and the number of variables.
        for (n, hash) in [
            (
                7,
                "7ca0f26bd7ccf703f167cffd56360deb89c7810bd81691514e2a7154f946e395b0d567ca0af56cbb",
            ),
            (
                24,
                "f5dc098d1f63f3ec811c2fec5269c12d62f68a895bab0a66ca1023e33f31a1c03b452f86e515abbf",
            ),
            (
                32,
                "66aaeb2da7f6a42a76641de0d552bab7572eb602cb84dbb4d6808bbe1f5675d4c0fa5de1465e8b16",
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
}
