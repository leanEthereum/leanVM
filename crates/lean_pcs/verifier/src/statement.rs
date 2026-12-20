//! The statement of a list of claims, the 40-byte value an aggregate proof attests.

use crate::PcsClaim;
use verifier::keccak_hash;

/// The most claims in a statement.
pub const MAX_CLAIMS_PER_STATEMENT: usize = 256;

/// The bytes of a [`Statement`].
pub const STATEMENT_BYTES: usize = 40;

/// The statement of a list of claims, [`statement`].
pub type Statement = [u8; STATEMENT_BYTES];

/// `keccak256(tag || x || 0x00)` followed by the first 8 bytes of `keccak256(tag || x || 0x01)`.
pub fn h40(tag: &[u8], x: &[u8]) -> [u8; 40] {
    let hash = |counter: u8| keccak_hash(&[tag, x, &[counter]].concat()).0;
    let mut out = [0; 40];
    out[..32].copy_from_slice(&hash(0));
    out[32..].copy_from_slice(&hash(1)[..8]);
    out
}

/// The statement of `claims`, in order and with duplicates: `h40("leanPCS-statement", c_1 || ... || c_k)`, where
/// `c_i = h40("leanPCS-claim", claim_i.encode())`. `None` for no claim or more than [`MAX_CLAIMS_PER_STATEMENT`].
pub fn statement(claims: &[PcsClaim]) -> Option<Statement> {
    if claims.is_empty() || claims.len() > MAX_CLAIMS_PER_STATEMENT {
        return None;
    }
    let hashes: Vec<u8> = claims
        .iter()
        .flat_map(|claim| h40(b"leanPCS-claim", &claim.encode()))
        .collect();
    Some(h40(b"leanPCS-statement", &hashes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Commitment, Digest};
    use verifier::E;

    fn claim(root_first: u8, ood: [u64; 3], point: &[[u64; 3]], value: [u64; 3]) -> PcsClaim {
        let element = |[c_0, c_1, c_2]: [u64; 3]| E::new(c_0, c_1, c_2);
        PcsClaim {
            commitment: Commitment {
                root: Digest(std::array::from_fn(|i| root_first + i as u8)),
                ood: element(ood),
            },
            point: point.iter().map(|&x| element(x)).collect(),
            value: element(value),
        }
    }

    fn claims() -> [PcsClaim; 2] {
        [
            claim(0, [1, 2, 3], &[[4, 5, 6], [7, 8, 9]], [10, 11, 12]),
            claim(0xa0, [13, 14, 15], &[[16, 17, 18]], [19, 20, 21]),
        ]
    }

    // Computed by an independent Keccak-256.
    #[test]
    fn known_answers() {
        assert_eq!(
            hex(&h40(b"tag", b"abc")),
            "760f8d1f872660ed13556f7973abab240ca44730cdcc75c2e734e79d649560d29459b69a2ce8e0e5"
        );
        let [first, second] = claims();
        assert_eq!(
            hex(&h40(b"leanPCS-claim", &first.encode())),
            "7f89198d212f189c550794b5f2e06f6f9a73a8d62d9ac2bd53ff0aca6ad4b80557dbe0f4a3465ca1"
        );
        assert_eq!(
            hex(&statement(std::slice::from_ref(&first)).unwrap()),
            "2b9230e7b1909e6cc76f34cd053f0fd056232793a124bb54ce19d1e9342f5a8c88f477ea2d36f548"
        );
        assert_eq!(
            hex(&statement(&[first, second]).unwrap()),
            "0264bb4d6693799472cb6a0e09e1bd7538fad9a82d756e34c721091365e4dd2df799fa97fc27d4ab"
        );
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
