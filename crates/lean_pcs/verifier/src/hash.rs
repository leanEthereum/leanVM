//! SHAKE256-320, the hash of leanPCS: its digests, the Merkle tree and the roots and openings of a proof.

use verifier::{K, MerklePath, RATE, STATE_LANES, Transcript, Tree, VerifierError, keccak_f, require};

use crate::SECURITY_BITS;

/// The bytes of a digest.
pub const DIGEST_BYTES: usize = 40;

// A collision among the digests costs `2^SECURITY_BITS` hashes.
const _: () = assert!(8 * DIGEST_BYTES == 2 * SECURITY_BITS as usize);

/// 320 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Digest(pub [u8; DIGEST_BYTES]);

impl From<[u8; DIGEST_BYTES]> for Digest {
    fn from(bytes: [u8; DIGEST_BYTES]) -> Self {
        Self(bytes)
    }
}

impl Digest {
    /// Its five 64-bit words.
    pub fn words(&self) -> [u64; DIGEST_BYTES / 8] {
        std::array::from_fn(|i| u64::from_le_bytes(self.0.as_chunks().0[i]))
    }
}

/// SHAKE256 (FIPS 202) of `data`, read to 320 bits: the sponge over Keccak-f\[1600\] in 136-byte blocks, the last
/// holding the remaining 0 to 135 bytes and the padding `0x1F ‖ 0^* ‖ 0x80`, then the first 40 bytes of the state.
pub fn shake256_320(data: &[u8]) -> Digest {
    let (blocks, tail) = data.as_chunks::<RATE>();
    let mut last = [0u8; RATE];
    last[..tail.len()].copy_from_slice(tail);
    last[tail.len()] ^= 0x1F;
    last[RATE - 1] ^= 0x80;
    let mut state = [0u64; STATE_LANES];
    for block in blocks.iter().chain([&last]) {
        for (lane, word) in state.iter_mut().zip(block.as_chunks().0) {
            *lane ^= u64::from_le_bytes(*word);
        }
        keccak_f(&mut state);
    }
    let mut digest = [0u8; DIGEST_BYTES];
    for (bytes, lane) in digest.as_chunks_mut().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    Digest(digest)
}

/// A node of the Merkle tree: the hash of its two children, left then right.
fn hash_pair(left: &Digest, right: &Digest) -> Digest {
    shake256_320([left.0, right.0].as_flattened())
}

/// A leaf of the Merkle tree: the hash of its words, little-endian.
fn hash_leaf(leaf: &[K]) -> Digest {
    shake256_320(
        leaf.iter()
            .map(|word| word.to_bytes())
            .collect::<Vec<_>>()
            .as_flattened(),
    )
}

/// One query's path in a tree of SHAKE256-320.
#[doc(hidden)]
pub type ShakePath = MerklePath<Digest>;

/// The trees of leanPCS, of SHAKE256-320. `Some` also keeps every path they open: a level's paths, one for each
/// query, in the order sampled.
pub(crate) struct ShakeTree(pub(crate) Option<Vec<Vec<ShakePath>>>);

impl Tree for ShakeTree {
    type Root = Digest;

    /// A root travels as two scalars: its first three words, then its last two and a zero word.
    fn next_root(&mut self, transcript: &mut Transcript) -> Result<Digest, VerifierError> {
        let (low, high) = (transcript.next_scalar()?, transcript.next_scalar()?);
        require(high.c2 == 0, VerifierError::MerkleRootMismatch)?;
        let words = [low.c0, low.c1, low.c2, high.c0, high.c1].map(u64::to_le_bytes);
        Ok(Digest(words.as_flattened().try_into().expect("five words")))
    }

    /// The leaves at `queries` in a tree of `2^height` leaves, authenticated against `root`, one for each query
    /// ([`Transcript::open_merkle`]).
    fn open(
        &mut self,
        transcript: &mut Transcript,
        root: Digest,
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        let opening = transcript
            .open_merkle::<Digest, DIGEST_BYTES>(root, height, queries, row_words, leaf_words, hash_leaf, hash_pair)?;
        if let Some(opened) = &mut self.0 {
            opened.push(opening.paths(queries));
        }
        Ok(opening.rows(queries))
    }
}

#[cfg(test)]
mod tests {
    use verifier::E;

    use super::*;
    use crate::{element_bytes, ood_point};

    fn transcript(proof: &[u8]) -> Transcript<'_> {
        Transcript::new(proof, verifier::Digest([0; 32]), verifier::Digest([0; 32]), true)
    }

    /// A root reads back from its two scalars, and not with a nonzero sixth word.
    #[test]
    fn a_root_is_five_words_and_a_zero_word() {
        let root = shake256_320(b"root");
        let [w0, w1, w2, w3, w4] = root.words();
        let proof = |last: u64| [E::new(w0, w1, w2).to_bytes(), E::new(w3, w4, last).to_bytes()].concat();
        assert_eq!(ShakeTree(None).next_root(&mut transcript(&proof(0))), Ok(root));
        assert_eq!(
            ShakeTree(None).next_root(&mut transcript(&proof(1))),
            Err(VerifierError::MerkleRootMismatch)
        );
    }

    /// SHAKE256 of the bytes `00 01 ..` (mod 256), read to 320 bits, from Python's `hashlib.shake_256`, on each side of
    /// a block boundary.
    const VECTORS: [(usize, &str); 6] = [
        (
            0,
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200",
        ),
        (
            1,
            "b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d546c516501a6a3c821",
        ),
        (
            135,
            "c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade07f4056bf081a1098",
        ),
        (
            136,
            "b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a757e8dbf043dac48",
        ),
        (
            137,
            "01d90952c642a5eb2a8fc9d713f843a45d7ac05132dddcb2efc9bebc27e37bcbe42130c36f354025",
        ),
        (
            300,
            "bced6f4208dce0e6bc155ae057d0589bbfa798b46c7866d107e8d14aee3a46e9a292d82d60f77802",
        ),
    ];

    #[test]
    fn shake256_320_matches_the_reference() {
        for (len, expected) in VECTORS {
            let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
            let hex: String = shake256_320(&data).0.iter().map(|byte| format!("{byte:02x}")).collect();
            assert_eq!(hex, expected, "{len} bytes");
        }
    }

    /// Pins the root over the one-byte leaves `0x00` and `0x01`, and the out-of-domain point of that root at `n = 1`.
    #[test]
    fn the_root_and_its_ood_point_are_pinned() {
        let hex = |bytes: &[u8]| bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
        let root = hash_pair(&shake256_320(&[0]), &shake256_320(&[1]));
        assert_eq!(
            hex(&root.0),
            "cfb91657fdb6811fc595cea5c2faf48aa6afa670677db0e7b54387a138d65625a90be13cba746d91"
        );
        assert_eq!(
            hex(&element_bytes(ood_point(1, &root)[0])),
            "a0466945fbc06cdd46464a539ce2cc13899000ba7624787e"
        );
    }
}
