//! leanXMSS keys, signatures and their byte encodings.

use lean_pq::xmss::{LeafIndex, PublicKey, SecretKey, Signature, SIGNATURE_LEN};
use lean_pq::{Encoding, Error, MESSAGE_LEN, PUBLIC_KEY_LEN};
use proptest::collection::vec;
use proptest::prelude::*;

#[test]
fn signs_and_verifies_across_its_range_only() {
    let message = [0x42; MESSAGE_LEN];

    // Two ranges: one across a boundary of the level the key stores, one ending at the last leaf.
    for range in [4090..=4100, LeafIndex::MAX - 3..=LeafIndex::MAX] {
        let key = SecretKey::pruned([1; 32], range.clone()).unwrap();
        assert_eq!(key.leaf_indices(), range);

        for leaf_index in [*range.start(), *range.start() + 2, *range.end()] {
            let signature = key.sign(&message, leaf_index).unwrap();

            // The signature carries its leaf index, and verifies under the key.
            assert_eq!(signature.leaf_index(), leaf_index);
            key.public_key().verify(&message, &signature).unwrap();
        }

        // Just outside the range, on either side, the key does not sign.
        for leaf_index in [range.start().checked_sub(1), range.end().checked_add(1)] {
            let Some(leaf_index) = leaf_index else {
                continue;
            };
            let error = key.sign(&message, leaf_index).unwrap_err();
            assert_eq!(error, Error::XmssLeafIndex { leaf_index });
        }
    }
}

#[test]
fn rejects_an_empty_range() {
    #[allow(clippy::reversed_empty_ranges)]
    let error = SecretKey::pruned([1; 32], 8..=7).unwrap_err();
    assert_eq!(error, Error::InvalidXmssRange { first: 8, last: 7 });
    assert_eq!(
        error.to_string(),
        "leanXMSS leaf-index range from 8 to 7 is empty"
    );
}

#[test]
fn a_pruned_public_key_depends_on_the_range() {
    let key = SecretKey::pruned([1; 32], 0..=7).unwrap();
    let longer = SecretKey::pruned([1; 32], 0..=8).unwrap();
    assert_ne!(key.public_key(), longer.public_key());
}

#[test]
fn verify_rejects_another_message_and_another_key() {
    let key = SecretKey::pruned([2; 32], 0..=7).unwrap();
    let other_key = SecretKey::pruned([3; 32], 0..=7).unwrap();
    let message = [0x42; MESSAGE_LEN];
    let signature = key.sign(&message, 7).unwrap();

    // Mutation: change the message, then the key.
    //
    //     (key,       other message)  -> reject
    //     (other key, same message)   -> reject
    //
    // Both name the leaf index the signature claims.
    for (public_key, message) in [
        (key.public_key(), [0x43; MESSAGE_LEN]),
        (other_key.public_key(), message),
    ] {
        let error = public_key.verify(&message, &signature).unwrap_err();
        assert_eq!(error, Error::XmssVerify { leaf_index: 7 });
    }
}

#[test]
fn secret_key_encodes_as_its_seed() {
    let seed = [4; 32];
    let key = SecretKey::pruned(seed, 0..=15).unwrap();

    // The encoding is the seed itself: 32 bytes, no expanded state.
    assert_eq!(key.to_bytes(), seed);

    // The seed and the range regenerate the same key, which signs verifiably.
    let restored = SecretKey::pruned(key.to_bytes(), key.leaf_indices()).unwrap();
    assert_eq!(restored.public_key(), key.public_key());
    let signature = restored.sign(&[7; MESSAGE_LEN], 9).unwrap();
    key.public_key()
        .verify(&[7; MESSAGE_LEN], &signature)
        .unwrap();
}

#[test]
fn key_loads_from_its_tree_cache() {
    let seed = [5; 32];
    let key = SecretKey::pruned(seed, 4000..=4200).unwrap();
    let message = [0x42; MESSAGE_LEN];
    let leaf_index = 4100;

    // The cache holds the range and one level of the tree.
    let cache = key.cache_to_bytes();
    let loaded = SecretKey::from_cache_bytes(seed, &key.public_key(), &cache).unwrap();

    // The loaded key is the same key: same public key, same range, same cache, same signature.
    assert_eq!(loaded.public_key(), key.public_key());
    assert_eq!(loaded.leaf_indices(), key.leaf_indices());
    assert_eq!(loaded.cache_to_bytes(), cache);
    let signature = loaded.sign(&message, leaf_index).unwrap();
    assert_eq!(signature, key.sign(&message, leaf_index).unwrap());
    key.public_key().verify(&message, &signature).unwrap();

    // A truncated cache, a tampered one, or another key's is refused.
    let mut tampered = cache.clone();
    *tampered.last_mut().unwrap() ^= 1;
    let other = SecretKey::pruned([6; 32], 4000..=4200)
        .unwrap()
        .public_key();
    for (public_key, bytes) in [
        (key.public_key(), &cache[1..]),
        (key.public_key(), &tampered[..]),
        (other, &cache[..]),
    ] {
        assert_eq!(
            SecretKey::from_cache_bytes(seed, &public_key, bytes).unwrap_err(),
            Error::InvalidXmssCache
        );
    }
}

#[test]
fn debug_output_never_contains_the_seed() {
    let key = SecretKey::pruned([0xab; 32], 0..=0).unwrap();

    // The rendering is exactly the public key and an elision marker: nothing else.
    //
    //     SecretKey { public_key: PublicKey(..), .. }
    let public_key = key.public_key();
    assert_eq!(
        format!("{key:?}"),
        format!("SecretKey {{ public_key: {public_key:?}, .. }}")
    );
}

proptest! {
    #[test]
    fn public_key_bytes_round_trip(bytes in any::<[u8; PUBLIC_KEY_LEN]>()) {
        // Decoding is a plain split, so every 36-byte string round-trips exactly.
        let key = PublicKey::from_bytes(&bytes).unwrap();
        prop_assert_eq!(key.to_bytes(), bytes);
    }

    #[test]
    fn signature_bytes_round_trip(bytes in vec(any::<u8>(), SIGNATURE_LEN)) {
        // Every 1894-byte string decodes, and re-encodes to itself.
        let signature = Signature::from_bytes(&bytes).unwrap();
        prop_assert_eq!(&signature.to_bytes()[..], &bytes[..]);

        // Layout: the leaf index is the first 4 bytes, little-endian.
        let leaf_index = LeafIndex::from_le_bytes(bytes[..4].try_into().unwrap());
        prop_assert_eq!(signature.leaf_index(), leaf_index);
    }

    #[test]
    fn decoders_reject_every_other_length(len in 0..2 * SIGNATURE_LEN) {
        let bytes = vec![0; len];

        // Fixture state: each decoder accepts exactly one length.
        //
        //     public key   36
        //     secret key   32
        //     signature    1894
        // A 32-byte secret key is left undecoded: decoding it builds the whole tree.
        let secret_key = (len != 32).then(|| SecretKey::from_bytes(&bytes).err()).flatten();
        let cases = [
            (Encoding::XmssPublicKey, PUBLIC_KEY_LEN, PublicKey::from_bytes(&bytes).err()),
            (Encoding::XmssSecretKey, 32, secret_key),
            (Encoding::XmssSignature, SIGNATURE_LEN, Signature::from_bytes(&bytes).err()),
        ];
        for (encoding, expected, error) in cases {
            // Any other length fails, and the error names all three facts.
            if len != expected {
                let error = error.unwrap();
                prop_assert_eq!(
                    &error,
                    &Error::InvalidLength { encoding, expected, actual: len }
                );
                prop_assert_eq!(
                    error.to_string(),
                    format!("{encoding} must be {expected} bytes, got {len}")
                );
            }
        }
    }
}
