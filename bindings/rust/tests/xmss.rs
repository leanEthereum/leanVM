//! leanXMSS keys, signatures and their byte encodings.

use lean_pq::xmss::{LeafIndex, PublicKey, SecretKey, Signature, SIGNATURE_LEN};
use lean_pq::{Encoding, Error, PUBLIC_KEY_LEN};
use proptest::collection::vec;
use proptest::prelude::*;

#[test]
fn signs_and_verifies_across_its_range_only() {
    let message = [0x42; 40];

    // A key pruned at 3 signs at the leaf indices 0 to 7.
    let key = SecretKey::pruned([1; 32], 3).unwrap();
    assert_eq!(key.leaf_indices(), 0..=7);

    for leaf_index in [0, 2, 7] {
        let signature = key.sign(&message, leaf_index).unwrap();

        // The signature carries its leaf index, and verifies under the key.
        assert_eq!(signature.leaf_index(), leaf_index);
        key.public_key().verify(&message, &signature).unwrap();
    }

    // It signs at no leaf from 8 on.
    for leaf_index in [8, LeafIndex::MAX] {
        let error = key.sign(&message, leaf_index).unwrap_err();
        assert_eq!(error, Error::XmssLeafIndex { leaf_index });
    }
}

#[test]
fn rejects_a_pruning_above_32() {
    let error = SecretKey::pruned([1; 32], 33).unwrap_err();
    assert_eq!(error, Error::InvalidXmssPruning { b: 33 });
    assert_eq!(error.to_string(), "leanXMSS pruning b = 33 is above 32");
}

#[test]
fn a_pruned_public_key_depends_on_b() {
    let key = SecretKey::pruned([1; 32], 3).unwrap();
    let longer = SecretKey::pruned([1; 32], 4).unwrap();
    assert_ne!(key.public_key(), longer.public_key());
}

#[test]
fn verify_rejects_another_message_and_another_key() {
    let key = SecretKey::pruned([2; 32], 3).unwrap();
    let other_key = SecretKey::pruned([3; 32], 3).unwrap();
    let message = [0x42; 40];
    let signature = key.sign(&message, 7).unwrap();

    // Mutation: change the message, then the key.
    //
    //     (key,       other message)  -> reject
    //     (other key, same message)   -> reject
    //
    // Both name the leaf index the signature claims.
    for (public_key, message) in [
        (key.public_key(), [0x43; 40]),
        (other_key.public_key(), message),
    ] {
        let error = public_key.verify(&message, &signature).unwrap_err();
        assert_eq!(error, Error::XmssVerify { leaf_index: 7 });
    }
}

#[test]
fn secret_key_encodes_as_its_seed() {
    let seed = [4; 32];
    let key = SecretKey::pruned(seed, 4).unwrap();

    // The encoding is the seed itself: 32 bytes, no expanded state.
    assert_eq!(key.to_bytes(), seed);

    // The seed and b rebuild the same key.
    let restored = SecretKey::pruned(key.to_bytes(), 4).unwrap();
    assert_eq!(restored.public_key(), key.public_key());
    let signature = restored.sign(&[7; 40], 9).unwrap();
    key.public_key().verify(&[7; 40], &signature).unwrap();
}

#[test]
fn key_loads_from_its_tree_cache() {
    let seed = [5; 32];
    let key = SecretKey::pruned(seed, 4).unwrap();
    let message = [0x42; 40];
    let leaf_index = 9;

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
    let other = SecretKey::pruned([6; 32], 4).unwrap().public_key();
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
    let key = SecretKey::pruned([0xab; 32], 0).unwrap();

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
        // Decoding is a plain split, so every 40-byte string round-trips exactly.
        let key = PublicKey::from_bytes(&bytes).unwrap();
        prop_assert_eq!(key.to_bytes(), bytes);
    }

    #[test]
    fn signature_bytes_round_trip(bytes in vec(any::<u8>(), SIGNATURE_LEN)) {
        // Every 2264-byte string decodes and re-encodes to itself, and its first four bytes are
        // the leaf index, big-endian.
        let signature = Signature::from_bytes(&bytes).unwrap();
        prop_assert_eq!(&signature.to_bytes()[..], &bytes[..]);
        prop_assert_eq!(signature.leaf_index(), LeafIndex::from_be_bytes(bytes[..4].try_into().unwrap()));
    }

    #[test]
    fn decoders_reject_every_other_length(len in 0..2 * SIGNATURE_LEN) {
        let bytes = vec![0; len];

        // Fixture state: each decoder accepts exactly one length.
        //
        //     public key   40
        //     secret key   32
        //     signature    2264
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
