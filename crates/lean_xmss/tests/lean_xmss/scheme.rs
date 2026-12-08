use lean_xmss::internals::*;
use lean_xmss::*;
use rand::{Rng, SeedableRng, rngs::StdRng};

fn test_message() -> Message {
    std::array::from_fn(|i| (i * 3 + 7) as u8)
}

fn pruned(seed: &SecretKey, leaf_indices: std::ops::RangeInclusive<LeafIndex>) -> LeanXmssExpandedSecretKey {
    LeanXmssExpandedSecretKey::pruned(seed, leaf_indices).unwrap()
}

/// A pruned key signs at every leaf index of its range: for one leaf, for ranges that end inside subtrees
/// and span one or three of them, and at both ends of the tree. The leaf index rides the signature, so
/// the verifier hashes at it: moved to a neighbour, or the message changed, the signature no longer verifies.
/// Nor does it with one byte flipped in a chain value, in the first or the last path node, or in the public
/// key: the root's first or last byte, or the public parameter.
#[test]
fn pruned_key_signs_and_verifies_in_its_range() {
    let message = test_message();
    for (k, leaf_indices) in [
        7..=7,
        0..=2,
        1018..=1022,
        0x1_03f0..=0x1_0810,
        u32::MAX - 300..=u32::MAX,
    ]
    .into_iter()
    .enumerate()
    {
        let sk = pruned(&[k as u8; SECRET_KEY_LEN], leaf_indices.clone());
        let pk = sk.public_key();
        assert_eq!(sk.leaf_indices(), leaf_indices);
        let (first, last) = (*leaf_indices.start(), *leaf_indices.end());
        for leaf_index in [first, first + (last - first) / 2, last] {
            let signature = sign(&sk, &message, leaf_index);
            assert!(verify(&pk, &message, &signature), "{leaf_indices:?} at {leaf_index}");
            assert_eq!(sign(&sk, &message, leaf_index), signature, "signing is deterministic");
            let mut bytes = signature.to_bytes();
            assert_eq!(LeanXmssSignature::from_bytes(&bytes), signature);
            bytes[..4].copy_from_slice(&(leaf_index ^ 1).to_le_bytes());
            assert!(!verify(&pk, &message, &LeanXmssSignature::from_bytes(&bytes)));
            let mut other_message = message;
            other_message[0] ^= 1;
            assert!(!verify(&pk, &other_message, &signature));
            for at in [4 + RANDOMIZER_LEN, SIG_SIZE - LOG_LIFETIME * N, SIG_SIZE - 1] {
                let mut bytes = signature.to_bytes();
                bytes[at] ^= 1;
                let flipped = LeanXmssSignature::from_bytes(&bytes);
                assert!(!verify(&pk, &message, &flipped), "signature byte {at}");
            }
            for at in [0, N - 1, N] {
                let mut bytes = pk.to_bytes();
                bytes[at] ^= 1;
                let flipped = LeanXmssPublicKey::from_bytes(&bytes);
                assert!(!verify(&flipped, &message, &signature), "public key byte {at}");
            }
        }
    }
    assert!(
        LeanXmssExpandedSecretKey::pruned(&[0; SECRET_KEY_LEN], std::ops::RangeInclusive::new(5, 4)).is_none(),
        "an empty range"
    );
}

/// A pruned key signs at no leaf index outside its range.
#[test]
#[should_panic(expected = "outside the pruned key's range")]
fn pruned_key_does_not_sign_outside_its_range() {
    sign(&pruned(&[0; SECRET_KEY_LEN], 3..=5), &test_message(), 6);
}

/// One seed pruned to two overlapping ranges gives two public parameters, neither the specification's key's, and
/// two roots, and a signature of one key, at a leaf index of both, does not verify under the other.
#[test]
fn pruned_keys_of_one_seed_have_their_own_parameters() {
    let (seed, message) = ([4; SECRET_KEY_LEN], test_message());
    let (sk, other) = (pruned(&seed, 0..=3), pruned(&seed, 2..=5));
    let (pk, other_pk) = (sk.public_key(), other.public_key());
    let params = [
        *pk_public_param(&pk),
        *pk_public_param(&other_pk),
        public_param(&scheme_seed(&seed), &(0..=LeafIndex::MAX)),
    ];
    assert!(params[0] != params[1] && params[0] != params[2] && params[1] != params[2]);
    assert_ne!(pk.to_bytes()[..N], other_pk.to_bytes()[..N]);
    let signature = sign(&sk, &message, 3);
    assert!(verify(&pk, &message, &signature));
    assert!(!verify(&other_pk, &message, &signature));
}

/// A pruned key's surrogate nodes are the specification's: the public keys that an independent Python implementation of
/// `doc/lean_xmss`, "Pruned keys" included, gives for the seed `[k; 32]` over each range.
#[test]
fn pruned_public_keys_match_the_specification() {
    let leaf_indices = [7..=7, 0..=2, 1020..=1030, u32::MAX - 2..=u32::MAX];
    let public_keys = [
        "5a48ef665f6d93399677c0f94700c108f92bcb1bfd56eea65f99021dfcdd099304b65d1f",
        "5b326be67b2ef68377011b459ab5c40c12ae94076c89f3aa81a8731e74b7059428b95075",
        "c9035f88f4f138692c4913af9daee3be81a759400543dcc4e78e4cd64049b55f5ca7ae6c",
        "3e671c16281ed8587f2591617245d6c20e10ccc646120329be2aea458223326c0a79c45f",
    ];
    for (k, (leaf_indices, public_key)) in leaf_indices.into_iter().zip(public_keys).enumerate() {
        let hex = |bytes: [u8; PUB_KEY_SIZE]| bytes.map(|byte| format!("{byte:02x}")).concat();
        let pk = pruned(&[k as u8; SECRET_KEY_LEN], leaf_indices.clone()).public_key();
        assert_eq!(hex(pk.to_bytes()), public_key, "{leaf_indices:?}");
    }
}

/// A pruned key loaded from its cache signs as the original.
#[test]
fn cache_round_trip() {
    let seed = [2; SECRET_KEY_LEN];
    let leaf_indices = 1000..=3100;
    let sk = pruned(&seed, leaf_indices.clone());
    let pk = sk.public_key();
    let bytes = sk.cache_to_bytes();
    let loaded = LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &bytes).unwrap();
    assert_eq!(loaded.public_key(), pk);
    assert_eq!(loaded.leaf_indices(), leaf_indices);
    assert_eq!(loaded.cache_to_bytes(), bytes);
    for leaf_index in [1000, 2047, 3100] {
        assert_eq!(
            sign(&loaded, &test_message(), leaf_index),
            sign(&sk, &test_message(), leaf_index)
        );
    }
    for cut in [&bytes[1..], &bytes[8..], &bytes[..bytes.len() - 1], &bytes[..7], &[]] {
        assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, cut).is_none());
    }
    // So is a node more than the range has, which no parent reads.
    let longer = [&bytes[..], &[0; N]].concat();
    assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &longer).is_none());

    // Tampered bytes are refused: each end of the range, moved by 1 or by 256 under the same node, and each of
    // the four nodes.
    assert_eq!(bytes.len(), 8 + 4 * N);
    for at in [0, 1, 4, 5, 8, 8 + N, 8 + 2 * N, bytes.len() - 1] {
        let mut tampered = bytes.clone();
        tampered[at] ^= 1;
        assert!(
            LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &tampered).is_none(),
            "byte {at}"
        );
    }
    // So is a range whose ends are swapped.
    let swapped = [&bytes[4..8], &bytes[..4], &bytes[8..]].concat();
    assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &swapped).is_none());
    // So are these nodes under the specification's range, every leaf index.
    let whole = [&0u32.to_le_bytes()[..], &u32::MAX.to_le_bytes(), &bytes[8..]].concat();
    assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &whole).is_none());
    // So is another key's cache.
    let other_pk = pruned(&[9; 32], leaf_indices).public_key();
    assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &other_pk, &bytes).is_none());
}

/// The address layout, `P | A` filling 32 bytes, and `Th` as the leanVM hash of `P | A | M`, a value in its slot.
#[test]
fn address_layout() {
    let tw = tweak(TWEAK_NODE, 0x12, 0x89abcdef).step(5);
    assert_eq!(
        address(&tw),
        [0xef, 0xcd, 0xab, 0x89, 0, 0, 0x12, 0, 0, 0, 0xa3, 0, 0, 0]
    );
    let pp: PublicParam = std::array::from_fn(|i| i as u8 + 1);
    let value = [9u8; N];
    let input = [&pp[..], &address(&tw), &value, &[0; SLOT_LEN - N]].concat();
    assert_eq!(input.len(), 64);
    assert_eq!(th(&pp, &tw, &slot(&value))[..], keccak256::hash(&input)[..N]);
}

/// Detect changes to the encoding predicate through its grinding cost.
#[test]
#[ignore]
fn encoding_grinding_bits() {
    let n = 1 << 26;
    let mut rng = StdRng::seed_from_u64(0);
    let hits = (0..n).filter(|_| codeword(&rng.random()).is_some()).count();
    let bits = (n as f64 / hits as f64).log2();
    println!("Average grinding bits: {bits:.1}");
    assert!((16.5..17.5).contains(&bits), "grinding cost moved: {bits:.2} bits");
}
