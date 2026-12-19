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
/// the verifier hashes at it: moved to a neighbour, or the message changed, the signature does not verify.
/// Nor does it with one bit flipped in the randomizer, the first or the last chain value, the first or the last path
/// node, or in the public key: the public parameter, or the root's first or last byte.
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
            bytes[..4].copy_from_slice(&(leaf_index ^ 1).to_be_bytes());
            assert!(!verify(&pk, &message, &LeanXmssSignature::from_bytes(&bytes)));
            let mut other_message = message;
            other_message[0] ^= 1;
            assert!(!verify(&pk, &other_message, &signature));
            let chains = 4 + RANDOMIZER_LEN;
            let path = SIG_SIZE - LOG_LIFETIME * N;
            for at in [4, chains - 1, chains, path - 1, path, SIG_SIZE - 1] {
                let mut bytes = signature.to_bytes();
                bytes[at] ^= 1;
                let flipped = LeanXmssSignature::from_bytes(&bytes);
                assert!(!verify(&pk, &message, &flipped), "signature byte {at}");
            }
            for at in [0, N, PUB_KEY_SIZE - 1] {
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
        key_values(&seed, &(0..=LeafIndex::MAX)).0,
    ];
    assert!(params[0] != params[1] && params[0] != params[2] && params[1] != params[2]);
    assert_ne!(pk.to_bytes()[N..], other_pk.to_bytes()[N..]);
    let signature = sign(&sk, &message, 3);
    assert!(verify(&pk, &message, &signature));
    assert!(!verify(&other_pk, &message, &signature));
}

/// A pruned key's public keys, surrogate nodes included, for the seed `[k; 32]` over each range: pinned.
#[test]
fn pruned_public_keys_are_pinned() {
    let leaf_indices = [7..=7, 0..=2, 1020..=1030, u32::MAX - 2..=u32::MAX];
    let public_keys = [
        "e077f0fb6b50d82478e52eb65557077379d41c8ba8a8164029a65b6b2a277dcb41826914e4153709",
        "759263eb242695d39f49223722d55669ecb8d0eee67bfa1be001ebb8a853531842c2d0623f11c080",
        "56f6061df4b27a7e77175d22869e082d720fac32aa8c1740a128259bd31393dcbf6d160700cc29d3",
        "d596bb428b64c308bc2646d43d3799927530d739d922b715dfdab85b5cfc05de667411a3c557a71e",
    ];
    for (k, (leaf_indices, public_key)) in leaf_indices.into_iter().zip(public_keys).enumerate() {
        let hex = |bytes: [u8; PUB_KEY_SIZE]| bytes.map(|byte| format!("{byte:02x}")).concat();
        let pk = pruned(&[k as u8; SECRET_KEY_LEN], leaf_indices.clone()).public_key();
        assert_eq!(hex(pk.to_bytes()), public_key, "{leaf_indices:?}");
    }
}

/// Public keys are ordered as their bytes, which order the claims of an aggregate: by `P`, then by the root.
#[test]
fn public_keys_are_ordered_as_their_bytes() {
    let key = |p: u8, root: u8| LeanXmssPublicKey::from_bytes(&std::array::from_fn(|i| if i < N { p } else { root }));
    let keys = [key(1, 2), key(2, 1), key(1, 1), key(2, 2)];
    for a in &keys {
        for b in &keys {
            assert_eq!(a.cmp(b), a.to_bytes().cmp(&b.to_bytes()));
        }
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

/// A file in the temporary directory, removed when dropped.
struct TempFile(std::path::PathBuf);

impl TempFile {
    fn new(name: &str, bytes: &[u8]) -> Self {
        let path = std::env::temp_dir().join(format!("lean_xmss_{}_{name}", std::process::id()));
        std::fs::write(&path, bytes).unwrap();
        Self(path)
    }

    fn open(&self) -> std::fs::File {
        std::fs::File::open(&self.0).unwrap()
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// A pruned key loaded from its cache in a file, between other bytes, signs as the original: in one node of level 20,
/// across the boundary of two, and at the end of the tree. It gives back the same cache.
#[test]
fn cache_file_round_trip() {
    let message = test_message();
    for (k, (leaf_indices, signed)) in [
        (7..=9, vec![7, 9]),
        (
            (1 << 20) - 1500..=(1 << 20) + 1500,
            vec![(1 << 20) - 1500, (1 << 20) - 1, 1 << 20, (1 << 20) + 1500],
        ),
        (u32::MAX - 300..=u32::MAX, vec![u32::MAX - 300, u32::MAX]),
    ]
    .into_iter()
    .enumerate()
    {
        let seed = [3 + k as u8; SECRET_KEY_LEN];
        let sk = pruned(&seed, leaf_indices.clone());
        let pk = sk.public_key();
        let bytes = sk.cache_to_bytes();
        let file = TempFile::new(
            &format!("round_trip_{k}"),
            &[&[0xAA; 5][..], &bytes, &[0x55; 7]].concat(),
        );
        let loaded = LeanXmssExpandedSecretKey::from_cache_file(&seed, &pk, file.open(), 5, None).unwrap();
        assert_eq!(loaded.public_key(), pk);
        assert_eq!(loaded.leaf_indices(), leaf_indices);
        assert_eq!(loaded.cache_to_bytes(), bytes);
        for leaf_index in signed {
            let signature = try_sign(&loaded, &message, leaf_index).unwrap();
            assert_eq!(signature, sign(&sk, &message, leaf_index), "{leaf_index}");
            assert!(verify(&pk, &message, &signature));
        }
    }
}

/// Loading from a file fails, as invalid data, at a wrong offset, for a file cut short, for a changed node, and for
/// another key's public key.
#[test]
fn cache_file_rejects_another_cache() {
    let seed = [4; SECRET_KEY_LEN];
    let sk = pruned(&seed, 1000..=3100);
    let pk = sk.public_key();
    let bytes = sk.cache_to_bytes();
    let invalid = |bytes: &[u8], offset: u64, pk: &LeanXmssPublicKey, name: &str| {
        let file = TempFile::new(name, bytes);
        let error = LeanXmssExpandedSecretKey::from_cache_file(&seed, pk, file.open(), offset, None).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData, "{name}");
    };
    let padded = [&[0; 4][..], &bytes].concat();
    invalid(&padded, 3, &pk, "offset_3");
    invalid(&padded, 5, &pk, "offset_5");
    invalid(&bytes[..bytes.len() - 1], 0, &pk, "short");
    invalid(&bytes[..7], 0, &pk, "no_range");
    let mut tampered = bytes.clone();
    tampered[8 + N] ^= 1;
    invalid(&tampered, 0, &pk, "tampered");
    invalid(&bytes, 0, &pruned(&[9; 32], 1000..=3100).public_key(), "other_key");
}

/// A key that reads its file finds a node changed after it was loaded, when it signs under that node of level 20:
/// the signature fails, as invalid data. Under the other node of level 20, it still signs.
#[test]
fn cache_file_changed_after_loading() {
    let seed = [5; SECRET_KEY_LEN];
    let sk = pruned(&seed, (1 << 20) - 1100..=(1 << 20) + 1100);
    let pk = sk.public_key();
    let bytes = sk.cache_to_bytes();
    let file = TempFile::new("changed", &bytes);
    let loaded = LeanXmssExpandedSecretKey::from_cache_file(&seed, &pk, file.open(), 0, None).unwrap();
    // The last node, above the last leaves, under the second node of level 20.
    let mut changed = bytes.clone();
    *changed.last_mut().unwrap() ^= 1;
    std::fs::write(&file.0, &changed).unwrap();
    let error = try_sign(&loaded, &test_message(), (1 << 20) + 1100).unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
    let signature = try_sign(&loaded, &test_message(), (1 << 20) - 1100).unwrap();
    assert!(verify(&pk, &test_message(), &signature));
}

/// A key signs as before when it signs at consecutive leaves, each prepared after the one before, across nodes of
/// level 10 and of level 20, kept in memory or read from its file; and at leaves out of order, prepared or not.
#[test]
fn prepared_signatures_are_the_same() {
    let message = test_message();
    let seed = [6; SECRET_KEY_LEN];
    let leaf_indices = (1 << 20) - 1030..=(1 << 20) + 1030;
    let sk = pruned(&seed, leaf_indices.clone());
    let pk = sk.public_key();
    let reference = pruned(&seed, leaf_indices.clone());
    let file = TempFile::new("prepared", &sk.cache_to_bytes());
    let from_file = LeanXmssExpandedSecretKey::from_cache_file(&seed, &pk, file.open(), 0, None).unwrap();
    let (first, last) = (*leaf_indices.start(), *leaf_indices.end());
    let in_order = [
        first,
        first + 1,
        (1 << 20) - 1025,
        (1 << 20) - 1024,
        (1 << 20) - 1,
        1 << 20,
        last - 1,
    ];
    let out_of_order = [first + 3, last, first + 2, (1 << 20) + 1];
    for key in [&sk, &from_file] {
        for leaf_index in in_order {
            key.prepare(leaf_index).unwrap();
            assert_eq!(
                try_sign(key, &message, leaf_index).unwrap(),
                sign(&reference, &message, leaf_index)
            );
            key.prepare(leaf_index + 1).unwrap();
            let next = try_sign(key, &message, leaf_index + 1).unwrap();
            assert_eq!(next, sign(&reference, &message, leaf_index + 1), "{leaf_index}");
        }
        for leaf_index in out_of_order {
            assert_eq!(
                try_sign(key, &message, leaf_index).unwrap(),
                sign(&reference, &message, leaf_index)
            );
        }
        key.prepare(first).unwrap();
        assert_eq!(
            try_sign(key, &message, first).unwrap(),
            sign(&reference, &message, first)
        );
    }
}

/// A key loaded for its next leaf, or prepared for a leaf, signs there without reading its file: after the file
/// changed, it still signs there, and fails under a node of level 20 it did not read.
#[test]
fn prepared_key_reads_no_file() {
    let message = test_message();
    let seed = [7; SECRET_KEY_LEN];
    let leaf_indices = (1 << 20) - 1100..=(1 << 20) + 1100;
    let sk = pruned(&seed, leaf_indices.clone());
    let pk = sk.public_key();
    let bytes = sk.cache_to_bytes();
    let (first, last) = (*leaf_indices.start(), *leaf_indices.end());
    let mut changed = bytes.clone();
    for byte in &mut changed[8..] {
        *byte ^= 1;
    }
    for (name, next) in [("loaded_for_next", Some(last)), ("prepared", None)] {
        let file = TempFile::new(name, &bytes);
        let loaded = LeanXmssExpandedSecretKey::from_cache_file(&seed, &pk, file.open(), 0, next).unwrap();
        if next.is_none() {
            loaded.prepare(last).unwrap();
        }
        std::fs::write(&file.0, &changed).unwrap();
        assert_eq!(
            try_sign(&loaded, &message, last).unwrap(),
            sign(&sk, &message, last),
            "{name}"
        );
        let error = try_sign(&loaded, &message, first).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData, "{name}");
        assert_eq!(
            loaded.prepare(first).unwrap_err().kind(),
            std::io::ErrorKind::InvalidData,
            "{name}"
        );
    }
}

/// Loading from a file for a next leaf outside the key's range fails, as invalid input.
#[test]
fn cache_file_next_leaf_outside_the_range() {
    let seed = [8; SECRET_KEY_LEN];
    let sk = pruned(&seed, 1000..=1100);
    let file = TempFile::new("next_outside", &sk.cache_to_bytes());
    for next in [999, 1101] {
        let error = LeanXmssExpandedSecretKey::from_cache_file(&seed, &sk.public_key(), file.open(), 0, Some(next))
            .unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput, "{next}");
    }
}

/// Preparing a leaf outside a pruned key's range panics, as signing there does.
#[test]
#[should_panic(expected = "outside the pruned key's range")]
fn prepare_outside_the_range() {
    let _ = pruned(&[9; SECRET_KEY_LEN], 1000..=1100).prepare(1101);
}

/// The hash inputs byte by byte, from the layout alone, through `keccak256` directly: a chain step, a tree node, a
/// one-time public key and the message digest with its digits, then a whole verification of a signature, with the
/// key's derivation, the first randomizer and the revealed chain starts.
#[test]
fn hash_layout() {
    let pp: PublicParam = std::array::from_fn(|i| i as u8 + 1);
    let th = |input: &[u8]| -> Digest { keccak256::hash(input)[..N].try_into().unwrap() };
    // `P | layer 0 | tree 0 | type | keypair | word2 | word3`, big endian.
    let prefix = |typ: u8, keypair: u32, word2: u32, word3: u32| {
        [
            &pp[..],
            &[0; 9],
            &[typ],
            &keypair.to_be_bytes(),
            &word2.to_be_bytes(),
            &word3.to_be_bytes(),
        ]
        .concat()
    };
    assert_eq!(
        adrs(2, 0x0102_0304, 0x0506_0708, 0x090a_0b0c),
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    );

    let (e, value) = (0x89ab_cdef, [9u8; N]);
    let input = [prefix(0, e, 17, 2), value.to_vec()].concat();
    assert_eq!(input.len(), 62);
    assert_eq!(chain_step(&pp, e, 17, 2, &value), th(&input));
    let steps = chain(&pp, e, 17, 1, 2, value);
    let one = th(&[prefix(0, e, 17, 1), value.to_vec()].concat());
    assert_eq!(steps, th(&[prefix(0, e, 17, 2), one.to_vec()].concat()));

    let (left, right) = ([3u8; N], [4u8; N]);
    let input = [prefix(2, 0, 5, 0x0123_4567), left.to_vec(), right.to_vec()].concat();
    assert_eq!(input.len(), 82);
    assert_eq!(node(&pp, 5, 0x0123_4567, &[left, right]), th(&input));

    let ends: [Digest; V] = std::array::from_fn(|i| [i as u8; N]);
    let input = [prefix(1, e, 0, 0), ends.as_flattened().to_vec()].concat();
    assert_eq!(input.len(), 1642);
    assert_eq!(wots_pk(&pp, e, &ends), th(&input));

    let (r, root): (Randomizer, Digest) = ([0x11; N], [0x22; N]);
    let message: Message = std::array::from_fn(|i| i as u8);
    let context = b"leanXMSS:160-v1\0\0\0";
    let input = [&r[..], &pp, &root, &[0x00, 0x12], context, &message, &e.to_be_bytes()].concat();
    assert_eq!(input.len(), 124);
    let digest = keccak256::hash(&input);
    assert_eq!(message_digest(&r, &pp, &root, e, &message), digest);
    let msb_first: Vec<u8> = digest[..N]
        .iter()
        .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
        .collect();
    assert_eq!(digits(&digest).to_vec(), msb_first);

    // A whole verification by the layout, with the key's derivation, its first randomizer and its revealed secrets.
    let seed = [6; SECRET_KEY_LEN];
    let sk = pruned(&seed, 0..=3);
    let (pk, leaf_index) = (sk.public_key().to_bytes(), 2u32);
    let bytes = sign(&sk, &test_message(), leaf_index).to_bytes();
    let (pp, root) = (&pk[..N], &pk[N..]);
    let prefix = |typ: u8, keypair: u32, word2: u32, word3: u32| {
        [
            pp,
            &[0; 9],
            &[typ],
            &keypair.to_be_bytes(),
            &word2.to_be_bytes(),
            &word3.to_be_bytes(),
        ]
        .concat()
    };
    assert_eq!(bytes[..4], leaf_index.to_be_bytes());
    let shake = |parts: &[&[u8]], len: usize| {
        let mut out = vec![0; len];
        keccak256::shake256(parts, &mut out);
        out
    };
    // `P | SK.prf`: SHAKE256 of `"leanXMSS" | 0^4 | BE32(first) | BE32(last)`, the `KEYS` address, then the seed.
    let block = [&b"leanXMSS"[..], &[0; 4], &0u32.to_be_bytes(), &3u32.to_be_bytes()].concat();
    let keys = shake(&[&block, &prefix(9, 0, 0, 0)[N..], &seed], N + 32);
    assert_eq!(keys[..N], *pp);
    // `R = R_0 + i`, big endian, `R_0` the first `n` bytes of Keccak-256(SK.prf | P | FRAME | M | BE32(e)), `i < 2^32`.
    let r_0 = [
        &keys[N..],
        pp,
        &[0x00, 0x12],
        context,
        &test_message(),
        &leaf_index.to_be_bytes(),
    ]
    .concat();
    assert_eq!(r_0.len(), 116);
    let r_0 = keccak256::hash(&r_0);
    let r = &bytes[4..4 + N];
    let int = |bytes: &[u8]| bytes.iter().fold(0u128, |v, &b| v << 8 | u128::from(b));
    assert_eq!(r[..4], r_0[..4]);
    assert!(int(&r[4..]).wrapping_sub(int(&r_0[4..N])) < 1 << 32);
    let starts = shake(&[&prefix(5, leaf_index, 0, 0), &seed], V * N);
    let input = [
        r,
        pp,
        root,
        &[0x00, 0x12],
        context,
        &test_message(),
        &leaf_index.to_be_bytes(),
    ]
    .concat();
    let digest = keccak256::hash(&input);
    let x: Vec<u32> = digest[..N]
        .iter()
        .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
        .map(u32::from)
        .collect();
    assert_eq!(x.iter().sum::<u32>(), 160);
    let values = bytes[4 + N..].chunks(N);
    // A chain opened at digit 0 reveals its start.
    for (i, value) in values.clone().take(V).enumerate().filter(|&(i, _)| x[i] == 0) {
        assert_eq!(value, &starts[i * N..][..N]);
    }
    let ends: Vec<u8> = (0..V as u32)
        .zip(values.clone())
        .flat_map(|(i, value)| {
            (x[i as usize]..3).fold(value.to_vec(), |v, j| {
                th(&[prefix(0, leaf_index, i, j), v].concat()).to_vec()
            })
        })
        .collect();
    let leaf = th(&[prefix(1, leaf_index, 0, 0), ends].concat());
    let path = values.skip(V);
    let top = (1..=32u32).zip(path).fold(leaf, |current, (z, sibling)| {
        let i = u64::from(leaf_index) >> (z - 1);
        let pair = if i & 1 == 0 {
            [&current[..], sibling].concat()
        } else {
            [sibling, &current[..]].concat()
        };
        th(&[prefix(2, 0, z, (i >> 1) as u32), pair].concat())
    });
    assert_eq!(top, root);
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
    assert!((15.9..16.9).contains(&bits), "grinding cost moved: {bits:.2} bits");
}
