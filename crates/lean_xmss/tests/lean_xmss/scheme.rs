use lean_xmss::internals::*;
use lean_xmss::*;
use rand::{Rng, SeedableRng, rngs::StdRng};

fn test_message() -> Message {
    std::array::from_fn(|i| (i * 3 + 7) as u8)
}

/// `eth-xmss-vrf`'s key of `seed` pruned at `b`: leanVM's signer.
fn pruned(seed: &[u8; 32], b: u32) -> eth_xmss_vrf::xmss::SecretKey {
    eth_xmss_vrf::xmss::SecretKey::from_seed(seed, b).unwrap()
}

fn public_key(sk: &eth_xmss_vrf::xmss::SecretKey) -> LeanXmssPublicKey {
    LeanXmssPublicKey::from_bytes(&sk.public_key().to_bytes())
}

fn sign(sk: &eth_xmss_vrf::xmss::SecretKey, message: &Message, leaf_index: LeafIndex) -> LeanXmssSignature {
    LeanXmssSignature::from_bytes(&sk.sign(message, leaf_index).unwrap().to_bytes())
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

/// The signer's keys are the specification's: public keys for `b = 0, 1, 2`, and a signature at leaf 3 for `b = 2`
/// that verifies.
#[test]
fn pruned_is_the_specifications_key() {
    let lines: Vec<Vec<u8>> = include_str!("spec.hex").lines().skip(1).map(unhex).collect();
    let seed: [u8; 32] = std::array::from_fn(|i| 0x80 + i as u8);
    for b in 0..3 {
        assert_eq!(
            public_key(&pruned(&seed, b)).to_bytes()[..],
            lines[b as usize][..],
            "b = {b}"
        );
    }
    let sk = pruned(&seed, 2);
    let message: Message = lines[3][..].try_into().unwrap();
    let signature = sign(&sk, &message, 3);
    assert_eq!(signature.to_bytes()[..], lines[4][..]);
    assert!(verify(&public_key(&sk), &message, &signature));
    // `b = 11`, checked against an independent implementation of the specification.
    let pk = public_key(&pruned(&seed, 11)).to_bytes();
    let pinned = "3c5d7a8eb0e41f036aed1ec76e185e723f21e830e9e506e18562281c6583b70c4f58673ca9ad16a4";
    assert_eq!(pk[..], unhex(pinned)[..]);
    // `b = 14`, two nodes at the level the signer stores, and `b = 2`'s cache: its range, then that level's node.
    let pk = public_key(&pruned(&seed, 14)).to_bytes();
    let pinned = "b8bfa268b47e342f21a25e1a37539863fc517d8e47f33ff181aa02696f28058ceb879d4284d3e3e1";
    assert_eq!(pk[..], unhex(pinned)[..]);
    let pinned = "000000000300000012738892a5668781bc1330c35de727ac7b2d8156";
    assert_eq!(sk.cache_to_bytes(), unhex(pinned));
}

/// The signer loads the full key of the known answer's seed from a cache over made-up nodes of level 13 (node `j`
/// holding `j`) only under the known answer's public parameter, which the seed and the full range derive.
#[test]
fn full_key_loads_under_the_known_answers_parameter() {
    let seed: [u8; 32] = std::array::from_fn(|i| (37 * i + 11) as u8);
    let line = include_str!("known_answer.hex").lines().next().unwrap();
    let pp: PublicParam = unhex(line)[..N].try_into().unwrap();
    let mut level: Vec<Digest> = (0..1u32 << (LOG_LIFETIME - 13))
        .map(|j| std::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0)))
        .collect();
    let cache = [&0u32.to_le_bytes()[..], &u32::MAX.to_le_bytes(), level.as_flattened()].concat();
    for z in 14..=LOG_LIFETIME {
        level = level
            .chunks(2)
            .zip(0..)
            .map(|(c, j)| node(&pp, z, j, &[c[0], c[1]]))
            .collect();
    }
    let load = |pp: &PublicParam| {
        let pk: [u8; PUB_KEY_SIZE] = [*pp, level[0]].concat().try_into().unwrap();
        eth_xmss_vrf::xmss::SecretKey::from_cache_bytes(&seed, &pk.into(), &cache).is_ok()
    };
    let mut other = pp;
    other[0] ^= 1;
    assert!(load(&pp) && !load(&other));
}

/// `signature` of `message` verifies under `pk`, and not when anything changes: its leaf index moved to a neighbour,
/// the message, one bit of the randomizer, of the first or the last chain value, of the first or the last path node, or
/// of the public key's parameter or the root's first or last byte.
fn verifies_and_binds(pk: &LeanXmssPublicKey, message: &Message, signature: &LeanXmssSignature) {
    let e = signature.leaf_index();
    assert!(verify(pk, message, signature), "at {e}");
    let mut bytes = signature.to_bytes();
    assert_eq!(LeanXmssSignature::from_bytes(&bytes), *signature);
    bytes[..4].copy_from_slice(&(e ^ 1).to_be_bytes());
    assert!(!verify(pk, message, &LeanXmssSignature::from_bytes(&bytes)));
    let mut other_message = *message;
    other_message[0] ^= 1;
    assert!(!verify(pk, &other_message, signature));
    let chains = 4 + RANDOMIZER_LEN;
    let path = SIG_SIZE - LOG_LIFETIME * N;
    for at in [4, chains - 1, chains, path - 1, path, SIG_SIZE - 1] {
        let mut bytes = signature.to_bytes();
        bytes[at] ^= 1;
        assert!(
            !verify(pk, message, &LeanXmssSignature::from_bytes(&bytes)),
            "signature byte {at}"
        );
    }
    for at in [0, N, PUB_KEY_SIZE - 1] {
        let mut bytes = pk.to_bytes();
        bytes[at] ^= 1;
        assert!(
            !verify(&LeanXmssPublicKey::from_bytes(&bytes), message, signature),
            "public key byte {at}"
        );
    }
}

/// A pruned key's signatures at its first, middle and last leaf index verify and bind, for `b` below, at and above
/// the level of the tree the signer stores, 13.
#[test]
fn signatures_verify_and_bind() {
    let message = test_message();
    for b in [0, 1, 2, 13, 14] {
        let sk = pruned(&[b as u8; 32], b);
        let last = (1 << b) - 1;
        for e in [0, last / 2, last] {
            verifies_and_binds(&public_key(&sk), &message, &sign(&sk, &message, e));
        }
    }
}

/// One seed at two values of `b` gives two different keys: a signature of one doesn't verify under the other.
#[test]
fn keys_of_one_seed_have_their_own_parameters() {
    let (seed, message) = ([4; 32], test_message());
    let (sk, other) = (pruned(&seed, 2), pruned(&seed, 3));
    let (pk, other_pk) = (public_key(&sk), public_key(&other));
    assert_ne!(pk_public_param(&pk), pk_public_param(&other_pk));
    assert_ne!(pk.to_bytes()[N..], other_pk.to_bytes()[N..]);
    let signature = sign(&sk, &message, 3);
    assert!(verify(&pk, &message, &signature));
    assert!(!verify(&other_pk, &message, &signature));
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

/// The hash inputs byte by byte, from the layout alone, through `keccak256` directly: a chain step, a tree node, a
/// one-time public key and the message digest with its digits, then a whole verification of a signature of the signer.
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

    // A whole verification by the layout.
    let sk = pruned(&[6; 32], 2);
    let (pk, leaf_index) = (public_key(&sk).to_bytes(), 2u32);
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
    let r = &bytes[4..4 + N];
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
