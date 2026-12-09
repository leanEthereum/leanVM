use lean_sphincs::internals::*;
use lean_sphincs::*;

fn seed(x: u8) -> SecretKey {
    std::array::from_fn(|i| x.wrapping_mul(31).wrapping_add(i as u8))
}

/// `PK.seed | SK.prf`, by the layout: SHAKE256 of the 18-byte block `"leanSPHINCS" | 0^6 | b`, `b` the profile's, the
/// `KEYS` address (type 9, the rest zero), then `SK.seed`, read to 50 bytes.
fn keys(sk: &SecretKey, b: u8) -> [u8; N + 32] {
    let input = [
        b"leanSPHINCS".as_slice(),
        &[0; 6],
        &[b],
        &adrs_bytes(0, 0, 9, 0, 0, 0),
        sk,
    ]
    .concat();
    assert_eq!(input.len(), 72);
    let mut out = [0; N + 32];
    keccak256::shake256(&[&input], &mut out);
    out
}

#[test]
fn signatures_verify_and_tampered_ones_do_not() {
    let sk = seed(3);
    let (key, pk) = key_gen(&sk, Profile::Standard);
    assert_eq!((key.public_key(), key.profile()), (pk, Profile::Standard));
    assert_eq!((Profile::Standard.b(), Profile::Standard.limit()), (10, 340_000));
    assert_eq!((Profile::Automated.b(), Profile::Automated.limit()), (18, 32_610_000));
    // The seed is SK.seed, and PK.seed the first N bytes of SHAKE256("leanSPHINCS" | 0^6 | 10 | ADRSc(KEYS) | SK.seed).
    assert_eq!(pk_seed(&pk)[..], keys(&seed(3), 10)[..N]);
    let message: Message = std::array::from_fn(|i| (3 + i) as u8);
    let signature = sign(&key, &message);
    assert!(verify(&pk, &message, &signature));
    assert_eq!(LeanSphincsSignature::from_bytes(&signature.to_bytes()), signature);

    let mut other = message;
    other[0] ^= 1;
    assert!(!verify(&pk, &other, &signature));
    let mut bytes = pk.to_bytes();
    bytes[0] ^= 1;
    let key = LeanSphincsPublicKey::from_bytes(&bytes);
    assert!(!verify(&key, &message, &signature));
    // Every value of the signature is bound: a flipped bit in any of them (the randomizer, each FORS secret and path
    // node, each layer's chain values and path nodes), or in any byte of a counter, is refused.
    let bytes = signature.to_bytes();
    let mut values = (0..N + FORS_TREES * FORS_OPENING_SIZE).step_by(N).collect::<Vec<_>>();
    let mut at = N + FORS_TREES * FORS_OPENING_SIZE;
    for height in LAYER_HEIGHTS {
        values.extend((at..at + COUNTER_LEN).chain((at + COUNTER_LEN..at + layer_sig_size(height)).step_by(N)));
        at += layer_sig_size(height);
    }
    for at in values {
        let mut bad = bytes;
        bad[at] ^= 1;
        let bad = LeanSphincsSignature::from_bytes(&bad);
        assert!(!verify(&pk, &message, &bad), "byte {at}");
    }
}

fn unhex_lines(text: &str) -> Vec<Vec<u8>> {
    let unhex = |s: &str| {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    };
    text.lines().map(unhex).collect()
}

/// The index of a signature's digest, by the layout.
fn index_of(r: &[u8], p: &[u8], root: &[u8], message: &Message) -> u64 {
    let x = [r, p, root, &[0x00, 0x28], &CONTEXT, message].concat();
    let d = keccak256::hash(&x);
    (u64::from_be_bytes([0, 0, 0, 0, 0, d[20], d[21], d[22]]) % (1 << 23)) << 5 | u64::from(d[23] % 32)
}

/// Known answers, byte for byte: the key whose `SK.seed` is `S[i] = 37 i + 11` and its signature of `m[i] = 7 i + 3`,
/// under the standard profile, pinned, and under the automated one, which verifies.
#[test]
fn known_answer() {
    let lines = unhex_lines(include_str!("known_answer.hex"));
    let (pk_bytes, sig_bytes) = (&lines[0], &lines[1]);
    let seed: SecretKey = std::array::from_fn(|i| (37 * i + 11) as u8);
    let (sk, pk) = key_gen(&seed, Profile::Standard);
    let message: Message = std::array::from_fn(|i| (7 * i + 3) as u8);
    assert_eq!(pk.to_bytes()[..], pk_bytes[..]);
    let signature = sign(&sk, &message);
    assert_eq!(signature.to_bytes()[..], sig_bytes[..]);
    assert!(verify(&pk, &message, &signature));
    // R is the first of PRF_msg(SK.prf, PK.seed, M) and its successors, big endian, whose index's top leaf is below
    // 2^10, over the framed message.
    let (p, root) = (&pk_bytes[..N], &pk_bytes[N..]);
    let sk_prf = &keys(&seed, 10)[N..];
    let prf = |context: &[u8; 40]| keccak256::hash(&[sk_prf, p, &[0, 40], context, &message].concat());
    let first = prf(&CONTEXT);
    let start = u128::from_be_bytes(first[2..N].try_into().unwrap());
    assert_eq!(sig_bytes[..2], first[..2]);
    let r = u128::from_be_bytes(sig_bytes[2..N].try_into().unwrap());
    let candidate = |k: u128| [&sig_bytes[..2], &(start + k).to_be_bytes()[..]].concat();
    assert_eq!(candidate(r - start), sig_bytes[..N]);
    assert!(index_of(&sig_bytes[..N], p, root, &message) >> 20 == 0);
    for k in 0..r - start {
        assert!(index_of(&candidate(k), p, root, &message) >> 20 != 0);
    }
    // The top layer's path ends in the 8 surrogates, one SHAKE256 call on P | ADRSc(2, 0, SURROGATE) | SK.seed.
    let mut surrogates = [0; 8 * N];
    keccak256::shake256(&[p, &adrs_bytes(2, 0, 8, 0, 0, 0), &seed], &mut surrogates);
    assert_eq!(sig_bytes[SIG_SIZE - 8 * N..], surrogates);

    let lines = unhex_lines(include_str!("known_answer_automated.hex"));
    let pk = LeanSphincsPublicKey::from_bytes(lines[0].as_slice().try_into().unwrap());
    let signature = LeanSphincsSignature::from_bytes(lines[1].as_slice().try_into().unwrap());
    assert_eq!(pk_seed(&pk)[..], keys(&seed, 18)[..N]);
    assert!(verify(&pk, &message, &signature));
    // Every top leaf is kept, so R is PRF_msg's output itself.
    let keys = keys(&seed, 18);
    let r = keccak256::hash(&[&keys[N..], &keys[..N], &[0, 40], &CONTEXT, &message].concat());
    assert_eq!(signature.to_bytes()[..N], r[..N]);
}

/// The automated profile's known answer, from its key generation, which hashes the whole top tree.
#[test]
#[ignore]
fn known_answer_automated() {
    let lines = unhex_lines(include_str!("known_answer_automated.hex"));
    let seed: SecretKey = std::array::from_fn(|i| (37 * i + 11) as u8);
    let message: Message = std::array::from_fn(|i| (7 * i + 3) as u8);
    let (sk, pk) = key_gen(&seed, Profile::Automated);
    assert_eq!(pk.to_bytes()[..], lines[0][..]);
    assert_eq!(sign(&sk, &message).to_bytes()[..], lines[1][..]);
}

/// `ADRSc = layer | tree | type | keypair | word2 | word3`, big endian, built by hand.
fn adrs_bytes(layer: u8, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> Vec<u8> {
    [
        &[layer][..],
        &tree.to_be_bytes(),
        &[typ],
        &keypair.to_be_bytes(),
        &word2.to_be_bytes(),
        &word3.to_be_bytes(),
    ]
    .concat()
}

fn th(input: &[u8]) -> Digest {
    keccak256::hash(input)[..N].try_into().unwrap()
}

/// Bit `p` of `bytes`, most significant first.
fn bit(bytes: &[u8], p: usize) -> u32 {
    u32::from(bytes[p / 8] >> (7 - p % 8) & 1)
}

/// The four-bit digits of the first `N` bytes, most significant first.
fn msb_digits(bytes: &[u8]) -> Vec<u32> {
    (0..V)
        .map(|i| (0..4).fold(0, |v, j| v << 1 | bit(bytes, 4 * i + j)))
        .collect()
}

/// The hash inputs byte by byte, from the layout alone, through `keccak256` directly: the address, a chain step, a
/// chain, a one-time public key, the encoding and its digits, a tree node, a FORS leaf, node and public key, the
/// message digest and its index fields, then a whole verification of a signature, with its revealed secrets.
#[test]
fn hash_layout() {
    let p: PkSeed = std::array::from_fn(|i| i as u8 + 1);
    assert_eq!(
        adrs(
            2,
            0x0102_0304_0506_0708,
            ADRS_TREE,
            0x090a_0b0c,
            0x0d0e_0f10,
            0x1112_1314
        ),
        [
            2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20
        ]
    );
    assert_eq!(
        [ADRS_CHAIN, ADRS_WOTS_PK, ADRS_TREE, ADRS_FORS_TREE, ADRS_FORS_ROOTS],
        [0, 1, 2, 3, 4]
    );
    assert_eq!(
        [ADRS_WOTS_PRF, ADRS_FORS_PRF, ADRS_ENCODING, ADRS_SURROGATE, ADRS_KEYS],
        [5, 6, 7, 8, 9]
    );
    let pre = |layer, tree, typ, keypair, word2, word3| {
        [&p[..], &adrs_bytes(layer, tree, typ, keypair, word2, word3)].concat()
    };

    let key = OtsKey {
        layer: 1,
        tree: 0x2_0304,
        leaf: 0x15,
    };
    let value = [9u8; N];
    let input = [pre(1, 0x2_0304, 0, 0x15, 17, 2), value.to_vec()].concat();
    assert_eq!(input.len(), 58);
    assert_eq!(chain_step(&p, &key, 17, 2, &value), th(&input));
    let one = th(&[pre(1, 0x2_0304, 0, 0x15, 17, 13), value.to_vec()].concat());
    let two = th(&[pre(1, 0x2_0304, 0, 0x15, 17, 14), one.to_vec()].concat());
    assert_eq!(chain(&p, &key, 17, 13, 2, value), two);

    let ends: [Digest; V] = std::array::from_fn(|i| [i as u8; N]);
    let input = [pre(1, 0x2_0304, 1, 0x15, 0, 0), ends.as_flattened().to_vec()].concat();
    assert_eq!(input.len(), 688);
    assert_eq!(wots_pk(&p, &key, &ends), th(&input));

    let m = [0x33u8; N];
    let input = [
        pre(1, 0x2_0304, 7, 0x15, 0, 0),
        m.to_vec(),
        0x0102_0304u32.to_be_bytes().to_vec(),
    ]
    .concat();
    assert_eq!(input.len(), 62);
    let enc = keccak256::hash(&input);
    assert_eq!(encoding(&p, &key, &m, 0x0102_0304), enc);
    assert_eq!(digits(&enc).map(u32::from).to_vec(), msb_digits(&enc));

    let (left, right) = ([3u8; N], [4u8; N]);
    let input = [pre(1, 0x2_0304, 2, 0, 5, 7), left.to_vec(), right.to_vec()].concat();
    assert_eq!(input.len(), 76);
    assert_eq!(tree_node(&p, &key, 5, 7, &[left, right]), th(&input));

    let bottom = OtsKey {
        layer: 0,
        tree: 0x3_0405,
        leaf: 0x0e,
    };
    let secret = [5u8; N];
    let input = [pre(0, 0x3_0405, 3, 0x0e, 0, (15 << 10) | 1000), secret.to_vec()].concat();
    assert_eq!(fors_leaf(&p, &bottom, 15, 1000, &secret), th(&input));
    let input = [
        pre(0, 0x3_0405, 3, 0x0e, 4, (15 << 6) | 40),
        left.to_vec(),
        right.to_vec(),
    ]
    .concat();
    assert_eq!(fors_node(&p, &bottom, 15, 4, 40, &[left, right]), th(&input));
    let roots: [Digest; FORS_TREES] = std::array::from_fn(|c| [c as u8 + 100; N]);
    let input = [pre(0, 0x3_0405, 4, 0x0e, 0, 0), roots.as_flattened().to_vec()].concat();
    assert_eq!(input.len(), 328);
    assert_eq!(fors_pk(&p, &bottom, &roots), th(&input));

    let (r, root): (Digest, Digest) = ([0x11; N], [0x22; N]);
    let message: Message = std::array::from_fn(|i| i as u8);
    let context = b"leanSPHINCS:n18:h5.5.18:k16a10w16v36T340";
    assert_eq!(&CONTEXT, context);
    let x = [&r[..], &p, &root, &[0x00, 0x28], context, &message].concat();
    assert_eq!(x.len(), 132);
    let digest = keccak256::hash(&x);
    assert_eq!(message_digest(&r, &p, &root, &message), digest);
    let (idx, leaves) = digest_fields(&digest);
    for (c, &leaf) in leaves.iter().enumerate() {
        assert_eq!(leaf as u32, (0..10).fold(0, |v, j| v << 1 | bit(&digest, 10 * c + j)));
    }
    assert_eq!(idx, index_of(&r, &p, &root, &message));

    // A whole verification by the layout.
    let seed: SecretKey = std::array::from_fn(|i| (5 * i + 1) as u8);
    let (sk, pk) = key_gen(&seed, Profile::Standard);
    let pk = pk.to_bytes();
    let message: Message = std::array::from_fn(|i| (9 * i) as u8);
    let sig = sign(&sk, &message).to_bytes();
    let (p, root) = (&pk[..N], &pk[N..]);
    let pre =
        |layer, tree, typ, keypair, word2, word3| [p, &adrs_bytes(layer, tree, typ, keypair, word2, word3)].concat();
    // `count` secrets of one SHAKE256 call on `P | A | SK.seed`, the address's `word2` zero.
    let secrets = |layer, tree, typ, keypair, word3, count: usize| {
        let mut out = vec![0; count * N];
        keccak256::shake256(&[&pre(layer, tree, typ, keypair, 0, word3), &seed], &mut out);
        out
    };
    let digest = keccak256::hash(&[&sig[..N], p, root, &[0x00, 0x28], context, &message].concat());
    let idx = index_of(&sig[..N], p, root, &message);
    let (tree, leaf) = (idx >> 5, (idx % 32) as u32);
    let fors = sig[N..].chunks(N).collect::<Vec<_>>();
    let roots: Vec<u8> = (0..16u32)
        .flat_map(|c| {
            let s = (0..10).fold(0u32, |v, j| v << 1 | bit(&digest, 10 * c as usize + j));
            let opening = &fors[11 * c as usize..11 * c as usize + 11];
            let tree_secrets = secrets(0, tree, 6, leaf, c << 10, 1 << 10);
            assert_eq!(opening[0], &tree_secrets[s as usize * N..][..N]);
            let start = th(&[pre(0, tree, 3, leaf, 0, c << 10 | s), opening[0].to_vec()].concat());
            (1..=10u32).zip(&opening[1..]).fold(start, |current, (z, &sibling)| {
                let i = s >> (z - 1);
                let pair = if i & 1 == 0 {
                    [&current[..], sibling].concat()
                } else {
                    [sibling, &current[..]].concat()
                };
                th(&[pre(0, tree, 3, leaf, z, c << (10 - z) | i >> 1), pair].concat())
            })
        })
        .collect();
    let mut signed = th(&[pre(0, tree, 4, leaf, 0, 0), roots].concat());
    let mut at = N + 16 * 11 * N;
    for (layer, height) in [5usize, 5, 18].into_iter().enumerate() {
        let below: usize = [5, 5, 18][..layer].iter().sum();
        let e = idx >> below;
        let (tree, leaf) = (e >> height, (e & ((1 << height) - 1)) as u32);
        let counter = &sig[at..at + 4];
        let enc = keccak256::hash(&[pre(layer as u8, tree, 7, leaf, 0, 0), signed.to_vec(), counter.to_vec()].concat());
        let x = msb_digits(&enc);
        assert_eq!(x.iter().sum::<u32>(), 340);
        let values = sig[at + 4..].chunks(N);
        // A chain opened at digit 0 reveals its start.
        let starts = secrets(layer as u8, tree, 5, leaf, 0, 36);
        for (i, value) in values.clone().take(36).enumerate().filter(|&(i, _)| x[i] == 0) {
            assert_eq!(value, &starts[i * N..][..N]);
        }
        let ends: Vec<u8> = (0..36u32)
            .zip(values.clone())
            .flat_map(|(i, value)| {
                (x[i as usize]..15).fold(value.to_vec(), |v, j| {
                    th(&[pre(layer as u8, tree, 0, leaf, i, j), v].concat()).to_vec()
                })
            })
            .collect();
        let start = th(&[pre(layer as u8, tree, 1, leaf, 0, 0), ends].concat());
        let path = values.skip(36).take(height);
        signed = (1..=height as u32).zip(path).fold(start, |current, (z, sibling)| {
            let i = leaf >> (z - 1);
            let pair = if i & 1 == 0 {
                [&current[..], sibling].concat()
            } else {
                [sibling, &current[..]].concat()
            };
            th(&[pre(layer as u8, tree, 2, 0, z, i >> 1), pair].concat())
        });
        at += 4 + (36 + height) * N;
    }
    assert_eq!(at, SIG_SIZE);
    assert_eq!(signed[..], root[..]);
}
