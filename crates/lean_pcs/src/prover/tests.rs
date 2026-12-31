use std::collections::BTreeSet;

use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, QUERY_GRINDING_BITS, VerifierError, WhirConfig, keccak_hash};

use crate::{
    Commitment, DIGEST_BYTES, Digest, EXT_BYTES, LeanPcsClaim, MAX_VARIABLES, Replay, ShakePath, VERSION, claim_len,
    commit, config, open, replay, shake256_320, verify, verify_with,
};

fn point(n: usize, rng: &mut StdRng) -> Vec<E> {
    (0..n)
        .map(|_| E::new(rng.random(), rng.random(), rng.random()))
        .collect()
}

fn words(n: usize, rng: &mut StdRng) -> Vec<u64> {
    (0..1 << n).map(|_| rng.random()).collect()
}

/// The claim at a random point on a commitment to random words, and its proof.
fn prove(n: usize, seed: u64) -> (LeanPcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let committed = commit(words(n, &mut rng));
    let commitment = committed.commitment();
    let (claim, proof) = open(committed, &point(n, &mut rng));
    assert_eq!(claim.commitment, commitment);
    (claim, proof)
}

/// The root the path climbs to.
fn climb(path: &ShakePath) -> Digest {
    let leaf: Vec<u8> = path.leaf.iter().flat_map(|word| word.to_bytes()).collect();
    (path.siblings.iter().enumerate()).fold(shake256_320(&leaf), |node, (height, &sibling)| {
        let pair = if path.leaf_index >> height & 1 == 0 {
            [node, sibling]
        } else {
            [sibling, node]
        };
        shake256_320([pair[0].0, pair[1].0].as_flattened())
    })
}

/// The position among the scalars of each level's next root, two scalars, for the levels before the last: a fold
/// sends two scalars, and a nonce if the level grinds its folds, and such a level then sends the root, the
/// out-of-domain value and the nonce of its queries.
fn root_positions(config: &WhirConfig) -> Vec<usize> {
    const { assert!(QUERY_GRINDING_BITS > 0) };
    let mut at = 0;
    (config.folds.iter().zip(&config.fold_grinding_bits))
        .take(config.folds.len() - 1)
        .map(|(&folds, &bits)| {
            at += (2 + usize::from(bits > 0)) * folds;
            let root = at;
            at += 4;
            root
        })
        .collect()
}

/// The proof the replay accounts for: the scalars in order, then, last first, each level's rows at its distinct
/// positions, ascending, and the siblings no path gives, bottom level first, left to right.
fn proof_of(replay: &Replay) -> Vec<u8> {
    let mut tokens: Vec<Vec<u8>> = Vec::new();
    for paths in &replay.paths {
        let mut distinct = paths.clone();
        distinct.sort_by_key(|path| path.leaf_index);
        distinct.dedup();
        tokens.extend(
            distinct
                .iter()
                .map(|path| path.leaf.iter().flat_map(|word| word.to_bytes()).collect()),
        );
        for height in 0..paths[0].siblings.len() {
            let known: BTreeSet<u64> = distinct.iter().map(|path| path.leaf_index >> height).collect();
            for &index in &known {
                let sibling = index ^ 1;
                if !known.contains(&sibling) {
                    let path = distinct.iter().find(|path| path.leaf_index >> height == index);
                    tokens.push(path.expect("a path through the node").siblings[height].0.to_vec());
                }
            }
        }
    }
    let mut proof: Vec<u8> = (replay.scalars.iter())
        .flat_map(|x| [x.c0, x.c1, x.c2].map(u64::to_le_bytes))
        .flatten()
        .collect();
    proof.extend(tokens.into_iter().rev().flatten());
    proof
}

/// The replay of an honest opening proof accounts for every byte of the proof. Each level has one path a query, which
/// climbs from a position of the level's tree to its root: the claim's at level 0, then the one the level before sent.
#[test]
fn a_replay_is_what_the_verifier_reads() {
    let (claim, proof) = prove(16, 41);
    assert!(verify(&claim, &proof));
    let read = replay(&claim, &proof).expect("an honest opening proof");
    assert_eq!(replay(&claim, &proof), Ok(read.clone()), "a second replay");
    assert_eq!(proof_of(&read), proof);

    let config = config(16).unwrap();
    let mut roots = vec![claim.commitment.root];
    roots.extend(root_positions(&config).into_iter().map(|at| {
        let (low, high) = (read.scalars[at], read.scalars[at + 1]);
        assert_eq!(high.c2, 0);
        let words = [low.c0, low.c1, low.c2, high.c0, high.c1].map(u64::to_le_bytes);
        Digest(words.as_flattened().try_into().unwrap())
    }));
    assert_eq!(read.paths.len(), config.folds.len());
    let mut variables = 16;
    let mut repeated = 0;
    for (level, paths) in read.paths.iter().enumerate() {
        variables -= config.folds[level];
        let height = variables + config.log_inv_rates[level];
        // A leaf of level 0 is a word of `K` a lane, a later one an element of `E` a lane.
        let words = if level == 0 { 1 } else { 3 } << config.folds[level];
        assert_eq!(paths.len(), config.queries[level], "level {level}");
        for (i, path) in paths.iter().enumerate() {
            assert!(path.leaf_index < 1 << height, "level {level}, query {i}");
            assert_eq!(
                (path.leaf.len(), path.siblings.len()),
                (words, height),
                "level {level}, query {i}"
            );
            assert_eq!(climb(path), roots[level], "level {level}, query {i}");
            if let Some(first) = paths[..i].iter().find(|other| other.leaf_index == path.leaf_index) {
                assert_eq!(first, path, "level {level}, query {i}");
                repeated += 1;
            }
        }
    }
    assert!(repeated > 0, "no position is queried twice");
}

/// The replay accepts exactly what the verifier does, on a truncated, extended or changed proof, and a rejected one
/// leaves nothing to the next replay. A byte that no step reads, between the scalars and the Merkle openings, is
/// rejected too.
#[test]
fn a_replay_rejects_what_the_verifier_rejects() {
    let (claim, proof) = prove(16, 43);
    let honest = replay(&claim, &proof).expect("an honest opening proof");
    let reject = |bad: &[u8], name: &str| {
        assert!(!verify(&claim, bad), "{name}");
        assert!(replay(&claim, bad).is_err(), "{name}");
        assert_eq!(replay(&claim, &proof).as_ref(), Ok(&honest), "after {name}");
    };
    reject(&proof[..proof.len() - 1], "a truncated proof");
    reject(&[&proof[..], &[0]].concat(), "a byte appended");
    // Positions spread over the whole proof, and both ends of the scalars and of the openings. A change to the last
    // scalar is found after every level has been opened.
    let scalars = EXT_BYTES * honest.scalars.len();
    let positions: BTreeSet<usize> = (0..600)
        .map(|i| i * proof.len() / 600)
        .chain(0..8)
        .chain(scalars - EXT_BYTES..scalars + 8)
        .chain(proof.len() - 8..proof.len())
        .collect();
    for at in positions {
        let mut bad = proof.clone();
        bad[at] ^= 1;
        reject(&bad, &format!("byte {at}"));
    }
    assert_eq!(
        verify_with(
            &claim,
            &config(16).unwrap(),
            &[&proof[..scalars], &[0], &proof[scalars..]].concat()
        ),
        Err(VerifierError::ProofNotConsumed)
    );
}

/// A claim of another number of coordinates, one of leanPCS's sizes or not, verifies under no proof, and a proof of
/// another length under no claim; the verifier, the replay and the decoder panic on none.
#[test]
fn malformed_opening_proofs_never_verify_nor_panic() {
    let (claim, proof) = prove(16, 5);
    let twice = proof.repeat(2);
    for n in [0, 1, 15, 16, 17, 32, 33, 255, 256, 272] {
        let mut other = claim.clone();
        other.point.resize(n, E::ZERO);
        for bytes in [&[][..], &proof[..1], &proof[..proof.len() - 1], &proof[..], &twice[..]] {
            let honest = n == 16 && bytes.len() == proof.len();
            let verdicts = (verify(&other, bytes), replay(&other, bytes).is_ok());
            assert_eq!(verdicts, (honest, honest), "n = {n}, {} bytes", bytes.len());
        }
        // A claim of more than 255 coordinates encodes its count modulo 256, with another length.
        let decodes = LeanPcsClaim::decode(&other.encode()).is_some();
        assert_eq!(decodes, (16..=MAX_VARIABLES).contains(&n), "n = {n}");
    }
}

/// At `2^18` only level 1 grinds (9 bits; level 0 is in the unique-decoding regime). Grinding 2 bits there instead,
/// the nonce fails the shape's 9-bit check. Grinding at every level (`1, 2, 3` bits), the opening proof verifies with
/// those bits; with the shape's, level 0's nonces are read as its rounds' scalars and the next root is read where it
/// is not.
#[test]
fn an_opening_proof_grinds_the_bits_of_its_levels() {
    let shape = config(18).unwrap();
    assert_eq!(shape.fold_grinding_bits, [0, 9, 0], "the shape's grinds at 2^18");
    for (bits, refusal) in [
        (vec![0, 2, 0], VerifierError::GrindingNonce),
        (vec![1, 2, 3], VerifierError::MerkleRootMismatch),
    ] {
        let mut rng = StdRng::seed_from_u64(11);
        let mut committed = commit(words(18, &mut rng));
        committed.config.fold_grinding_bits = bits.clone();
        let mut config = config(18).unwrap();
        config.fold_grinding_bits = bits.clone();
        let (claim, proof) = open(committed, &point(18, &mut rng));
        assert_eq!(verify_with(&claim, &config, &proof), Ok(()), "{bits:?}");
        assert_eq!(verify_with(&claim, &shape, &proof), Err(refusal), "{bits:?}");
    }
}

/// A stored word changed after the commitment leaves the oracle as it was. The final sumcheck rejects the opening
/// proof.
#[test]
fn a_false_opening_proof_fails_the_final_check() {
    let mut rng = StdRng::seed_from_u64(7);
    let mut committed = commit(words(17, &mut rng));
    committed.words[5] ^= 1;
    let (claim, proof) = open(committed, &point(17, &mut rng));
    assert_eq!(
        verify_with(&claim, &config(17).unwrap(), &proof),
        Err(VerifierError::WhirTerminal)
    );
}

/// The Keccak-256 digest of `bytes`, in hexadecimal.
fn keccak_hex(bytes: &[u8]) -> String {
    crate::hex(&keccak_hash(bytes).0)
}

/// Limb `b` of the test claim's value.
fn value_limb(b: usize) -> u64 {
    0x0102_0304_0506_0708 + 0x1010_1010_1010_1010 * b as u64
}

fn claim() -> LeanPcsClaim {
    LeanPcsClaim {
        commitment: Commitment {
            root: Digest([7; DIGEST_BYTES]),
        },
        point: (0..16).map(|i| E::new(i, 0, i)).collect(),
        value: E::new(value_limb(0), value_limb(1), value_limb(2)),
    }
}

/// `version || n || root || point || value`, an element `sum_b c_b y^b` the big-endian bytes of
/// `sum_b c_b 2^(64 b)`.
#[test]
fn the_claim_bytes_follow_the_layout() {
    let claim = claim();
    let bytes = claim.encode();
    let value = [value_limb(0), value_limb(1), value_limb(2)];
    let limbs = (0..16).map(|i| [i, 0, i]).chain([value]);
    let mut expected = [&[VERSION, 16][..], &[7; DIGEST_BYTES]].concat();
    expected.extend(
        limbs
            .flat_map(|[c_0, c_1, c_2]| [c_2, c_1, c_0].map(u64::to_be_bytes))
            .flatten(),
    );
    assert_eq!(bytes, expected);
    assert_eq!(bytes.len(), claim_len(16));
    assert_eq!(LeanPcsClaim::decode(&bytes), Some(claim));
}

#[test]
fn a_malformed_claim_does_not_decode() {
    let bytes = claim().encode();
    let head = 2 + DIGEST_BYTES;
    let with = |n: usize| {
        let mut bytes = [&[VERSION, n as u8][..], &bytes[2..head + EXT_BYTES]].concat();
        bytes.resize(claim_len(n), 0);
        bytes
    };
    let mut version = bytes.clone();
    version[0] = VERSION + 1;
    assert!(LeanPcsClaim::decode(&with(MAX_VARIABLES)).is_some());
    for (name, bad) in [
        ("a wrong version", version),
        ("one byte more", [&bytes[..], &[0]].concat()),
        ("one byte less", bytes[..bytes.len() - 1].to_vec()),
        ("a missing value", bytes[..bytes.len() - EXT_BYTES].to_vec()),
        ("n below the range", with(15)),
        ("n above the range", with(MAX_VARIABLES + 1)),
        ("one byte", vec![VERSION]),
    ] {
        assert_eq!(LeanPcsClaim::decode(&bad), None, "{name}");
    }
}

/// The digests of the commitment, of the claim and of the proof of random words of `2^n` at a random point.
fn digests(n: usize) -> [String; 3] {
    let mut rng = StdRng::seed_from_u64(0xB17E5 + n as u64);
    let committed = commit(words(n, &mut rng));
    let public = committed.commitment();
    let (claim, proof) = open(committed, &point(n, &mut rng));
    assert_eq!(claim.commitment, public);
    assert!(verify(&claim, &proof));
    [
        keccak_hex(&claim.commitment.root.0),
        keccak_hex(&claim.encode()),
        keccak_hex(&proof),
    ]
}

/// `(n, [commitment, claim, proof])`.
type Reference = (usize, [&'static str; 3]);

#[rustfmt::skip]
const PINNED: [Reference; 5] = [
    (16, [
        "87e0ab78609ea564990cacaa989fa6a47e5ed1e2033bfc7fb348010617e3b14a",
        "19428bd3e892eab665fbd345ad9e5e7932a98f0603abb8a43506cd44cce40ab1",
        "614b59f2f03ba84b3e1f8060d6075c95b6deceb74fe173c271cb63654c3505f4",
    ]),
    (17, [
        "464dc3aad2e8ba75b1369d0b8be450c0da65e9c4ffaac09269556149d564637a",
        "ccff0f9095bd7428301214dad6297bc242f07f23253385a53085a5fee1bd6abc",
        "fc64360167152c7bd21262e34c9fb5ec60e5497a3a237a7febf651f12617251f",
    ]),
    (18, [
        "0b3e03bdd839d1457d30b2e65c2ba75a0f9eb31bb51af68ebe29bec9b8d2aba2",
        "de9a497dca1196320a40d25383371c2decba03207e738d3a229eb3b43b493bf3",
        "fa16d4eaaf7658437ff489e0259f3b8bf3dc33e59464849c13b3a5c8f2eb0202",
    ]),
    (19, [
        "cb7fc511235a58e69dbeac81064f1e38863faf9a559ecf0e84750d1c2454794a",
        "dca70add1886d25f458e52d74fe27ea138d5d31b2d3d91f30e6192deea6bdb29",
        "1553b1d3b2b81f94658e33501633b245490356430be06560e7e6b3ab328b65b5",
    ]),
    (20, [
        "4b684432e6fffa500101d8a39023ffa23b5ffdb31c13e54d9dc6f5cb3408c199",
        "32adb610ae508dca9255ffefe31e5c72ec854e96bf026c05385c938c84d142fc",
        "5e4fd39235588f5ee7b79f5eb932dde01336c9a9b8306b0e161cbf47f07133a6",
    ]),
];

#[rustfmt::skip]
const PINNED_LARGE: [Reference; 3] = [
    (24, [
        "f8105ebd6aeab29b2e3f5a7842dda1c9f1c466542cb0a692826ae2c922941359",
        "d54db49a00bcb24515b04f8184046e4a866c99d925e501771c4705afde7e10cb",
        "776a060a0c58c9c930c4417698060397d1fe51eec6026006c9fa15dd85c63f1f",
    ]),
    (26, [
        "e00d377d3b304e93eda27e0b0aecd37991ae9fef8fa684ad19c5ab6d6b47dfe0",
        "1860255a7e0a673aa7797c95cdea9e1933af47a9b5a879a1c577df675db3032d",
        "69d5d6d1767569f2fab8673bf80fdcc524d3effa3df761384ef91cc06f14c01e",
    ]),
    (28, [
        "2c2664e02eae53650bf7445cd75f82decd3efa4804d00f68db151d14bb22d9dd",
        "d05f65188fa63a053917cd7de55eb5e0d84e98021f5d42a88f979847ba11ed2f",
        "a84db335db9c25278bab7271930c6af00718dc80364af6c37e44ea81fd087cc7",
    ]),
];

fn check(references: &[Reference]) {
    for &(n, expected) in references {
        assert_eq!(digests(n), expected, "n = {n}");
    }
}

/// Pins the commitment, the claim and the proof of fixed inputs at `n = 16..20`.
#[test]
fn the_bytes_are_pinned_at_each_size() {
    check(&PINNED);
}

#[test]
#[ignore = "commits to up to 2^28 words"]
fn the_bytes_are_pinned_at_large_sizes() {
    check(&PINNED_LARGE);
}
