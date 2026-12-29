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
        "6167d852b42e31a0c186d1a3621808cdeaed097c69cdbe15c0b2bc27ac2d181c",
        "2f62b374026ee81fb976b1c0485a922bcf9e6b7bda29bf015d98d70f3ba43040",
        "f64968cc66a9636fea2c2c83d11086e32cd6b4352a03391bb8db7fb876e0ec0a",
    ]),
    (17, [
        "632ea696131d0d8ec996e29c829097a60f3cb65e79f016c883a27854ddfb243d",
        "4d67f6b1e377c1ade9f9fbf0de4c4d1207353ee878dc3cde2f2cfd301f85b97a",
        "59033b26480491a837b35aa055820d8cb95b77eabfdb42bcddb4b4533969cda2",
    ]),
    (18, [
        "4e3f9d1dccc2c37976025cca5c1523c2fbed1463ffb90ae9ad72e13e48fddd26",
        "e2d181b949f3139fe95966d0fe6cd8890a6ed32e437951771a700ae7d6193c88",
        "c4f51037c8ade6f53542713b7a08157839353b43fa037c3116404bd53887cebf",
    ]),
    (19, [
        "b68d7261d3fe276aaa3a2edb6976df6061b58dea51ec3e4a70e577f7bd2cc5cf",
        "8170491ce32a59693ff747396afa6c838842d5223215e61b877325307b01e651",
        "7c984d314fdd610aae3163428e67b51ffb1cfa013f3eab4f7b33f68da7d73947",
    ]),
    (20, [
        "e3e5dc9f7c2a39a994987d60967e802230a48c4db703e3602971fcf85350f24f",
        "d1855e9e139dd33240f83b4f1fa968ea7da612232551fe3ccfdcc1c26b1a479b",
        "57d05af6474694b0f8e726df1c1a1c69ab1dfe8fb2b2976783b3e438a38ecfa3",
    ]),
];

#[rustfmt::skip]
const PINNED_LARGE: [Reference; 3] = [
    (24, [
        "4cea374379e407278e1e35818904b7c616d97eb88786013183e36854fb06d6f6",
        "9688e3b4218ed660d92f58dc4479904374ece743805aeda91431519e39218d04",
        "197fda251cd0bfe7315e047a979900795c8e3dca5aff39edb0be7dab188dc1ff",
    ]),
    (26, [
        "7902779b0c4ac45f66536f6f3b3fabe12edf92a005195c195eb73ddc9d76af8e",
        "cce936d842b3ebbe21b2d5737d5220b8b1986de70b935464dd526c44cbdfc4e8",
        "ed34d59cacd9a8a907f17ae8c256833b9d351c8187c80f39d353a11593c2ecf0",
    ]),
    (28, [
        "248869cf247ef1aa4f95c83f3d39832cf312e65bb4d462dd9f752c4d2727e51c",
        "a969f81d87ec919cad0d62afb69317eddba0324bec4552b0dfef8d941629af6f",
        "31a5e1fcfade22e702aa154c05240c497c6f20032182416546275136b5a04285",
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
