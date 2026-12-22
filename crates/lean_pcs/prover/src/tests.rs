use std::collections::BTreeSet;

use lean_pcs_verifier::{
    Commitment, DIGEST_BYTES, Digest, EXT_BYTES, LOG_INV_RATE, MAX_VARIABLES, PcsClaim, Replay, ShakePath, VERSION,
    config, ood_point, replay, shake256_320, verify, verify_at_rate, verify_with,
};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, QUERY_GRINDING_BITS, VerifierError, WhirConfig};

use crate::{Committed, commit, commit_at_rate, open, zk};

/// The shapes `(n, log_inv_rate)` of three and of four levels, at each rate exponent.
#[rustfmt::skip]
const SHAPES: [(usize, usize); 12] = [
    (16, 1), (16, 2), (16, 3), (16, 4), (17, 1), (17, 2), (17, 3), (17, 4), (20, 1), (20, 2), (20, 3), (20, 4),
];

fn point(n: usize, rng: &mut StdRng) -> Vec<E> {
    (0..n).map(|_| E::from(rng.random::<F192>())).collect()
}

fn words(n: usize, rng: &mut StdRng) -> Vec<F64> {
    (0..1 << n).map(|_| rng.random()).collect()
}

/// The claim at a random point on a commitment to random words, and its proof.
fn prove((n, log_inv_rate): (usize, usize), seed: u64) -> (PcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let committed = commit_at_rate(words(n, &mut rng), log_inv_rate);
    let commitment = committed.commitment();
    let (claim, proof) = open(committed, &point(n, &mut rng));
    assert_eq!(claim.commitment, commitment);
    (claim, proof)
}

#[test]
fn an_honest_opening_verifies() {
    for shape in SHAPES {
        let (claim, proof) = prove(shape, shape.0 as u64);
        assert!(verify_at_rate(&claim, shape.1, &proof).is_ok(), "shape {shape:?}");
        assert_eq!(verify(&claim, &proof), shape.1 == LOG_INV_RATE, "shape {shape:?}");
    }
}

/// A truncated proof and a changed byte are rejected, and so is a byte that no step reads, between the scalars and
/// the Merkle openings.
#[test]
fn a_changed_proof_is_rejected() {
    let config = config(17, LOG_INV_RATE).unwrap();
    let (claim, proof) = prove((17, LOG_INV_RATE), 7);
    let proof_len = proof.len();
    assert!(!verify(&claim, &proof[..proof_len - 1]), "a truncated proof");
    // A round, another, bytes in the middle and at the end.
    for position in [0, 2 * EXT_BYTES, proof_len / 2, proof_len - 300, proof_len - 1] {
        let mut changed = proof.clone();
        changed[position] ^= 1;
        assert!(!verify(&claim, &changed), "byte {position}");
    }
    // Each level sends two scalars a fold and a nonce for its queries, each level before the last a root of two
    // scalars and an out-of-domain value, and the last one its polynomial and two scalars a variable of it. A level
    // with a fold grind sends a nonce a fold too.
    let levels = config.folds.iter().zip(&config.fold_grinding_bits);
    let rounds: usize = levels.map(|(fold, &bits)| 1 + (2 + usize::from(bits > 0)) * fold).sum();
    let last_vars = 17 - config.folds.iter().sum::<usize>();
    let scalars = rounds + 3 * (config.folds.len() - 1) + (1 << last_vars) + 2 * last_vars;
    let at = EXT_BYTES * scalars;
    assert_eq!(
        verify_at_rate(&claim, LOG_INV_RATE, &[&proof[..at], &[0], &proof[at..]].concat()),
        Err(VerifierError::ProofNotConsumed)
    );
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
    for paths in &replay.openings {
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

/// The replay of an honest opening accounts for every byte of the proof. Each level has one path a query, which
/// climbs from a position of the level's tree to its root: the claim's at level 0, then the one the level before sent.
#[test]
fn a_replay_is_what_the_verifier_reads() {
    let (claim, proof) = prove((16, LOG_INV_RATE), 41);
    assert!(verify(&claim, &proof));
    let read = replay(&claim, &proof).expect("an honest opening");
    assert_eq!(replay(&claim, &proof), Ok(read.clone()), "a second replay");
    assert_eq!(proof_of(&read), proof);

    let config = config(16, LOG_INV_RATE).unwrap();
    let mut roots = vec![claim.commitment.root];
    roots.extend(root_positions(&config).into_iter().map(|at| {
        let (low, high) = (read.scalars[at], read.scalars[at + 1]);
        assert_eq!(high.c2, 0);
        let words = [low.c0, low.c1, low.c2, high.c0, high.c1].map(u64::to_le_bytes);
        Digest(words.as_flattened().try_into().unwrap())
    }));
    assert_eq!(read.openings.len(), config.folds.len());
    let mut variables = 16;
    let mut repeated = 0;
    for (level, paths) in read.openings.iter().enumerate() {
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
/// leaves nothing to the next replay.
#[test]
fn a_replay_rejects_what_the_verifier_rejects() {
    let (claim, proof) = prove((16, LOG_INV_RATE), 43);
    let honest = replay(&claim, &proof).expect("an honest opening");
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
}

/// Levels that grind other bits than their shape's open and verify with those bits, and not with the shape's.
#[test]
fn an_opening_grinds_the_bits_of_its_levels() {
    let mut rng = StdRng::seed_from_u64(11);
    let mut committed = commit(words(16, &mut rng));
    for (index, bits) in committed.config.fold_grinding_bits.iter_mut().enumerate() {
        *bits = 1 + index as u32;
    }
    let mut config = config(16, LOG_INV_RATE).unwrap();
    config.fold_grinding_bits = committed.config.fold_grinding_bits.clone();
    let (claim, proof) = open(committed, &point(16, &mut rng));
    assert_eq!(verify_with(&claim, &config, &proof), Ok(()));
    assert_eq!(
        verify_at_rate(&claim, LOG_INV_RATE, &proof),
        Err(VerifierError::GrindingNonce)
    );
}

/// A changed out-of-domain value or stored word leaves the oracle as it was. The final sumcheck rejects the opening.
#[test]
fn a_false_opening_fails_the_final_check() {
    type Change = fn(&mut Committed);
    let changes: [(&str, Change); 2] = [
        ("a false answer", |committed| committed.commitment.ood += E::ONE),
        ("a changed word", |committed| committed.words[5] += F64::ONE),
    ];
    for (name, change) in changes {
        let mut rng = StdRng::seed_from_u64(7);
        let mut committed = commit(words(17, &mut rng));
        change(&mut committed);
        let (claim, proof) = open(committed, &point(17, &mut rng));
        assert_eq!(
            verify_at_rate(&claim, LOG_INV_RATE, &proof),
            Err(VerifierError::WhirTerminal),
            "{name}"
        );
    }
}

/// The Keccak-256 digest of `bytes`, in hexadecimal.
fn hex(bytes: &[u8]) -> String {
    primitives::hash::hash(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Limb `b` of the test claim's value.
fn value_limb(b: usize) -> u64 {
    0x0102_0304_0506_0708 + 0x1010_1010_1010_1010 * b as u64
}

fn claim() -> PcsClaim {
    PcsClaim {
        commitment: Commitment {
            root: Digest([7; DIGEST_BYTES]),
            ood: E::new(2, 3, 0),
        },
        point: (0..16).map(|i| E::new(i, 0, i)).collect(),
        value: E::new(value_limb(0), value_limb(1), value_limb(2)),
    }
}

/// `version || n || root || ood || point || value`, an element `sum_b c_b y^b` the big-endian bytes of
/// `sum_b c_b 2^(64 b)`.
#[test]
fn the_claim_bytes_follow_the_layout() {
    let claim = claim();
    let bytes = claim.encode();
    let value = [value_limb(0), value_limb(1), value_limb(2)];
    let limbs = [[2, 3, 0]].into_iter().chain((0..16).map(|i| [i, 0, i])).chain([value]);
    let mut expected = [&[VERSION, 16][..], &[7; DIGEST_BYTES]].concat();
    expected.extend(
        limbs
            .flat_map(|[c_0, c_1, c_2]| [c_2, c_1, c_0].map(u64::to_be_bytes))
            .flatten(),
    );
    assert_eq!(bytes, expected);
    assert_eq!(PcsClaim::decode(&bytes), Some(claim));
}

#[test]
fn a_malformed_claim_does_not_decode() {
    let bytes = claim().encode();
    let head = 2 + DIGEST_BYTES;
    let with = |n: usize| {
        let mut bytes = [&[VERSION, n as u8][..], &bytes[2..head + EXT_BYTES]].concat();
        bytes.resize(head + EXT_BYTES * (n + 2), 0);
        bytes
    };
    let mut version = bytes.clone();
    version[0] = VERSION + 1;
    assert!(PcsClaim::decode(&with(MAX_VARIABLES)).is_some());
    for (name, bad) in [
        ("a wrong version", version),
        ("one byte more", [&bytes[..], &[0]].concat()),
        ("one byte less", bytes[..bytes.len() - 1].to_vec()),
        ("a missing value", bytes[..bytes.len() - EXT_BYTES].to_vec()),
        ("n below the range", with(15)),
        ("n above the range", with(MAX_VARIABLES + 1)),
        ("one byte", vec![VERSION]),
    ] {
        assert_eq!(PcsClaim::decode(&bad), None, "{name}");
    }
}

/// Pins the Keccak-256 digests of the out-of-domain point at the zero root and of the claims and proofs for fixed
/// inputs.
#[test]
fn the_bytes_are_pinned() {
    let samples: Vec<u8> = (ood_point(16, &Digest([0; DIGEST_BYTES])).iter())
        .flat_map(|x| x.to_bytes())
        .collect();
    assert_eq!(
        hex(&samples),
        "dd1a6382bad54aa88cc682c50bc43220f6a80f7a8c52a22d87066b98ee29d9de"
    );
    for (shape, claim_hash, proof_hash) in [
        (
            (16, 1),
            "f23338d0a65a4b36fe40af1c79eb88f446d64f0c6bbdf551bcd88f795459ecaf",
            "2e452ba0042c157b2a017cd460f82b57d5d8a8f0ece81d673dcf4f9a87df4947",
        ),
        (
            (19, 3),
            "7eb77bb1520b8e9333e60a28aa91471e446010e7370646239a13d791ef095749",
            "6d585abff0f5bbfb30e4ddc57ec931d9307359bfc328074a9b2a2be783f0809f",
        ),
    ] {
        let (claim, proof) = prove(shape, 0x5EED);
        assert_eq!(hex(&claim.encode()), claim_hash, "claim, shape {shape:?}");
        assert_eq!(hex(&proof), proof_hash, "proof, shape {shape:?}");
    }
}

/// An opening in the zero-knowledge layout is an ordinary opening of the table, whose claim is the value of the data
/// at the point, and a point in `K` gets none.
#[test]
fn a_zero_knowledge_opening_claims_the_data() {
    let mut rng = StdRng::seed_from_u64(23);
    let data = words(16, &mut rng);
    let p = point(16, &mut rng);
    let committed = zk::commit(&data, &mut rng);
    let commitment = committed.commitment();
    let (claim, proof) = zk::open(committed, &p).expect("good challenges");
    assert!(verify(&claim, &proof));
    assert_eq!(
        (claim.commitment, &claim.point),
        (commitment, &lean_pcs_verifier::zk::point(&p))
    );
    let field_point: Vec<F192> = p.iter().map(|&x| F192::from(x)).collect();
    let value = primitives::multilinear::mle_eval_par(&data, &field_point);
    assert_eq!(claim.value, E::from(value));
    let in_k: Vec<E> = (0..16).map(|i| E::new(i, 0, 0)).collect();
    assert!(zk::open(zk::commit(&data, &mut rng), &in_k).is_none());
    assert!(zk::prove(&data, &in_k, &mut rng).is_none());
    assert!(zk::prove(&data, &p, &mut rng).is_some_and(|(claim, proof)| verify(&claim, &proof)));
}

/// The digests of the commitment, of the claim and of the proof of random words of `2^n` at a random point, plain
/// (`zk` false) or in the zero-knowledge layout, whose table has `2^n` words.
fn digests(n: usize, zk: bool) -> [String; 3] {
    let mut rng = StdRng::seed_from_u64(0xB17E5 + n as u64);
    let (claim, proof) = if zk {
        let data = words(n - 2, &mut rng);
        let p = point(n - 2, &mut rng);
        zk::prove(&data, &p, &mut rng).expect("a point that hides")
    } else {
        let committed = commit(words(n, &mut rng));
        open(committed, &point(n, &mut rng))
    };
    assert!(verify(&claim, &proof));
    let commitment = [&claim.commitment.root.0[..], &claim.commitment.ood.to_bytes()].concat();
    [hex(&commitment), hex(&claim.encode()), hex(&proof)]
}

/// `(n, [commitment, claim, proof])`, plain.
type Reference = (usize, [&'static str; 3]);

#[rustfmt::skip]
const PLAIN: [Reference; 5] = [
    (16, [
        "e4c1cc14a6f13935edc56a3b6c19590710befd01f0a95d87fc1043726d24feda",
        "bcc1c1bf6927bf77b0405cb69d5633e6252261a649cb006f5d424a7ee9e229ec",
        "2e173126698ce89647dca6bd5fb1320e019955edffaf9fed5d09a5fa3a5616a1",
    ]),
    (17, [
        "05a44a7a92e9fabc2a1ded368e254451fb1812c4300352a3903721d836c95d72",
        "55644e4381f83017fa473ef7b58182ef863bfe5d17c46e061c90d8fee65f289c",
        "f7388eb05efa45b311e71c2df5abaa71f631b2f5bc03bc07c53626ffd9817837",
    ]),
    (18, [
        "f07eab0f83f8bd2dd0d01bcadce35dec67d1beaeeb368284e97dfdea021304aa",
        "e525949f0a09e942dfdd08103a0323431894f51303b450f4fdaf209f648dbfb3",
        "aa11336fe7533ee7c24171d29b9fbe762fbb36249a593fcadc8ca0ce0e90161f",
    ]),
    (19, [
        "3e9c8f1c0b475c2ee4cc6faca92d737d4ff7fa5dbf5b5a98913528c077ca367e",
        "cd5b69840a9a2def2775e3358932697b88d4dd91547f849bd95c90f9ba65ddec",
        "68e0409200f2d13764343d72372c9cf6e9246d0cc938ea2ec1604086011cafe5",
    ]),
    (20, [
        "a0005622067eb00ecacb91a5b95dfb82fc48a21f1471eb501474eabe2e3d7365",
        "2828f526c3186808277ece01e2a471430f19b709ffb1f3da139968b39a0a1c3a",
        "fcde132f4a32f2ff3e86ec742b8547d679de5ed113e38fe4788696df552b650d",
    ]),
];

#[rustfmt::skip]
const PLAIN_LARGE: [Reference; 3] = [
    (24, [
        "97d2c3e367ad9baf80498587f72a9fa5114a37a74c2d5a14f55cfc2daa9f2fd7",
        "a4914d679b40729f7e31708a4058afe3328f7f710b23a827d75b2f1b16ef9bc0",
        "db94a18154701e7cc6ae9a042dca7773cdeac376b2db0a8458983500e0cc7186",
    ]),
    (26, [
        "9b0aa321fa14ebe1639bb0b4c5ed74038886ca822bab27f9a40133675d8cd009",
        "f04b1d7a5c004e8bf716968f298cc50a7a5130a61715f1150645b2ade01cb312",
        "472956e8b3ff597cb3794f5b1d364fc2212be4f8c74940d25f776461907e06f7",
    ]),
    (28, [
        "3a63aa961fb1bb1d29ca5d114dfaaa8f0f14482bc872a6bfd55d49c0ca891cea",
        "1c9391bf71576a15a129ef0cd8125917d576d3e7f0a8822f09c6f6e9185f9d31",
        "bc4d7cf15f7c300f67608b51720b9f11c1695b7cf46a4a8e77d0314588661750",
    ]),
];

#[rustfmt::skip]
const ZK: [Reference; 3] = [
    (18, [
        "70fc7310e4645115b8c88c1ac8b9d19a39a06b96fb6e7d091ebb075aee30ddd2",
        "bc4da3afc061c73519cf57d72bca5adb2fdf7d8bfacee40a6ffe81e5a0ce8aa2",
        "b399d06d8ddce102fbd90e9f3b9a482100e5d804265c29dcfe8fcb6cdf0ca9f2",
    ]),
    (19, [
        "b433a5c0aab5aa4db4a8bd0d0d1ec7c8a7d1ed099b7e6f3ba964ab264f2c96f1",
        "e919ec34043863497d5c4d50dc048fb84d0a3c2bacc1226dec8cf30be4008ed8",
        "4a7769434e07bf6ede863356b01fd97da9b23f52836ebfc2e891ad0eb525c4f5",
    ]),
    (20, [
        "ff232c77c866d172c1fd4757582123f1b88e4046881dc64ff4c971c75e9c0293",
        "1dfba645d5d7b2058b12faee77fc8a304d0fc5c5f726c38e299a2d184dd7374a",
        "db0e3ad6ad38f95d240e34e23897060c44407bf3d3fca1efcbead30c4f247fec",
    ]),
];

#[rustfmt::skip]
const ZK_LARGE: [Reference; 3] = [
    (24, [
        "6cf4b5b7cdc4d9a064940c5b6a2e57cfd267a387b16880fd8e9551f4f4cf8847",
        "ddd299d8539cc9a796663e517a75b8b27cb9dc690c2ee984e77460b3b977efbd",
        "4a02c98ef77b89eef3531147681e2b728ac825ffa672454ef35883407e75a9e7",
    ]),
    (26, [
        "7035fdc86269840816e0cc9f8961bc22a31e32155b0ae1c0e068d5d6c938d745",
        "4c0ca2b4c7adbc93ff16b84b1f69ba64851e2c235903f536a299072b9677c8ed",
        "91756b42dce8188fda4637bc30be6f59cb38a36649ddb18a8c36b1f8364d6bca",
    ]),
    (28, [
        "772b10e2085fb21df31b65e87ef7c3738f03b3086a401a4d1dbc579e248bb77c",
        "06842ed8a80db7a7540ee44a3bb50ed9fb3b47dca96d19795b56382c971071ad",
        "9f17e987869dd46c6b1269b1fdce9b242926501418f2b3abdaf73c0386221e5a",
    ]),
];

fn check(zk: bool, references: &[Reference]) {
    for &(n, expected) in references {
        assert_eq!(digests(n, zk), expected, "n = {n}, zero-knowledge {zk}");
    }
}

/// Pins the commitment, the claim and the proof of fixed inputs at `n = 16..20`, plain and in the zero-knowledge
/// layout.
#[test]
fn the_bytes_are_pinned_at_each_size() {
    check(false, &PLAIN);
    check(true, &ZK);
}

#[test]
#[ignore]
fn the_bytes_are_pinned_at_large_sizes() {
    check(false, &PLAIN_LARGE);
    check(true, &ZK_LARGE);
}
