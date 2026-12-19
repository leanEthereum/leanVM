use lean_pcs_verifier::{
    Commitment, DIGEST_BYTES, Digest, EXT_BYTES, LOG_INV_RATE, MAX_VARIABLES, PcsClaim, VERSION, config, ood_point,
    verify, verify_at_rate, verify_with,
};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, VerifierError};

use crate::{
    CommitOptions, Committed, LaneShape, commit, commit_at_rate, commit_leading, commit_leading_with, open, open_claim,
    open_many, zk,
};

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

/// Levels that grind other bits than their shape's open and verify with those bits, and not with the shape's.
#[test]
fn an_opening_grinds_the_bits_of_its_levels() {
    let mut rng = StdRng::seed_from_u64(11);
    let mut committed = commit(words(16, &mut rng));
    for (index, bits) in committed.oracle.head.config.fold_grinding_bits.iter_mut().enumerate() {
        *bits = 1 + index as u32;
    }
    let mut config = config(16, LOG_INV_RATE).unwrap();
    config.fold_grinding_bits = committed.oracle.head.config.fold_grinding_bits.clone();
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
        ("a false answer", |committed| {
            committed.oracle.head.commitment.ood += E::ONE
        }),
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
    let hex = |bytes: &[u8]| -> String {
        primitives::hash::hash(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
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
            "2a80f3d4981051adb26ad6d3cd7b015e0eae40e95737160ca3decb67ebb75676",
        ),
        (
            (19, 3),
            "7eb77bb1520b8e9333e60a28aa91471e446010e7370646239a13d791ef095749",
            "7b4281a926b563ad71da85fa424e03e42147a3991c62fd23b768c33857b0c3c7",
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

fn hex(bytes: &[u8]) -> String {
    primitives::hash::hash(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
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
        "19879f6c149eed8630ec9cccafcc1744c72ce80efa6a5ed16386c4fdcf779532",
    ]),
    (17, [
        "05a44a7a92e9fabc2a1ded368e254451fb1812c4300352a3903721d836c95d72",
        "55644e4381f83017fa473ef7b58182ef863bfe5d17c46e061c90d8fee65f289c",
        "6979c4181753a33c3c6cde622dde26d4cb603a5038e20e15f1fc1eb5fd4f206a",
    ]),
    (18, [
        "f07eab0f83f8bd2dd0d01bcadce35dec67d1beaeeb368284e97dfdea021304aa",
        "e525949f0a09e942dfdd08103a0323431894f51303b450f4fdaf209f648dbfb3",
        "ff3f0101021affa12834a662bed828cebe781cd36cd19c0019a811381bee64e1",
    ]),
    (19, [
        "3e9c8f1c0b475c2ee4cc6faca92d737d4ff7fa5dbf5b5a98913528c077ca367e",
        "cd5b69840a9a2def2775e3358932697b88d4dd91547f849bd95c90f9ba65ddec",
        "5499214c97a34e7972215e011ee0470992bdfdf742216513e9f52100171c0d62",
    ]),
    (20, [
        "a0005622067eb00ecacb91a5b95dfb82fc48a21f1471eb501474eabe2e3d7365",
        "2828f526c3186808277ece01e2a471430f19b709ffb1f3da139968b39a0a1c3a",
        "76f4d6fcb3596dbd85103b9527b60e19923b1bf93ef0f49829e53bbe25d10cd1",
    ]),
];

#[rustfmt::skip]
const PLAIN_LARGE: [Reference; 3] = [
    (24, [
        "97d2c3e367ad9baf80498587f72a9fa5114a37a74c2d5a14f55cfc2daa9f2fd7",
        "a4914d679b40729f7e31708a4058afe3328f7f710b23a827d75b2f1b16ef9bc0",
        "befc52aed419c1c95a61f604bb91e95f152af8b0319189d10c9469d9099d0344",
    ]),
    (26, [
        "9b0aa321fa14ebe1639bb0b4c5ed74038886ca822bab27f9a40133675d8cd009",
        "f04b1d7a5c004e8bf716968f298cc50a7a5130a61715f1150645b2ade01cb312",
        "ad8ee7e35f683b2f8c5d51770d416b6f3bac2769b698da0d38d50d5d6510e48a",
    ]),
    (28, [
        "3a63aa961fb1bb1d29ca5d114dfaaa8f0f14482bc872a6bfd55d49c0ca891cea",
        "1c9391bf71576a15a129ef0cd8125917d576d3e7f0a8822f09c6f6e9185f9d31",
        "14e8062a02737010ddb4b7305bcff88f0d6ea21ba7a77ba2cf37c99301831c0a",
    ]),
];

#[rustfmt::skip]
const ZK: [Reference; 3] = [
    (18, [
        "70fc7310e4645115b8c88c1ac8b9d19a39a06b96fb6e7d091ebb075aee30ddd2",
        "bc4da3afc061c73519cf57d72bca5adb2fdf7d8bfacee40a6ffe81e5a0ce8aa2",
        "af554ae13e17043b6a1212faf48696f7b4bc77543b78b751f4bb6280ebef6dba",
    ]),
    (19, [
        "b433a5c0aab5aa4db4a8bd0d0d1ec7c8a7d1ed099b7e6f3ba964ab264f2c96f1",
        "e919ec34043863497d5c4d50dc048fb84d0a3c2bacc1226dec8cf30be4008ed8",
        "6d8e6784be56c815eec810126b82652b3e5968e8704dab7046840088f330ccdd",
    ]),
    (20, [
        "ff232c77c866d172c1fd4757582123f1b88e4046881dc64ff4c971c75e9c0293",
        "1dfba645d5d7b2058b12faee77fc8a304d0fc5c5f726c38e299a2d184dd7374a",
        "8f29cbd9baaf1ad0d6ebf47f5a914d62d0e97735a86499e74e9aee19e44dc7a6",
    ]),
];

#[rustfmt::skip]
const ZK_LARGE: [Reference; 3] = [
    (24, [
        "6cf4b5b7cdc4d9a064940c5b6a2e57cfd267a387b16880fd8e9551f4f4cf8847",
        "ddd299d8539cc9a796663e517a75b8b27cb9dc690c2ee984e77460b3b977efbd",
        "de63cc91fb63d44e7825129fa675acf6ba2bc19744699d0e5530f3cfb64807dd",
    ]),
    (26, [
        "7035fdc86269840816e0cc9f8961bc22a31e32155b0ae1c0e068d5d6c938d745",
        "4c0ca2b4c7adbc93ff16b84b1f69ba64851e2c235903f536a299072b9677c8ed",
        "0cf1fe975bb6128bf87876bd4db08236fd723b759366a9403037e83b170ed13c",
    ]),
    (28, [
        "772b10e2085fb21df31b65e87ef7c3738f03b3086a401a4d1dbc579e248bb77c",
        "06842ed8a80db7a7540ee44a3bb50ed9fb3b47dca96d19795b56382c971071ad",
        "3d26fad7a72d13ba32c3c658c68bc1e00221a5788bb65f7ae28b6384c2994651",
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

/// A commitment to the leading lanes of a table is the commitment to the table with its zeros written out, and so are
/// its openings, which verify.
#[test]
fn leading_lanes_give_the_bytes_of_the_zero_extended_table() {
    let n = 17;
    let lane = 1usize << (n - 6);
    for lanes in [1usize, 5, 40, 63] {
        let mut rng = StdRng::seed_from_u64(31 + lanes as u64);
        let leading = words(n, &mut rng)[..lanes * lane].to_vec();
        let mut table = leading.clone();
        table.resize(1 << n, F64::ZERO);
        let point = point(n, &mut rng);
        let (short, full) = (commit_leading(leading.clone(), n), commit(table.clone()));
        assert!(short.words() == leading && full.words() == table, "{lanes} lanes");
        assert_eq!(short.commitment(), full.commitment(), "{lanes} lanes");
        let (claim, proof) = open(short, &point);
        assert!(verify(&claim, &proof), "{lanes} lanes");
        assert_eq!((claim, proof), open(&full, &point), "{lanes} lanes");
        assert_eq!(full.into_words(), table, "{lanes} lanes");
    }
}

/// A commitment told its lanes' shapes, or asked to keep no codeword, in one piece a coset or several, is the plain one,
/// and so are its openings, which verify: zero lanes, sparse lanes of several periods, offsets and runs, some wrapping past their period, in runs of
/// eight lanes that share a shape and alone.
#[test]
fn lane_shapes_leave_the_bytes_unchanged() {
    let n = 20;
    let lane = 1usize << (n - 6);
    fn sparse(log_period: u32, offset: usize) -> LaneShape {
        run(log_period, offset, 1)
    }
    fn run(log_period: u32, offset: usize, len: usize) -> LaneShape {
        LaneShape::Sparse {
            log_period,
            offset,
            len,
        }
    }
    type Layout = (usize, fn(usize) -> LaneShape);
    let layouts: [Layout; 5] = [
        (64, |l| match l {
            ..24 => LaneShape::Dense,
            24..60 => sparse(8, l % 256),
            _ => LaneShape::Zero,
        }),
        (40, |l| {
            [
                LaneShape::Zero,
                sparse(3, 5),
                sparse(12, 4095),
                sparse(1, 0),
                LaneShape::Dense,
            ][l / 8]
        }),
        (37, |l| {
            [
                LaneShape::Zero,
                sparse(0, 0),
                sparse(4, l % 16),
                sparse(15, 3),
                sparse(14, l),
            ][l % 5]
        }),
        (50, |l| {
            [
                run(4, 14, 3),
                run(8, l, 2 + l % 7),
                run(10, 1000, 64),
                run(12, 7, 100),
                run(3, 2, 5),
            ][l % 5]
        }),
        (64, |l| match l {
            ..13 => run(16, 3000 * l, 4096),
            13..49 => sparse(10, l),
            49..53 => LaneShape::Zero,
            _ => LaneShape::Dense,
        }),
    ];
    for (k, (lanes, shape)) in layouts.into_iter().enumerate() {
        let shapes: Vec<LaneShape> = (0..lanes).map(shape).collect();
        let mut rng = StdRng::seed_from_u64(61 + k as u64);
        let words: Vec<F64> = (0..shapes.len() * lane)
            .map(|i| {
                if shapes[i / lane].allows(i % lane) {
                    rng.random()
                } else {
                    F64::ZERO
                }
            })
            .collect();
        let points = [point(n, &mut rng), point(n, &mut rng)];
        let plain = commit_leading(words.clone(), n);
        let want = open_many(&plain, &points);
        assert!(want.iter().all(|(claim, proof)| verify(claim, proof)), "layout {k}");
        for (shapes, keep_codeword, parts) in [
            (&shapes[..], true, 1),
            (&shapes[..], false, 1),
            (&[][..], false, 1),
            (&shapes[..], false, 4),
            (&[][..], false, 1 << 10),
        ] {
            let options = CommitOptions {
                shapes,
                keep_codeword,
                parts,
            };
            let context = format!(
                "layout {k}, {} shapes, keep {keep_codeword}, {parts} parts",
                shapes.len()
            );
            let committed = commit_leading_with(words.clone(), n, &options);
            assert_eq!(committed.commitment(), plain.commitment(), "{context}");
            assert_eq!(open_many(&committed, &points), want, "{context}");
            assert_eq!(open(committed, &points[1]), want[1], "{context}");
        }
    }
}

/// A commitment opened by reference stays whole for the next opening, and an opening by reference is the one by value.
#[test]
fn a_commitment_opens_again_by_reference() {
    let mut rng = StdRng::seed_from_u64(41);
    let committed = commit(words(17, &mut rng));
    let points = [point(17, &mut rng), point(17, &mut rng)];
    let openings: Vec<_> = points.iter().map(|p| open(&committed, p)).collect();
    for (claim, proof) in &openings {
        assert!(verify(claim, proof));
        assert_eq!(claim.commitment, committed.commitment());
    }
    assert_ne!(openings[0].1, openings[1].1);
    assert_eq!(open(&committed, &points[0]), openings[0]);
    assert_eq!(open(committed, &points[0]), openings[0]);
}

/// A commitment to leading lanes opens by reference and by `open_many` as the zero-extended table does, with each
/// opening's rows padded by the zeros the proof carries.
#[test]
fn leading_lanes_open_by_reference_as_the_table() {
    let n = 17;
    let lane = 1usize << (n - 6);
    let mut rng = StdRng::seed_from_u64(71);
    let leading = words(n, &mut rng)[..5 * lane].to_vec();
    let mut table = leading.clone();
    table.resize(1 << n, F64::ZERO);
    let points: Vec<Vec<E>> = (0..3).map(|_| point(n, &mut rng)).collect();
    // Each opening alone, by value, of the table's own commitment.
    let alone: Vec<_> = points.iter().map(|p| open(commit(table.clone()), p)).collect();
    let short = commit_leading(leading, n);
    assert_eq!(open(&short, &points[0]), alone[0]);
    assert_eq!(open_many(&short, &points), alone);
}

/// An opening by reference at a rate above `1/2` is the opening by value, and verifies.
#[test]
fn a_commitment_at_a_lower_rate_opens_by_reference() {
    let n = 17;
    for log_inv_rate in 2..=4 {
        let mut rng = StdRng::seed_from_u64(81 + log_inv_rate as u64);
        let committed = commit_at_rate(words(n, &mut rng), log_inv_rate);
        let point = point(n, &mut rng);
        let (claim, proof) = open(&committed, &point);
        assert!(
            verify_at_rate(&claim, log_inv_rate, &proof).is_ok(),
            "rate 1/2^{log_inv_rate}"
        );
        assert_eq!(open(committed, &point), (claim, proof), "rate 1/2^{log_inv_rate}");
    }
}

/// Openings by reference of one commitment from several threads at once are the openings made one after another.
#[test]
fn threads_open_one_commitment_at_once() {
    let n = 17;
    let mut rng = StdRng::seed_from_u64(91);
    let committed = commit(words(n, &mut rng));
    let points: Vec<Vec<E>> = (0..4).map(|_| point(n, &mut rng)).collect();
    let together: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = points.iter().map(|p| scope.spawn(|| open(&committed, p))).collect();
        threads.into_iter().map(|t| t.join().expect("an opening")).collect()
    });
    let one_by_one: Vec<_> = points.iter().map(|p| open(&committed, p)).collect();
    assert_eq!(together, one_by_one);
}

/// An opening of a claim is the opening at its point, and verifies. Without debug assertions, a claim of a wrong value
/// gets a proof that does not verify.
#[test]
fn a_claim_opens_as_its_point() {
    let n = 17;
    let mut rng = StdRng::seed_from_u64(101);
    let committed = commit(words(n, &mut rng));
    let (claim, proof) = open(&committed, &point(n, &mut rng));
    assert_eq!(open_claim(&committed, &claim), proof);
    if !cfg!(debug_assertions) {
        let wrong = PcsClaim {
            value: claim.value + E::ONE,
            ..claim.clone()
        };
        assert!(!verify(&wrong, &open_claim(&committed, &wrong)));
    }
}

/// A commitment split into its prover's state and its words opens, the words given back borrowed or owned, as the
/// whole commitment does; the out-of-domain projection travels with the state.
#[test]
fn a_commitment_opens_from_its_parts() {
    let n = 17;
    let mut rng = StdRng::seed_from_u64(111);
    let table = words(n, &mut rng);
    let points: Vec<Vec<E>> = (0..2).map(|_| point(n, &mut rng)).collect();
    let want: Vec<_> = points.iter().map(|p| open(commit(table.clone()), p)).collect();
    let (oracle, words) = commit(table).into_parts();
    assert_eq!(oracle.open(&words, &points[0]), want[0]);
    assert_eq!(oracle.open_many(&words, &points), want);
    let committed = Committed::from_parts(oracle, words);
    assert_eq!(open_many(&committed, &points), want);
    assert_eq!(open(committed, &points[1]), want[1]);
}

/// Words of another length are refused, and with debug assertions so are other words of the same length.
#[test]
#[should_panic(expected = "the committed words")]
fn a_commitment_refuses_other_words() {
    let mut rng = StdRng::seed_from_u64(113);
    let (oracle, mut words) = commit(words(17, &mut rng)).into_parts();
    if cfg!(debug_assertions) {
        words[3] += F64::ONE;
    } else {
        words.pop();
    }
    oracle.open(&words, &point(17, &mut rng));
}

/// Each proof of `open_many` is the proof `open` gives alone, from a commitment that shares nothing with the others, and
/// it verifies.
#[test]
fn open_many_gives_the_proofs_of_each_opening_alone() {
    for count in [1, 2, 3] {
        let mut rng = StdRng::seed_from_u64(51);
        let table = words(17, &mut rng);
        let points: Vec<Vec<E>> = (0..count).map(|_| point(17, &mut rng)).collect();
        let many = open_many(&commit(table.clone()), &points);
        assert_eq!(many.len(), count);
        for ((claim, proof), point) in many.iter().zip(&points) {
            assert!(verify(claim, proof));
            let alone = open(commit(table.clone()), point);
            assert_eq!((claim, proof), (&alone.0, &alone.1), "{count} points");
        }
    }
}
