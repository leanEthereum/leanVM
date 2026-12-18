use lean_pcs_verifier::{
    Commitment, DIGEST_BYTES, Digest, EXT_BYTES, LOG_INV_RATE, MAX_VARIABLES, PcsClaim, VERSION, config, ood_point,
    verify, verify_at_rate, verify_with,
};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, VerifierError};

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
