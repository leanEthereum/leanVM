//! leanPCS commitments, opening proofs and statements, and their aggregation, through the safe facade.
#![cfg(feature = "aggregation")]

use std::fmt::Write;
use std::sync::LazyLock;

use lean_pq::leanpcs::{self, Claim, Statement};
use lean_pq::{aggregate, aggregate_only, xmss, Aggregate, Encoding, Error, Message};

const MESSAGE: Message = [0x33; 40];

/// The commitments, values, opening proof lengths and opening proof hashes (FNV-1a 64 here) the bindings'
/// tests pin, for the seeds 1 and 2. They are what this tree's `lean_pcs` gave through `lean-pq`, not
/// known answers from elsewhere: they pin that every binding passes the same bytes through, and
/// `lean_pcs`'s own tests pin leanPCS's bytes.
const VECTORS: [(&str, &str, usize, u64); 2] = [
    (
        "8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134\
         f2b4bfa4b44751d4073fcdbea74eb845932446d08277f67808023d1fec75c11f",
        "0019894023964876000d628cda7e47f100802d6ed580eaaa",
        233_792,
        0xe173_9e3b_3232_63da,
    ),
    (
        "a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac\
         974465764aa57116c16d436431a78fe22d79db0430af129d036fc7d6671eaa1d",
        "02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
        225_248,
        0xed0e_ab5d_4174_03e9,
    ),
];

/// The statements of `[c1, c2]`, `[c2, c1]`, `[c1]`, `[c2]` and `[c1, c1]`. Every binding's tests pin
/// them, but `[c2]` in some.
const S12: &str =
    "17b3d23d42577e94ab46fbd369b404ffc31fda215775c03e65c45c32746903f376ac311c5bb731ca";
const S21: &str =
    "14aa0b7bae2757529b918bb1283ac41be61bd922cdce8180be2e9b98e46e366b969ea2c754e3deab";
const S1: &str = "d82410967bb75a5b90e89c2269cc0daca649bdccaa5f4c14cb976ddb065902220513383ba6f78ad1";
const S2: &str = "d8f0af620fd835a86c409867f75245be0d71b14e1cd8602869280733f716b31e03ccd68a5df6ee41";
const S11: &str =
    "353ed062e5e24d31a6b3e2817bdd4042c458ce6c23dc0d7a2f6f5cdd9053c58a1035f00b0b3fa877";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut hex, byte| {
        write!(hex, "{byte:02x}").unwrap();
        hex
    })
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn statement_of(hex: &str) -> Statement {
    unhex(hex).try_into().unwrap()
}

fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The `2^16` words `i + seed`.
fn words(seed: u64) -> Vec<u64> {
    (0..1 << 16).map(|i| i + seed).collect()
}

/// The point whose coordinate `j` is the element `(j + seed, 1, 2)`.
fn point(seed: u64) -> Vec<u8> {
    (0..16)
        .flat_map(|j| [2, 1, j + seed])
        .flat_map(u64::to_be_bytes)
        .collect()
}

/// The claims and opening proofs of the seeds 1 and 2, shared to commit and open once.
static OPENING_PROOFS: LazyLock<[(Claim, Vec<u8>); 2]> = LazyLock::new(|| {
    [1, 2].map(|seed| {
        leanpcs::commit(words(seed))
            .unwrap()
            .open(&point(seed))
            .unwrap()
    })
});

/// `(c1, o1)` and `(c2, o2)`.
fn opening_proofs() -> ((Claim, Vec<u8>), (Claim, Vec<u8>)) {
    let [first, second] = OPENING_PROOFS.clone();
    (first, second)
}

/// The opening proof with its last bit flipped.
fn tampered(opening_proof: &[u8]) -> Vec<u8> {
    let mut tampered = opening_proof.to_vec();
    *tampered.last_mut().unwrap() ^= 1;
    tampered
}

#[test]
fn shared_vectors() {
    for ((seed, vector), shared) in (1..).zip(VECTORS).zip(&*OPENING_PROOFS) {
        let (commitment, value, opening_proof_len, opening_proof_hash) = vector;
        let committed = leanpcs::commit(words(seed)).unwrap();
        assert_eq!(hex(&committed.commitment()), commitment);
        assert_eq!(format!("{committed:?}"), "Committed { variables: 16, .. }");
        let (claim, opening_proof) = committed.open(&point(seed)).unwrap();
        // version | n | commitment | point | value
        let bytes = claim.to_bytes();
        let expected = format!("0110{commitment}{}{value}", hex(&point(seed)));
        assert_eq!(hex(&bytes), expected);
        assert_eq!(bytes.len(), 90 + 24 * 16);
        assert_eq!(Claim::from_bytes(&bytes).unwrap(), claim);
        assert_eq!(
            (opening_proof.len(), fnv1a(&opening_proof)),
            (opening_proof_len, opening_proof_hash)
        );
        claim.verify(&opening_proof).unwrap();
        // The shared opening proofs are these.
        assert_eq!(shared, &(claim, opening_proof));
    }
    // A statement keeps the order and the repeats of its claims.
    let ((c1, _), (c2, _)) = opening_proofs();
    let statement = |claims: &[Claim]| hex(&leanpcs::statement(claims).unwrap());
    assert_eq!(statement(&[c1.clone(), c2.clone()]), S12);
    assert_eq!(statement(&[c2.clone(), c1.clone()]), S21);
    assert_eq!(statement(std::slice::from_ref(&c1)), S1);
    assert_eq!(statement(std::slice::from_ref(&c2)), S2);
    assert_eq!(statement(&[c1.clone(), c1]), S11);
}

#[test]
fn rejects_a_number_of_words_that_is_not_a_supported_power_of_two() {
    for count in [0, (1 << 16) - 1, 1 << 15, 3 << 15] {
        let error = leanpcs::commit(vec![0; count]).unwrap_err();
        assert_eq!(error, Error::InvalidLeanpcsWords { count });
    }
    assert_eq!(
        leanpcs::commit(vec![0; 65535]).unwrap_err().to_string(),
        "leanPCS commits to 2^n words with 16 <= n <= 32, got 65535 words"
    );
}

#[test]
fn a_commitment_opens_once_and_a_refused_point_leaves_it_to_open() {
    let committed = leanpcs::commit(words(1)).unwrap();
    let commitment = committed.commitment();
    let long = point(1).repeat(2);
    for actual in [0, 360, 383, 385] {
        assert_eq!(
            committed.open(&long[..actual]).unwrap_err(),
            Error::InvalidLength {
                encoding: Encoding::LeanpcsPoint,
                expected: 384,
                actual
            }
        );
    }
    let error = Error::InvalidLength {
        encoding: Encoding::LeanpcsPoint,
        expected: 384,
        actual: 383,
    };
    assert_eq!(
        error.to_string(),
        "leanPCS point must be 384 bytes, got 383"
    );
    assert_eq!(committed.open(&point(1)).unwrap(), OPENING_PROOFS[0]);
    let again = committed.open(&point(1)).unwrap_err();
    assert_eq!(again, Error::LeanpcsOpened);
    assert_eq!(
        again.to_string(),
        "this leanPCS commitment is already opened"
    );
    // It keeps its commitment.
    assert_eq!(committed.commitment(), commitment);
    assert_eq!(hex(&commitment), VECTORS[0].0);
}

#[test]
fn two_threads_open_one_commitment_once() {
    let committed = leanpcs::commit(words(1)).unwrap();
    let point = point(1);
    let results = std::thread::scope(|scope| {
        let threads = [(); 2].map(|()| scope.spawn(|| committed.open(&point)));
        threads.map(|thread| thread.join().unwrap())
    });
    assert!(results.contains(&Ok(OPENING_PROOFS[0].clone())));
    assert!(results.contains(&Err(Error::LeanpcsOpened)));
}

#[test]
fn rejects_an_opening_proof_that_does_not_prove_the_claim() {
    let ((c1, o1), (c2, o2)) = opening_proofs();
    c1.verify(&o1).unwrap();
    c2.verify(&o2).unwrap();
    for (claim, opening_proof) in [
        (&c1, &tampered(&o1)),
        (&c1, &o2),
        (&c2, &o1),
        (&c1, &vec![]),
    ] {
        assert_eq!(claim.verify(opening_proof), Err(Error::LeanpcsVerify));
    }
    assert_eq!(
        Error::LeanpcsVerify.to_string(),
        "leanPCS opening proof does not verify"
    );
    // Another value at the same point.
    let mut bytes = c1.to_bytes();
    *bytes.last_mut().unwrap() ^= 1;
    let moved = Claim::from_bytes(&bytes).unwrap();
    assert_eq!(moved.verify(&o1), Err(Error::LeanpcsVerify));
}

#[test]
fn rejects_bytes_that_are_not_a_claim() {
    let bytes = OPENING_PROOFS[0].0.to_bytes();
    let mut version = bytes.clone();
    version[0] = 2;
    let mut variables = bytes.clone();
    variables[1] = 15;
    let longer = [&bytes[..], &[0]].concat();
    for malformed in [
        &bytes[..bytes.len() - 1],
        &version,
        &variables,
        &longer,
        &[],
    ] {
        assert_eq!(
            Claim::from_bytes(malformed).unwrap_err(),
            Error::MalformedLeanpcsClaim
        );
    }
    assert_eq!(
        Error::MalformedLeanpcsClaim.to_string(),
        "malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words"
    );
    // Any bytes of a claim's length, with its version and a supported `n`, are a claim.
    for n in [16, 32] {
        let mut zeros = vec![0; 90 + 24 * usize::from(n)];
        zeros[..2].copy_from_slice(&[1, n]);
        assert_eq!(Claim::from_bytes(&zeros).unwrap().to_bytes(), zeros);
    }
}

#[test]
fn a_statement_takes_1_to_255_claims() {
    let claim = OPENING_PROOFS[0].0.clone();
    for count in [0, 256] {
        let error = leanpcs::statement(&vec![claim.clone(); count]).unwrap_err();
        assert_eq!(error, Error::LeanpcsClaimCount { count });
        assert_eq!(
            error.to_string(),
            format!("a leanPCS statement takes 1 to 255 claims, got {count}")
        );
    }
    let most = vec![claim.clone(); leanpcs::MAX_CLAIMS_PER_STATEMENT];
    let hashes = vec![leanpcs::claim_hash(&claim); leanpcs::MAX_CLAIMS_PER_STATEMENT];
    assert_eq!(
        leanpcs::statement(&most).unwrap(),
        leanpcs::statement_of_hashes(&hashes).unwrap()
    );
    for count in [0, 256] {
        assert_eq!(
            leanpcs::statement_of_hashes(&vec![hashes[0]; count]),
            Err(Error::LeanpcsClaimCount { count })
        );
    }
}

#[test]
fn aggregates_opening_proofs_alone_with_signatures_and_recursively() {
    let ((c1, o1), (c2, o2)) = opening_proofs();
    let [s12, s21, s1] = [S12, S21, S1].map(statement_of);

    // Opening proofs alone: the leaf proves the statement of their claims, not the claims.
    let leaf = aggregate(&[], &[], &[], &[(c1.clone(), o1.clone()), (c2, o2)], None).unwrap();
    assert_eq!(leaf.leanpcs_statements(), [s12]);
    assert_eq!(
        (leaf.xmss_claims(), leaf.sphincs_claims()),
        (vec![], vec![])
    );
    assert_eq!(
        format!("{leaf:?}"),
        "Aggregate { xmss_claims: 0, sphincs_claims: 0, leanpcs_statements: 1, .. }"
    );

    // The bytes are the proof alone: the receiver supplies the statements, a repeat counting once.
    let bytes = leaf.to_bytes();
    for statements in [&[s12][..], &[s12, s12]] {
        let received = Aggregate::from_bytes(&bytes, &[], &[], statements).unwrap();
        assert_eq!(received.leanpcs_statements(), [s12]);
        assert_eq!(received.to_bytes(), bytes);
    }
    // None, the other order's, and one more: each is a different statement of the proof.
    for statements in [&[][..], &[s21], &[s12, s1]] {
        assert_eq!(
            Aggregate::from_bytes(&bytes, &[], &[], statements).unwrap_err(),
            Error::AggregateRejected
        );
    }

    // With a signature and a child: the statements are the union, sorted by their bytes.
    let key = xmss::SecretKey::pruned([8; 32], 3).unwrap();
    let signed = (key.public_key(), MESSAGE, key.sign(&MESSAGE, 0).unwrap());
    let mixed = aggregate(&[&leaf], &[signed], &[], &[(c1, o1)], None).unwrap();
    assert!(s12 < s1);
    assert_eq!(mixed.leanpcs_statements(), [s12, s1]);
    assert_eq!(mixed.xmss_claims(), [(key.public_key(), MESSAGE)]);
    let received =
        Aggregate::from_bytes(&mixed.to_bytes(), &mixed.xmss_claims(), &[], &[s1, s12]).unwrap();
    assert_eq!(received.leanpcs_statements(), [s12, s1]);

    // Only one statement kept, and no signature claim.
    let kept = aggregate_only(&[&mixed], &[], &[], &[], &[], &[], None, &[s1, s1]).unwrap();
    assert_eq!(kept.leanpcs_statements(), [s1]);
    assert_eq!(kept.xmss_claims(), []);
    Aggregate::from_bytes(&kept.to_bytes(), &[], &[], &[s1]).unwrap();

    // A statement the inputs do not cover.
    let uncovered = aggregate_only(&[&leaf], &[], &[], &[], &[], &[], None, &[s1]).unwrap_err();
    assert!(
        uncovered.to_string().contains("not covered by the inputs"),
        "{uncovered}"
    );
}

#[test]
fn merges_two_statements_of_the_children() {
    let ((c1, o1), (c2, o2)) = opening_proofs();
    let [s12, s11, s1, s2] = [S12, S11, S1, S2].map(statement_of);
    let [h1, h2] = [&c1, &c2].map(leanpcs::claim_hash);
    let first = aggregate(&[], &[], &[], &[(c1, o1)], None).unwrap();
    let second = aggregate(&[], &[], &[], &[(c2, o2)], None).unwrap();

    // The merged statement is that of the first's claims then the second's, beside the children's.
    let merged = aggregate(&[&first, &second], &[], &[], &[], Some((&[h1], &[h2]))).unwrap();
    assert_eq!(leanpcs::statement_of_hashes(&[h1, h2]).unwrap(), s12);
    assert_eq!(merged.leanpcs_statements(), [s12, s1, s2]);
    Aggregate::from_bytes(&merged.to_bytes(), &[], &[], &[s1, s2, s12]).unwrap();

    // One statement twice, and only the merged one published.
    let merge = Some((&[h1][..], &[h1][..]));
    let twice = aggregate_only(&[&first], &[], &[], &[], &[], &[], merge, &[s11]).unwrap();
    assert_eq!(twice.leanpcs_statements(), [s11]);

    let count = "a merge takes two leanPCS statements of at most 255 claims together";
    let not_a_child = "a merged leanPCS statement is not a child's";
    let half = [h1; 128];
    for (first_hashes, second_hashes, reason) in [
        (&[][..], &[h1][..], count),
        (&[h1], &[], count),
        (&half, &half, count),
        (&[h1], &[h2], not_a_child),
        (&[h1, h1], &[h1], not_a_child),
    ] {
        let merge = Some((first_hashes, second_hashes));
        let error = aggregate(&[&first], &[], &[], &[], merge).unwrap_err();
        assert_eq!(
            error.to_string(),
            format!("aggregation failed: invalid input: {reason}")
        );
    }
}

#[test]
fn a_repeated_statement_counts_once_and_a_dropped_one_is_still_verified() {
    let ((c1, o1), (c2, o2)) = opening_proofs();
    let [s1, s2] = [S1, S2].map(statement_of);
    let first = [(c1.clone(), o1.clone())];
    let second = [(c2, o2)];

    // The same statement raw and from a child: once in the result.
    let child = aggregate(&[], &[], &[], &first, None).unwrap();
    let twice = aggregate(&[&child], &[], &[], &first, None).unwrap();
    assert_eq!(twice.leanpcs_statements(), [s1]);

    // `aggregate_only` keeps the statements it is given and drops the others.
    let kept = aggregate_only(&[&child], &[], &[], &[], &[], &second, None, &[s2]).unwrap();
    assert_eq!(kept.leanpcs_statements(), [s2]);
    Aggregate::from_bytes(&kept.to_bytes(), &[], &[], &[s2]).unwrap();
    // A dropped statement's opening proofs are verified all the same.
    let forged = [(c1, tampered(&o1))];
    let error = aggregate_only(&[&kept], &[], &[], &[], &[], &forged, None, &[s2]).unwrap_err();
    assert_eq!(error, Error::InvalidLeanpcsInput { index: 0 });
}

#[test]
fn sixteen_opening_proofs_leave_no_room_in_the_size_budget() {
    // Refused by the prover before it proves anything.
    let sixteen = vec![OPENING_PROOFS[0].clone(); leanpcs::MAX_RAW_CLAIMS];
    let key = xmss::SecretKey::pruned([9; 32], 3).unwrap();
    let signed = (key.public_key(), MESSAGE, key.sign(&MESSAGE, 0).unwrap());
    let error = aggregate(&[], &[signed], &[], &sixteen, None).unwrap_err();
    assert_eq!(
        error.to_string(),
        "aggregation failed: invalid input: the node exceeds the size budget"
    );
}

#[test]
fn rejects_an_invalid_raw_opening_proof_by_its_index() {
    let ((c1, o1), (c2, o2)) = opening_proofs();
    // Mutation: the last bit of the third opening proof.
    //
    //     leanpcs_opening_proofs[0]    valid
    //     leanpcs_opening_proofs[1]    valid
    //     leanpcs_opening_proofs[2]    (c1, o1 with a flipped bit)  -> rejected
    let forged = (c1.clone(), tampered(&o1));
    let error = aggregate(&[], &[], &[], &[(c1, o1), (c2, o2), forged], None).unwrap_err();
    assert_eq!(error, Error::InvalidLeanpcsInput { index: 2 });
    assert_eq!(error.to_string(), "leanPCS opening proof 2 does not verify");
}

#[test]
fn rejects_more_than_16_opening_proofs() {
    // The count is checked before any opening proof is verified.
    let (first, _) = opening_proofs();
    let error = aggregate(&[], &[], &[], &vec![first; 17], None).unwrap_err();
    assert_eq!(error, Error::LeanpcsRawClaimCount { count: 17 });
    assert_eq!(
        error.to_string(),
        "a raw leanPCS statement takes at most 16 claims, got 17"
    );
}

#[test]
fn commits_opens_and_verifies_from_a_thread_with_a_small_stack() {
    // Committing and opening run on the library's thread and verifying on a thread of its own: the
    // caller's stack holds none of them.
    std::thread::Builder::new()
        .stack_size(64 << 10)
        .spawn(|| {
            let (claim, opening_proof) =
                leanpcs::commit(words(3)).unwrap().open(&point(3)).unwrap();
            claim.verify(&opening_proof).unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_refused_commitment_leaves_the_thread_count_to_setup() {
    // In a process of its own, where nothing started the pool.
    const FRESH: &str = "LEAN_PQ_TEST_FRESH_PROCESS";
    if std::env::var_os(FRESH).is_none() {
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "a_refused_commitment_leaves_the_thread_count_to_setup",
            ])
            .env(FRESH, "1")
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }
    leanpcs::commit(vec![0; 3]).unwrap_err();
    // Verifying and hashing a statement do not start the prover.
    let zeros = vec![1, 16]
        .into_iter()
        .chain(vec![0; 90 + 24 * 16 - 2])
        .collect::<Vec<_>>();
    let claim = Claim::from_bytes(&zeros).unwrap();
    assert_eq!(claim.verify(&[]), Err(Error::LeanpcsVerify));
    leanpcs::statement(&[claim]).unwrap();
    lean_pq::setup(1).unwrap();
    let (claim, opening_proof) = leanpcs::commit(words(4)).unwrap().open(&point(4)).unwrap();
    claim.verify(&opening_proof).unwrap();
}
