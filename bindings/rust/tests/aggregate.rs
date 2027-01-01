//! leanXMSS and leanSPHINCS aggregation through the safe facade.
#![cfg(feature = "aggregation")]

use std::sync::LazyLock;

use lean_pq::{
    aggregate, aggregate_only, setup, sphincs, warm_memory, xmss, Aggregate, Error, Message,
    MAX_CHILDREN, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE,
};

/// The `log_inv_rate` of most proofs here.
const LOG_INV_RATE: usize = 2;

/// Two signers, shared by every test so each key is generated once.
struct Signers {
    xmss: xmss::SecretKey,
    sphincs: sphincs::SecretKey,
}

static SIGNERS: LazyLock<Signers> = LazyLock::new(|| Signers {
    xmss: xmss::SecretKey::pruned([5; 32], 3).unwrap(),
    sphincs: sphincs::SecretKey::from_seed([6; 32]),
});

/// One proven aggregate over a single leanXMSS claim, shared to prove only once.
static LEAF: LazyLock<Aggregate> =
    LazyLock::new(|| aggregate(&[], &[xmss_input(FIRST, 0)], &[], &[], LOG_INV_RATE).unwrap());

const FIRST: Message = [0x11; 40];
const SECOND: Message = [0x22; 40];

/// Claim lists as `Aggregate::from_bytes` takes them.
type XmssClaims<'a> = &'a [(xmss::PublicKey, Message)];
type SphincsClaims<'a> = &'a [(sphincs::PublicKey, Message)];

fn xmss_input(message: Message, leaf_index: u32) -> (xmss::PublicKey, Message, xmss::Signature) {
    // A fresh leanXMSS signature of the message at the leaf index.
    let key = &SIGNERS.xmss;
    let signature = key.sign(&message, leaf_index).unwrap();
    (key.public_key(), message, signature)
}

fn sphincs_input(message: Message) -> (sphincs::PublicKey, Message, sphincs::Signature) {
    // A fresh leanSPHINCS signature of the message.
    let key = &SIGNERS.sphincs;
    (key.public_key(), message, key.sign(&message))
}

#[test]
fn aggregates_both_schemes_recursively_and_round_trips() {
    let xmss_key = SIGNERS.xmss.public_key();
    let sphincs_key = SIGNERS.sphincs.public_key();

    // Fixture state: a two-level tree of proofs.
    //
    //     LEAF  = { xmss: (key, FIRST) }                                    rate 1/4
    //     right = { sphincs: (key, SECOND) }                                rate 1/2
    //     root  = LEAF + right + { xmss: (key, SECOND), (key, FIRST) again }  rate 1/16
    let right = aggregate(&[], &[], &[sphincs_input(SECOND)], &[], MIN_LOG_INV_RATE).unwrap();
    let root = aggregate(
        &[&LEAF, &right],
        &[xmss_input(SECOND, 1), xmss_input(FIRST, 2)],
        &[],
        &[],
        MAX_LOG_INV_RATE,
    )
    .unwrap();

    // The bytes are the proof alone: the receiver supplies the claims, here in another order
    // and with a duplicate, and decoding verifies the proof against them.
    // A child at rate 1/2 decodes on its own too.
    Aggregate::from_bytes(&right.to_bytes(), &[], &[(sphincs_key, SECOND)], &[]).unwrap();
    let bytes = root.to_bytes();
    let received = Aggregate::from_bytes(
        &bytes,
        &[(xmss_key, SECOND), (xmss_key, FIRST), (xmss_key, SECOND)],
        &[(sphincs_key, SECOND)],
        &[],
    )
    .unwrap();

    // Claims are the union, sorted, with (key, FIRST) once though proven twice.
    assert_eq!(root.xmss_claims(), [(xmss_key, FIRST), (xmss_key, SECOND)]);
    assert_eq!(received.xmss_claims(), root.xmss_claims());
    assert_eq!(received.sphincs_claims(), [(sphincs_key, SECOND)]);
    assert_eq!(received.to_bytes(), bytes);
    assert_eq!(
        format!("{received:?}"),
        "Aggregate { xmss_claims: 2, sphincs_claims: 1, leanpcs_statements: 0, .. }"
    );
}

#[test]
fn proves_only_the_claims_asked_for() {
    let xmss_key = SIGNERS.xmss.public_key();
    let sphincs_key = SIGNERS.sphincs.public_key();
    // LEAF proves (key, FIRST); the raw signatures add (key, SECOND) under each scheme. Keep two of the three.
    let only = aggregate_only(
        &[&LEAF],
        &[xmss_input(SECOND, 5)],
        &[sphincs_input(SECOND)],
        &[(xmss_key, SECOND), (xmss_key, FIRST), (xmss_key, SECOND)],
        &[],
        &[],
        &[],
        LOG_INV_RATE,
    )
    .unwrap();
    assert_eq!(only.xmss_claims(), [(xmss_key, FIRST), (xmss_key, SECOND)]);
    assert_eq!(only.sphincs_claims(), Vec::new());
    let bytes = only.to_bytes();
    Aggregate::from_bytes(&bytes, &[(xmss_key, FIRST), (xmss_key, SECOND)], &[], &[]).unwrap();
    assert_eq!(
        Aggregate::from_bytes(
            &bytes,
            &[(xmss_key, FIRST), (xmss_key, SECOND)],
            &[(sphincs_key, SECOND)],
            &[],
        )
        .unwrap_err(),
        Error::AggregateRejected
    );

    // A claim the inputs do not cover.
    let uncovered = aggregate_only(
        &[&LEAF],
        &[],
        &[],
        &[(xmss_key, SECOND)],
        &[],
        &[],
        &[],
        LOG_INV_RATE,
    )
    .unwrap_err();
    assert!(
        uncovered.to_string().contains("not covered by the inputs"),
        "{uncovered}"
    );
    // The prefix is the binding's; the reason after it is the prover's wording.
    assert!(uncovered.to_string().starts_with("aggregation failed: "));
}

#[test]
fn rejects_claims_the_proof_does_not_prove() {
    let xmss_key = SIGNERS.xmss.public_key();
    // The same 40 bytes, read as a leanSPHINCS key.
    let as_sphincs = sphincs::PublicKey::from_bytes(&xmss_key.to_bytes()).unwrap();
    let bytes = LEAF.to_bytes();
    Aggregate::from_bytes(&bytes, &[(xmss_key, FIRST)], &[], &[]).unwrap();

    // Mutations of LEAF's claims { xmss: (key, FIRST) }: each is a different statement.
    //
    //     no claims                       one short
    //     (key, SECOND)                   another message
    //     (key, FIRST), (key, SECOND)     one extra
    //     sphincs: (key, FIRST)           the same claim under the other scheme
    let mutations: [(XmssClaims, SphincsClaims); 4] = [
        (&[], &[]),
        (&[(xmss_key, SECOND)], &[]),
        (&[(xmss_key, FIRST), (xmss_key, SECOND)], &[]),
        (&[], &[(as_sphincs, FIRST)]),
    ];
    for (xmss_claims, sphincs_claims) in mutations {
        assert_eq!(
            Aggregate::from_bytes(&bytes, xmss_claims, sphincs_claims, &[]).unwrap_err(),
            Error::AggregateRejected
        );
    }
}

#[test]
fn rejects_an_invalid_raw_signature_by_list_and_index() {
    // Mutation: sign FIRST, then claim the signature is over SECOND.
    //
    //     xmss[0]    valid
    //     xmss[1]    (key, SECOND, sig over FIRST at leaf 4)  -> rejected
    let (key, _, forged) = xmss_input(FIRST, 4);
    let error = aggregate(
        &[],
        &[xmss_input(FIRST, 3), (key, SECOND, forged)],
        &[],
        &[],
        LOG_INV_RATE,
    )
    .unwrap_err();
    assert_eq!(
        error,
        Error::InvalidXmssInput {
            index: 1,
            leaf_index: 4,
        }
    );

    // Same mutation on the leanSPHINCS list, at index 0.
    let (key, _, forged) = sphincs_input(FIRST);
    let error = aggregate(&[], &[], &[(key, SECOND, forged)], &[], LOG_INV_RATE).unwrap_err();
    assert_eq!(error, Error::InvalidSphincsInput { index: 0 });
}

#[test]
fn rejects_more_children_than_one_proof_recurses_over() {
    // More than 32 children are refused for their count.
    //
    // The count is checked before any proving, so one shared leaf suffices.
    let children = [&*LEAF; MAX_CHILDREN + 1];
    let error = aggregate(&children, &[], &[], &[], LOG_INV_RATE).unwrap_err();
    assert_eq!(error, Error::TooManyChildren { count: 33, max: 32 });
    assert_eq!(
        error.to_string(),
        "aggregation takes at most 32 children, got 33"
    );
}

#[test]
fn aggregates_no_input() {
    // No input: a proof of no claims, at rates 1/2 and 1/16.
    let [fast, small] = [MIN_LOG_INV_RATE, MAX_LOG_INV_RATE].map(|log_inv_rate| {
        aggregate(&[], &[], &[], &[], log_inv_rate)
            .unwrap()
            .to_bytes()
    });
    for bytes in [&fast, &small] {
        Aggregate::from_bytes(bytes, &[], &[], &[]).unwrap();
    }
    // A higher `log_inv_rate` gives a smaller proof: the rate reaches the prover.
    assert!(
        small.len() < fast.len(),
        "{} >= {}",
        small.len(),
        fast.len()
    );
}

#[test]
fn aggregates_and_decodes_from_a_thread_with_a_small_stack() {
    // Proving and verifying the decoded proof run on threads of the library's own: the caller's
    // stack holds the verification of the raw signatures, which needs more for leanSPHINCS.
    let xmss = xmss_input(SECOND, 6);
    let sphincs = sphincs_input(SECOND);
    let cases = [
        (64 << 10, vec![xmss], vec![]),
        (96 << 10, vec![], vec![sphincs]),
    ];
    for (stack, xmss, sphincs) in cases {
        let xmss_claims: Vec<_> = xmss
            .iter()
            .map(|(key, message, _)| (*key, *message))
            .collect();
        let sphincs_claims: Vec<_> = sphincs
            .iter()
            .map(|(key, message, _)| (*key, *message))
            .collect();
        std::thread::Builder::new()
            .stack_size(stack)
            .spawn(move || {
                let bytes = aggregate(&[], &xmss, &sphincs, &[], LOG_INV_RATE)
                    .unwrap()
                    .to_bytes();
                Aggregate::from_bytes(&bytes, &xmss_claims, &sphincs_claims, &[]).unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[test]
fn refused_calls_leave_the_thread_count_to_setup() {
    // In a process of its own, where nothing started the pool.
    const FRESH: &str = "LEAN_PQ_TEST_FRESH_PROCESS";
    if std::env::var_os(FRESH).is_none() {
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "refused_calls_leave_the_thread_count_to_setup"])
            .env(FRESH, "1")
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }
    if cfg!(unix) {
        assert_eq!(
            warm_memory(usize::MAX),
            Err(Error::WarmMemory { bytes: usize::MAX })
        );
    }
    for log_inv_rate in [MIN_LOG_INV_RATE - 1, MAX_LOG_INV_RATE + 1] {
        assert_eq!(
            aggregate(&[], &[], &[], &[], log_inv_rate).unwrap_err(),
            Error::InvalidLogInvRate { log_inv_rate }
        );
    }
    let key = xmss::PublicKey::from_bytes(&[7; 40]).unwrap();
    let uncovered =
        aggregate_only(&[], &[], &[], &[(key, FIRST)], &[], &[], &[], LOG_INV_RATE).unwrap_err();
    assert!(
        uncovered.to_string().contains("not covered by the inputs"),
        "{uncovered}"
    );
    setup(1).unwrap();
}

#[test]
fn rejects_tampered_and_truncated_bytes() {
    let claims = [(SIGNERS.xmss.public_key(), FIRST)];
    let bytes = LEAF.to_bytes();

    // Mutation 1: flip the last bit, inside the proof.
    let mut tampered = bytes.clone();
    *tampered.last_mut().unwrap() ^= 1;
    assert_eq!(
        Aggregate::from_bytes(&tampered, &claims, &[], &[]).unwrap_err(),
        Error::AggregateRejected
    );

    // Mutation 2: drop the last byte.
    let truncated = &bytes[..bytes.len() - 1];

    // Mutation 3: flip a bit of the deferred point, which the encoding carries first.
    let mut moved = bytes.clone();
    moved[8] ^= 1;

    // Each fails against the proof's own claims.
    for mutated in [truncated, &moved[..]] {
        let error = Aggregate::from_bytes(mutated, &claims, &[], &[]).unwrap_err();
        assert!(
            matches!(error, Error::MalformedAggregate | Error::AggregateRejected),
            "{error:?}"
        );
    }
}

#[test]
fn warms_memory() {
    warm_memory(1 << 20).unwrap();
    warm_memory(0).unwrap();
    if cfg!(unix) {
        assert_eq!(
            warm_memory(usize::MAX),
            Err(Error::WarmMemory { bytes: usize::MAX })
        );
    }
}

#[test]
fn rejects_more_threads_than_the_machine_runs() {
    assert!(matches!(
        setup(usize::MAX),
        Err(Error::TooManyThreads {
            threads: usize::MAX,
            ..
        })
    ));
}

#[test]
fn linux_uses_proved_vm_assembly() {
    #[cfg(all(
        target_os = "linux",
        target_pointer_width = "64",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    const {
        assert!(
            proved_vm::USING_PROVED_ASM,
            "Linux x86_64/aarch64 bindings must execute the proved leanVM verifier assembly"
        );
    }
}
