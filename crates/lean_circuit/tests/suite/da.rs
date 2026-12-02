//! The leanDA circuit on a full matrix of random blobs: the witness satisfies it, and its proof verifies.

use lean_circuit::programs::da::{DaCircuit, FixedDaCircuit};
use lean_circuit::{check, prove};
use lean_da::{BLOB_SYMBOLS, BlobMatrix, DA_MAX_ROWS};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::circuit::verify_circuit;

fn blobs(seed: u64) -> Vec<lean_da::Blob> {
    let mut rng = StdRng::seed_from_u64(seed);
    let symbols: Vec<u128> = (0..DA_MAX_ROWS * BLOB_SYMBOLS).map(|_| rng.random()).collect();
    symbols.as_chunks().0.to_vec()
}

#[test]
fn a_matrix_proves_and_verifies() {
    let blobs = blobs(3);
    let commitment = BlobMatrix::build(&blobs).expect("a full matrix").commitment();
    let da = DaCircuit::new(verifier::da::membership_challenge(&commitment));
    let (witness, public) = da.witness(&blobs);
    if let Err(errors) = check(&da.circuit, &witness, &public) {
        panic!(
            "{}",
            errors.iter().take(8).map(|e| format!("\n  {e}")).collect::<String>()
        );
    }
    let (proof, _) = prove(&da.circuit, &witness, &public, 1).expect("proves");
    verify_circuit(&da.circuit, &public, &proof).expect("verifies");
    // Another challenge is another circuit.
    let other = DaCircuit::new(verifier::E::new(5, 7));
    assert!(verify_circuit(&other.circuit, &public, &proof).is_err());
}

#[test]
fn fixed_da_proves_one_blob_and_full_matrix_with_same_key() {
    let da = FixedDaCircuit::new();
    let one_blob = vec![std::array::from_fn(|i| i as u128)];
    let one_matrix = BlobMatrix::build(&one_blob).expect("one blob matrix");
    let (w1, pi1) = da.witness(&one_matrix);
    check(&da.circuit, &w1, &pi1).expect("one-blob witness checks");
    let (p1, _) = prove(&da.circuit, &w1, &pi1, 1).expect("one-blob proves");
    verify_circuit(&da.circuit, &pi1, &p1).expect("one-blob verifies");

    let full = blobs(7);
    let full_matrix = BlobMatrix::build(&full).expect("full matrix");
    let (w32, pi32) = da.witness(&full_matrix);
    check(&da.circuit, &w32, &pi32).expect("32-blob witness checks");
    let (p32, _) = prove(&da.circuit, &w32, &pi32, 1).expect("32-blob proves");
    verify_circuit(&da.circuit, &pi32, &p32).expect("32-blob verifies");
    assert_ne!(pi1, pi32);
    assert!(verify_circuit(&da.circuit, &pi1, &p32).is_err());
}

/// Tamper `n_blobs` in a valid `FixedDaCircuit` witness and consistently recompute the head/statement Keccak calls
/// (`commitment = H(root || forged_n)`, `da_digest = H(commitment || z)`, `statement = H(seed || empty || empty || da_digest)`)
/// and `da blobs` active flags so that every table outside `da blobs` / `countCh` stays satisfied.
fn forge_n_blobs(
    circuit: &verifier::circuit::Circuit,
    base_w: &lean_circuit::CircuitWitness,
    forged_n: u64,
) -> (lean_circuit::CircuitWitness, [u8; 32]) {
    let mut w = base_w.clone();
    let table_idx = |name: &str| {
        circuit
            .tables
            .iter()
            .position(|t| t.name == name)
            .expect("table exists")
    };
    let col_idx = |t: usize, name: &str| {
        circuit.tables[t]
            .names
            .iter()
            .position(|n| n == name)
            .expect("column exists")
    };

    let blobs_t = table_idx("da blobs");
    let head_t = table_idx("da head");
    let stmt_t = table_idx("statement");

    // Set `da blobs` active flags for `forged_n` (when `forged_n == 0` or `> 32`, keep valid flags for 2 so only `countCh` mismatches,
    // and when `1 <= forged_n <= 32`, update flags to match `forged_n` so `countCh` matches and only padding-root pinning can reject).
    if (1..=DA_MAX_ROWS as u64).contains(&forged_n) {
        let c_act = col_idx(blobs_t, "is active");
        let c_next = col_idx(blobs_t, "next active");
        let c_last = col_idx(blobs_t, "is last active");
        for b in 0..DA_MAX_ROWS {
            w.tables[blobs_t].columns[c_act][b] = u64::from((b as u64) < forged_n);
            w.tables[blobs_t].columns[c_next][b] = u64::from((b as u64) + 1 < forged_n);
            w.tables[blobs_t].columns[c_last][b] = u64::from((b as u64) + 1 == forged_n);
        }
    }

    // Update `n_blobs` in `da head` and recompute the last 3 Keccak calls (commitment, da_digest, statement).
    let c_nblobs = col_idx(head_t, "n_blobs");
    w.tables[head_t].columns[c_nblobs][0] = forged_n;

    let n_calls = w.keccak.len();
    // Call n_calls - 3: commitment = H(root || n_blobs).
    let commit_call = &mut w.keccak[n_calls - 3];
    commit_call.input[4] = forged_n;
    let mut commit_out = commit_call.input;
    keccak256::keccak_f(&mut commit_out);
    commit_call.output = commit_out;
    for l in 0..16 {
        let c = col_idx(head_t, &format!("commitment_{l}"));
        w.tables[head_t].columns[c][0] = commit_out[l];
    }

    // Call n_calls - 2: da_digest = H(commitment || z).
    let digest_call = &mut w.keccak[n_calls - 2];
    digest_call.input[..4].copy_from_slice(&commit_out[..4]);
    let mut digest_out = digest_call.input;
    keccak256::keccak_f(&mut digest_out);
    digest_call.output = digest_out;
    for l in 0..16 {
        let c = col_idx(stmt_t, &format!("digest 2_{l}"));
        w.tables[stmt_t].columns[c][0] = digest_out[l];
    }

    // Call n_calls - 1: statement = H(seed || empty || empty || da_digest).
    let stmt_call = &mut w.keccak[n_calls - 1];
    stmt_call.input[12..16].copy_from_slice(&digest_out[..4]);
    let mut stmt_out = stmt_call.input;
    keccak256::keccak_f(&mut stmt_out);
    stmt_call.output = stmt_out;
    for l in 0..16 {
        let c = col_idx(stmt_t, &format!("statement_{l}"));
        w.tables[stmt_t].columns[c][0] = stmt_out[l];
    }

    let mut pi = [0u8; 32];
    for i in 0..4 {
        pi[i * 8..(i + 1) * 8].copy_from_slice(&stmt_out[i].to_le_bytes());
    }
    w.finish_keccak(circuit);
    (w, pi)
}

#[test]
fn fixed_da_enforces_blob_count_and_padding_roots() {
    let da = FixedDaCircuit::new();
    da.circuit.validate().expect("FixedDa circuit validates");

    // Intermediate blob count (17 blobs) satisfies and verifies.
    let mid = blobs(11)[..17].to_vec();
    let mid_matrix = BlobMatrix::build(&mid).expect("17-blob matrix");
    let (w17, pi17) = da.witness(&mid_matrix);
    check(&da.circuit, &w17, &pi17).expect("17-blob witness checks");

    // Two distinct non-zero blobs: honest witness passes, forged `n_blobs` must fail.
    let two = blobs(19)[..2].to_vec();
    let two_matrix = BlobMatrix::build(&two).expect("2-blob matrix");
    let (w2, pi2) = da.witness(&two_matrix);
    check(&da.circuit, &w2, &pi2).expect("2-blob witness checks");

    // 1. Out-of-range `n_blobs = 0` rejected (countCh bus mismatch).
    let (w_zero, pi_zero) = forge_n_blobs(&da.circuit, &w2, 0);
    assert!(
        check(&da.circuit, &w_zero, &pi_zero).is_err(),
        "forged n_blobs = 0 must be rejected"
    );

    // 2. Out-of-range `n_blobs = 33` rejected (countCh bus mismatch).
    let (w_over, pi_over) = forge_n_blobs(&da.circuit, &w2, 33);
    assert!(
        check(&da.circuit, &w_over, &pi_over).is_err(),
        "forged n_blobs = 33 must be rejected"
    );

    // 3. Under-reporting `n_blobs = 1` on a 2-blob matrix rejected (blob 1 is non-padding).
    let (w_under, pi_under) = forge_n_blobs(&da.circuit, &w2, 1);
    assert!(
        check(&da.circuit, &w_under, &pi_under).is_err(),
        "forged n_blobs = 1 with non-padding blob 1 must be rejected"
    );

    // 4. Sanity check on `forge_n_blobs`: over-reporting `n_blobs = 3` on a 2-blob matrix passes `check` because
    //    blob 2 really is a valid zero codeword, proving cases 1-3 failed specifically on `da blobs` / `countCh`.
    let (w_three, pi_three) = forge_n_blobs(&da.circuit, &w2, 3);
    check(&da.circuit, &w_three, &pi_three).expect("forge_n_blobs keeps all other tables consistent");
    let mut three_with_zero = two.clone();
    three_with_zero.push([0u128; BLOB_SYMBOLS]);
    let three_matrix = BlobMatrix::build(&three_with_zero).expect("3-blob matrix with zero 3rd blob");
    let (w3, pi3) = da.witness(&three_matrix);
    check(&da.circuit, &w3, &pi3).expect("3-blob matrix with zero 3rd blob checks");
}
