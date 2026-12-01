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
