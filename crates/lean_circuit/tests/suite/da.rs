//! The leanDA circuit on a full matrix of random blobs: the witness satisfies it, and its proof verifies.

use lean_circuit::programs::da::DaCircuit;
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
