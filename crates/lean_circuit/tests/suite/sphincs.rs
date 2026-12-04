//! The leanSPHINCS circuit on real signatures: the witness satisfies it, its proof verifies, a changed witness fails.

use lean_circuit::programs::sphincs::SphincsCircuit;
use lean_circuit::{check, prove};
use lean_vm_core::StableProver;
use verifier::circuit::verify_circuit;

fn signers(n: usize) -> Vec<aggregation::signers_cache::LeanSphincsSigner> {
    aggregation::signers_cache::get_lean_sphincs_signers::<StableProver>(n)[..n].to_vec()
}

#[test]
fn signatures_prove_and_verify() {
    for n in [1, 3] {
        let sphincs = SphincsCircuit::new(n);
        let (witness, public) = sphincs.witness(&signers(n));
        if let Err(errors) = check(&sphincs.circuit, &witness, &public) {
            panic!(
                "{n} signatures: {}",
                errors.iter().take(8).map(|e| format!("\n  {e}")).collect::<String>()
            );
        }
        let (proof, stats) = prove(&sphincs.circuit, &witness, &public, 1).expect("proves");
        verify_circuit(&sphincs.circuit, &public, &proof).expect("verifies");
        assert!(stats.permutations as usize >= 515 * n);
    }
}

#[test]
fn a_changed_witness_fails() {
    let sphincs = SphincsCircuit::new(2);
    let (witness, public) = sphincs.witness(&signers(2));
    for t in 0..sphincs.circuit.tables.len() - 1 {
        let mut bad = witness.clone();
        let Some(column) = bad.tables[t].columns.iter().position(|c| !c.is_empty()) else {
            continue;
        };
        bad.tables[t].columns[column][0] ^= 1 << 9;
        assert!(
            check(&sphincs.circuit, &bad, &public).is_err(),
            "table {}",
            sphincs.circuit.tables[t].name
        );
    }
}
