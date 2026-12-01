//! The leanXMSS circuit on real signatures: the witness satisfies it, its proof verifies, a changed witness fails.

use lean_circuit::programs::xmss::XmssCircuit;
use lean_circuit::{check, prove};
use lean_vm_core::StableProver;
use verifier::circuit::verify_circuit;

fn signers(n: usize) -> Vec<aggregation::signers_cache::LeanXmssSigner> {
    aggregation::signers_cache::get_signers::<StableProver>(n)[..n].to_vec()
}

#[test]
fn signatures_prove_and_verify() {
    for n in [1, 3] {
        let xmss = XmssCircuit::new(n);
        let (witness, public) = xmss.witness(&signers(n));
        if let Err(errors) = check(&xmss.circuit, &witness, &public) {
            panic!(
                "{n} signatures: {}",
                errors.iter().take(8).map(|e| format!("\n  {e}")).collect::<String>()
            );
        }
        let (proof, stats) = prove(&xmss.circuit, &witness, &public, 2).expect("proves");
        verify_circuit(&xmss.circuit, &public, &proof).expect("verifies");
        assert_eq!(
            stats.permutations as usize,
            186 * n + xmss.circuit.tables[4].rows as usize + 1
        );
    }
}

#[test]
fn a_changed_witness_fails() {
    let xmss = XmssCircuit::new(2);
    let (witness, public) = xmss.witness(&signers(2));
    // Every committed column of the four signature tables is read by some check: flip each table's first value.
    for t in 0..4 {
        let mut bad = witness.clone();
        let column = bad.tables[t]
            .columns
            .iter()
            .position(|c| !c.is_empty())
            .expect("a committed column");
        bad.tables[t].columns[column][0] ^= 1 << 7;
        assert!(check(&xmss.circuit, &bad, &public).is_err(), "table {t}");
    }
    let mut other = public;
    other[0] ^= 1;
    assert!(check(&xmss.circuit, &witness, &other).is_err(), "another statement");
}
