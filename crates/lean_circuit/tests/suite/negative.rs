//! Witnesses a cheating prover builds, each breaking exactly one constraint: the checker names that constraint's
//! table, and the proof of the witness does not verify.
//!
//! Each tampering keeps the bus balanced, so the honest prover still runs and the verifier is what rejects.

use lean_circuit::programs::da::DaCircuit;
use lean_circuit::programs::sphincs::SphincsCircuit;
use lean_circuit::programs::xmss::XmssCircuit;
use lean_circuit::{CheckError, CircuitWitness, check, prove};
use lean_da::{BLOB_SYMBOLS, BlobMatrix, DA_MAX_ROWS};
use lean_vm_core::StableProver;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::circuit::{Circuit, Column, verify_circuit};

fn table(c: &Circuit, name: &str) -> usize {
    c.tables
        .iter()
        .position(|t| t.name == name)
        .unwrap_or_else(|| panic!("no table {name}"))
}

fn column(c: &Circuit, t: usize, name: &str) -> usize {
    c.tables[t]
        .names
        .iter()
        .position(|n| n == name)
        .unwrap_or_else(|| panic!("no column {name}"))
}

/// The checker stops at a constraint of `table_name`, and the witness's proof is rejected.
fn rejected(c: &Circuit, w: &CircuitWitness, public: &[u8; 32], table_name: &str, rate: usize) {
    let errors = check(c, w, public).expect_err("the checker rejects the witness");
    assert!(
        matches!(&errors[..], [CheckError::Constraint { table, .. }] if table == table_name),
        "{errors:?}"
    );
    let (proof, _) = prove(c, w, public, rate).expect("a proof is made");
    // The bus stays balanced, so the table sumcheck's terminal is what fails.
    assert_eq!(
        verify_circuit(c, public, &proof),
        Err(verifier::VerifierError::TableSumcheckTerminal),
        "the proof is rejected"
    );
}

fn xmss() -> (XmssCircuit, CircuitWitness, [u8; 32]) {
    let x = XmssCircuit::new(2);
    let signers = aggregation::signers_cache::get_signers::<StableProver>(2)[..2].to_vec();
    let (w, p) = x.witness(&signers);
    (x, w, p)
}

fn sphincs() -> (SphincsCircuit, CircuitWitness, [u8; 32]) {
    let s = SphincsCircuit::new(1);
    let signers = aggregation::signers_cache::get_lean_sphincs_signers::<StableProver>(1)[..1].to_vec();
    let (w, p) = s.witness(&signers);
    (s, w, p)
}

fn da() -> (DaCircuit, CircuitWitness, [u8; 32]) {
    let mut rng = StdRng::seed_from_u64(3);
    let symbols: Vec<u128> = (0..DA_MAX_ROWS * BLOB_SYMBOLS).map(|_| rng.random()).collect();
    let blobs = symbols.as_chunks().0.to_vec();
    let commitment = BlobMatrix::build(&blobs).expect("a full matrix").commitment();
    let da = DaCircuit::new(verifier::da::membership_challenge(&commitment));
    let (w, public) = da.witness(&blobs);
    (da, w, public)
}

/// Two bits of a bit decomposition re-split so the recomposed lane is unchanged, `2 x^b + x^(b+1) = 0`: only the
/// first bit's booleanity sees it.
fn resplit(w: &mut CircuitWitness, c: &Circuit, t: usize, low: &str, high: &str, row: usize) {
    let (a, b) = (column(c, t, low), column(c, t, high));
    w.tables[t].columns[a][row] ^= 2;
    w.tables[t].columns[b][row] ^= 1;
}

#[test]
fn sphincs_digest_and_index_bits_are_boolean() {
    let (s, w, public) = sphincs();
    check(&s.circuit, &w, &public).expect("the honest witness");
    let sig = table(&s.circuit, "sphincs sig");
    for (low, high) in [("tail bit 16", "tail bit 17"), ("digest bit 242", "digest bit 243")] {
        let mut bad = w.clone();
        resplit(&mut bad, &s.circuit, sig, low, high, 0);
        rejected(&s.circuit, &bad, &public, "sphincs sig", 1);
    }
    let layer = table(&s.circuit, "sphincs layer 2");
    let mut bad = w.clone();
    resplit(&mut bad, &s.circuit, layer, "counter bit 0", "counter bit 1", 0);
    rejected(&s.circuit, &bad, &public, "sphincs layer 2", 1);
    // A layer's leaf bits ride a tuple from the signature as they are, and each feeds a node's address and its
    // children's order: booleanity alone keeps them bits.
    let mut bad = w.clone();
    let bit = column(&s.circuit, layer, "leaf bit 0");
    bad.tables[layer].columns[bit][0] ^= 2;
    let errors = check(&s.circuit, &bad, &public).expect_err("a non-boolean leaf bit");
    assert!(
        matches!(&errors[..], [CheckError::Constraint { table, .. }] if table == "sphincs layer 2"),
        "{errors:?}"
    );
}

#[test]
fn xmss_path_bits_are_boolean() {
    let (x, mut w, public) = xmss();
    let path = table(&x.circuit, "xmss path");
    // Bit 2 at a level, the next index halved accordingly, keeps the wire's index `2 next + bit`: only booleanity.
    let (bit, next) = (column(&x.circuit, path, "bit"), column(&x.circuit, path, "next index"));
    let row = (0..w.tables[path].columns[bit].len())
        .find(|&r| w.tables[path].columns[bit][r] == 0)
        .expect("a 0 bit");
    w.tables[path].columns[bit][row] = 2;
    w.tables[path].columns[next][row] ^= 1;
    let errors = check(&x.circuit, &w, &public).expect_err("a non-boolean bit");
    assert!(
        matches!(&errors[..], [CheckError::Constraint { table, .. }] if table == "xmss path"),
        "{errors:?}"
    );
}

#[test]
fn sponges_start_from_the_zero_state() {
    let (x, w, public) = xmss();
    for name in ["claim list", "xmss leaf"] {
        let t = table(&x.circuit, name);
        let mut bad = w.clone();
        bad.tables[t].columns[column(&x.circuit, t, "state_0")][0] ^= 1;
        let errors = check(&x.circuit, &bad, &public).expect_err("a nonzero initial state");
        assert!(
            matches!(&errors[..], [CheckError::Constraint { table, .. }] if table == name),
            "{errors:?}"
        );
    }
}

#[test]
fn sponges_end_with_the_padding() {
    let (x, w, public) = xmss();
    let t = table(&x.circuit, "claim list");
    let last = x.circuit.tables[t].rows as usize - 1;
    let mut bad = w.clone();
    bad.tables[t].columns[column(&x.circuit, t, "m_16")][last] ^= 1 << 63;
    let errors = check(&x.circuit, &bad, &public).expect_err("a wrong padding lane");
    assert!(
        matches!(&errors[..], [CheckError::Constraint { table, .. }] if table == "claim list"),
        "{errors:?}"
    );
    let t = table(&x.circuit, "xmss leaf");
    let mut bad = w.clone();
    bad.tables[t].columns[column(&x.circuit, t, "m33")][3] ^= 1 << 63;
    let errors = check(&x.circuit, &bad, &public).expect_err("a wrong padding lane");
    assert!(
        matches!(&errors[..], [CheckError::Constraint { table, .. }] if table == "xmss leaf"),
        "{errors:?}"
    );
}

/// A weight on a slot past the cell's symbols would weigh the padding: the inner product of a non-codeword could then
/// be cancelled.
/// Only the gate constraint sees it, on a slot whose lanes are zero.
#[test]
fn da_weights_past_a_cell_are_zero() {
    let (da, mut w, public) = da();
    let c = &da.circuit;
    let t = table(c, "da cells");
    let gate = column(c, t, "weight gate 10");
    let Column::Structure(s) = &c.tables[t].columns[gate] else {
        panic!("the gate is a structure column")
    };
    let row = (0..c.tables[t].rows)
        .find(|&z| s.at(z) == verifier::K(0))
        .expect("a padding slot") as usize;
    assert_eq!(w.tables[t].columns[column(c, t, "m20")][row], 0);
    assert_eq!(w.tables[t].columns[column(c, t, "m21")][row], 0);
    w.tables[t].columns[column(c, t, "weight 10_0")][row] = 1;
    rejected(c, &w, &public, "da cells", 1);
}

#[test]
fn da_weights_are_their_running_products() {
    let (da, mut w, public) = da();
    let c = &da.circuit;
    let t = table(c, "da weights");
    w.tables[t].columns[column(c, t, "product 3_0")][5] ^= 1;
    rejected(c, &w, &public, "da weights", 1);
}

/// The batching grind covers the stacked opening's claims: leanSPHINCS's 961 take one bit more than leanVM's 13.
#[test]
fn the_batching_grind_covers_the_claims() {
    let s = SphincsCircuit::new(1);
    let layout = verifier::circuit::CircuitLayout::new(&s.circuit).expect("a layout");
    let claims = verifier::circuit::stacked_claims(&layout);
    assert!(claims > verifier::MAX_STACKED_CLAIMS);
    assert_eq!(verifier::batch_grinding_bits(claims), verifier::BATCH_GRINDING_BITS + 1);
}
