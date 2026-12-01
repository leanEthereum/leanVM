//! A toy circuit through the whole protocol: a chain of Keccak-256 hashes of 16 bytes, its two ends public.
//!
//! The chain table's row `i` hashes the value it pulls from row `i - 1` on a wire and pushes the digest to row `i + 1`.
//! A boundary row pulls the public tuple, pushes the start to row 0 and pulls the end from row `n`.
//! Every row's call is keyed by its own row index, so the bus pairs each call with one Keccak row.

use lean_circuit::{CircuitWitness, check, prove};
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Circuit, Expr, KeccakChannels, Structure, TableBuilder, keccak_call, keccak_component,
    verify_circuit,
};

const PAD_FIRST: u64 = 0x01;
const PAD_LAST: u64 = 0x80 << 56;

/// The Keccak-256 input of a 16-byte value: its two lanes, then the padding.
fn input(value: [Expr; 2]) -> [Expr; 25] {
    let [v0, v1] = value;
    std::array::from_fn(|l| match l {
        0 => v0.clone(),
        1 => v1.clone(),
        2 => Expr::constant(K(PAD_FIRST)),
        16 => Expr::constant(K(PAD_LAST)),
        _ => Expr::zero(),
    })
}

fn chain_circuit(n: u64, wide: bool) -> Circuit {
    let mut channels = Channels::default();
    let public_channel = channels.fresh();
    let wire = channels.fresh();
    let keccak = KeccakChannels::new(&mut channels);

    let mut chain = TableBuilder::new("chain", n);
    let bits = chain.log_height();
    let value = chain.committed_array::<2>("value");
    let id = chain.structure("id", Structure::gpow_index(0, 1, bits));
    let next = chain.structure("next", Structure::gpow_index(1, 1, bits));
    let output = if wide {
        let lanes: [Expr; 16] = chain.committed_array("digest");
        CallOutput::Wide(Box::new(lanes))
    } else {
        CallOutput::Digest16(chain.committed_array("digest"))
    };
    let digest: [Expr; 2] = match &output {
        CallOutput::Digest16(d) => d.clone(),
        CallOutput::Wide(d) => [d[0].clone(), d[1].clone()],
        CallOutput::Full(d) => [d[0].clone(), d[1].clone()],
    };
    keccak_call(&mut chain, &keccak, "step", &id, &input(value.clone()), &output, None);
    chain.pull(
        "wire in",
        vec![Expr::constant(wire), id, value[0].clone(), value[1].clone()],
    );
    chain.push(
        "wire out",
        vec![Expr::constant(wire), next, digest[0].clone(), digest[1].clone()],
    );

    let mut ends = TableBuilder::new("ends", 1);
    let lanes = ends.committed_array::<4>("public");
    let mut public = vec![Expr::constant(public_channel)];
    public.extend(lanes.iter().cloned());
    ends.pull("public", public);
    let at = |e: u64| Expr::constant(verifier::circuit::gpow(e));
    ends.push(
        "start",
        vec![Expr::constant(wire), at(0), lanes[0].clone(), lanes[1].clone()],
    );
    ends.pull(
        "end",
        vec![Expr::constant(wire), at(n), lanes[2].clone(), lanes[3].clone()],
    );

    Circuit {
        name: format!("toy chain {n}{}", if wide { " wide" } else { "" }),
        tables: vec![chain.build(), ends.build(), keccak_component(&keccak, n)],
        keccak: verifier::circuit::KeccakSpec {
            table: 2,
            channels: keccak,
        },
        public_channel,
    }
}

/// The witness of `n` steps from `start`, and the public input `(start, end)`.
fn chain_witness(circuit: &Circuit, n: u64, start: [u64; 2], wide: bool) -> (CircuitWitness, [u8; 32]) {
    let mut w = CircuitWitness::zeros(circuit);
    let mut value = start;
    for row in 0..n as usize {
        w.tables[0].columns[0][row] = value[0];
        w.tables[0].columns[1][row] = value[1];
        let mut lanes = [0u64; 25];
        lanes[..2].copy_from_slice(&value);
        lanes[2] = PAD_FIRST;
        lanes[16] = PAD_LAST;
        let out = w.keccak(verifier::circuit::gpow(row as u64).0, lanes, wide, false);
        let width = if wide { 16 } else { 2 };
        for l in 0..width {
            w.tables[0].columns[4 + l][row] = out[l];
        }
        value = [out[0], out[1]];
    }
    let words = [start[0], start[1], value[0], value[1]];
    for (c, &word) in words.iter().enumerate() {
        w.tables[1].columns[c][0] = word;
    }
    w.finish_keccak(circuit);
    let mut public = [0u8; 32];
    for (chunk, word) in public.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *chunk = word.to_le_bytes();
    }
    // The chain hashes as Keccak-256 does.
    let mut bytes = [0u8; 16];
    bytes[..8].copy_from_slice(&start[0].to_le_bytes());
    bytes[8..].copy_from_slice(&start[1].to_le_bytes());
    let first = keccak256::hash(&bytes);
    assert_eq!(&first[..8], &w.keccak[0].output[0].to_le_bytes());
    (w, public)
}

#[test]
fn a_hash_chain_proves_and_verifies() {
    for (n, wide) in [(5, false), (700, false), (37, true)] {
        let circuit = chain_circuit(n, wide);
        let (witness, public) = chain_witness(&circuit, n, [0x0123_4567_89ab_cdef, 42], wide);
        check(&circuit, &witness, &public).expect("the witness satisfies the circuit");
        let (proof, stats) = prove(&circuit, &witness, &public, 1).expect("proves");
        assert_eq!(stats.permutations, n);
        verify_circuit(&circuit, &public, &proof).expect("verifies");

        // Another public input, or another circuit, rejects the proof.
        let mut other = public;
        other[31] ^= 1;
        assert!(verify_circuit(&circuit, &other, &proof).is_err());
        assert!(verify_circuit(&chain_circuit(n + 1, wide), &public, &proof).is_err());
    }
}

#[test]
fn a_wrong_witness_fails_the_check() {
    let n = 9;
    let circuit = chain_circuit(n, false);
    let (mut witness, public) = chain_witness(&circuit, n, [7, 8], false);
    witness.tables[0].columns[4][3] ^= 1; // a digest that is not the hash
    let errors = check(&circuit, &witness, &public).expect_err("the check finds it");
    assert!(
        errors.iter().any(|e| format!("{e}").contains("step: out 0")),
        "{errors:?}"
    );
}

#[test]
fn a_tampered_proof_is_rejected() {
    let n = 21;
    let circuit = chain_circuit(n, false);
    let (witness, public) = chain_witness(&circuit, n, [1, 2], false);
    let (proof, _) = prove(&circuit, &witness, &public, 2).expect("proves");
    verify_circuit(&circuit, &public, &proof).expect("verifies");
    // Every scalar of the stream is bound: flip a few, each alone.
    for at in [
        0,
        3,
        proof.stream.len() / 3,
        proof.stream.len() / 2,
        proof.stream.len() - 1,
    ] {
        let mut bad = proof.clone();
        bad.stream[at] += verifier::E::new(1, 0);
        assert!(verify_circuit(&circuit, &public, &bad).is_err(), "scalar {at}");
    }
}

/// The structure columns' evaluations are checked against their closed form, before the sumcheck's terminal, each of
/// them: past the first committed evaluation (a terminal failure), a changed scalar fails the structure check exactly
/// when it is a structure column's evaluation.
#[test]
fn structure_evaluations_are_checked() {
    let n = 21;
    let circuit = chain_circuit(n, false);
    let (witness, public) = chain_witness(&circuit, n, [1, 2], false);
    let (proof, _) = prove(&circuit, &witness, &public, 1).expect("proves");
    let errors: Vec<_> = (0..proof.stream.len())
        .map(|at| {
            let mut bad = proof.clone();
            bad.stream[at] += verifier::E::new(1, 0);
            verify_circuit(&circuit, &public, &bad)
        })
        .collect();
    let terminal = Err(verifier::VerifierError::TableSumcheckTerminal);
    let first = errors
        .iter()
        .position(|e| *e == terminal)
        .expect("a committed evaluation");
    let checked = errors[first..]
        .iter()
        .filter(|e| **e == Err(verifier::VerifierError::StructureEvaluation))
        .count();
    let structure = (circuit.tables.iter())
        .flat_map(|t| &t.columns)
        .filter(|c| matches!(c, verifier::circuit::Column::Structure(_)))
        .count();
    assert_eq!(checked, structure, "every structure column's evaluation is checked");
}
