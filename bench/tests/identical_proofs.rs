//! The stable prover and the experimental one, in every CPU tier this machine runs, give the same proof of the same
//! statement, byte for byte: three leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and
//! blobs, with enough signatures of each that experimental runs both signature loops as parallel segments), a recursion
//! node over them, at the four rates, and a second-level node over that node, a leaf and a raw signature; the same
//! refusal of a forged signature the native pre-check misses; and every compiler test program, or the same refusal.
//! Both trees' thread pools live in this one process, and libtest may run the two tests at once: both pools can then be
//! busy together, and either can take dispatches from both tests, which its dispatch lock serializes.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use experimental_dispatch::{__tiers_here, __with_tier, ExperimentalProver};
use isa::{Program, Prover};
use stable_lean_vm_core::StableProver;
use verifier::E;

/// The proofs `P` gives, the three leaves', the node's and the second-level node's, then why it refuses a
/// forged signature.
fn proofs<P: Prover>() -> ([Vec<u8>; 5], Option<AggregateError>) {
    P::init();
    let aggregate = |children: &[(AggregateClaims, AggregateProof)], xmss, sphincs, blobs, rate| {
        aggregation::aggregate::<P>(children, xmss, sphincs, blobs, OutputClaims::All, rate).map(|(c, p, _)| (c, p))
    };
    let symbols: Vec<u128> = (0..2 * lean_da::BLOB_SYMBOLS as u128)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect();
    let blobs = lean_da::BlobMatrix::build(symbols.as_chunks().0).unwrap();
    let (xmss, sphincs) = (
        signers_cache::get_signers::<P>(23),
        signers_cache::get_lean_sphincs_signers::<P>(20),
    );
    let left = aggregate(&[], xmss[..3].to_vec(), vec![], Some(&blobs), 1).unwrap();
    let right = aggregate(&[], vec![], sphincs[..1].to_vec(), None, 2).unwrap();
    let mixed = aggregate(&[], xmss[3..22].to_vec(), sphincs[1..].to_vec(), Some(&blobs), 3).unwrap();
    let children = [left.clone(), right.clone(), mixed.clone()];
    let node = aggregate(&children, vec![], vec![], None, 4).unwrap();
    // The node's carried deferred claim is at a non-zero point, unlike a leaf's.
    let children = [node.clone(), right.clone()];
    let top = aggregate(&children, xmss[22..].to_vec(), vec![], None, 1).unwrap();
    // A leanXMSS signature with its top layer's last path node changed: the native pre-check passes, the guest fails.
    let (pk, message, signature) = &xmss[0];
    let mut bytes = signature.to_bytes();
    bytes[lean_xmss::SIG_SIZE - 1] ^= 1;
    let forged = vec![(*pk, *message, lean_xmss::LeanXmssSignature::from_bytes(&bytes))];
    let refusal = aggregate(&[], forged, vec![], None, 1).err();
    (
        [left, right, mixed, node, top].map(|(_, proof)| proof.to_bytes()),
        refusal,
    )
}

#[test]
fn stable_and_experimental_proofs_are_identical() {
    let (stable, stable_refusal) = proofs::<StableProver>();
    assert_eq!(stable_refusal, Some(AggregateError::ProvingFailed));
    for tier in __tiers_here() {
        let (experimental, experimental_refusal) = __with_tier(tier, proofs::<ExperimentalProver>);
        for (name, (e, s)) in ["left leaf", "right leaf", "mixed leaf", "node", "second-level node"]
            .iter()
            .zip(experimental.iter().zip(&stable))
        {
            assert!(
                e == s,
                "{tier:?}: the {name}'s proofs differ ({} and {} bytes)",
                e.len(),
                s.len()
            );
        }
        assert_eq!(experimental_refusal, stable_refusal, "{tier:?}");
    }
}

/// `program`'s proof at rate `2^-log_inv_rate` on `public_input`, or why there is none.
fn prove<P: Prover>(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    log_inv_rate: usize,
) -> Result<verifier::Proof, String> {
    P::init();
    P::prove(program, witness, public_input, log_inv_rate).map(|(proof, _)| proof)
}

/// The compiler's test programs, as the Lean back end compiled them (`tests/compiled/<name>.txt`), with the inputs
/// they declare (`<name>.inputs`: `public A B`, then `witness NAME W…` per stream entry, each word the decimal
/// integer of its limbs) and with a wrong public input, through both provers at every rate.
#[test]
fn compiler_programs_prove_identically() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../crates/zkdsl/tests/compiled");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.retain(|path| path.extension().is_some_and(|ext| ext == "inputs"));
    paths.sort();
    assert!(!paths.is_empty());
    let word = |v: &str| -> E {
        let v: u128 = v.parse().unwrap();
        E::new(v as u64, (v >> 64) as u64)
    };
    for path in paths {
        let inputs = std::fs::read_to_string(&path).unwrap();
        let program = Program::__from_text(&std::fs::read_to_string(path.with_extension("txt")).unwrap()).unwrap();
        let mut public_input = [E::new(0, 0); 2];
        // Each line is the next entry of its stream.
        let mut witness: Vec<(String, Vec<Vec<E>>)> = Vec::new();
        for line in inputs.lines() {
            let mut parts = line.split_whitespace();
            match parts.next() {
                Some("public") => public_input = parts.map(word).collect::<Vec<_>>().try_into().unwrap(),
                Some("witness") => {
                    let name = parts.next().unwrap().to_string();
                    let entry = parts.map(word).collect();
                    match witness.iter_mut().find(|(stream, _)| *stream == name) {
                        Some((_, entries)) => entries.push(entry),
                        None => witness.push((name, vec![entry])),
                    }
                }
                _ => panic!("bad inputs line `{line}`"),
            }
        }
        let wrong = [public_input[0] + E::new(1, 0), public_input[1]];
        let runs = (1..=4).map(|rate| (public_input, rate)).chain([(wrong, 1)]);
        for (input, rate) in runs {
            let annotated = input == public_input;
            let stable = prove::<StableProver>(&program, input, &witness, rate);
            for tier in __tiers_here() {
                let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, input, &witness, rate));
                let path = path.display();
                assert!(
                    experimental == stable,
                    "{tier:?}: {path} at rate {rate}: the provers disagree"
                );
            }
            assert!(!annotated || stable.is_ok(), "{}: {:?}", path.display(), stable.err());
        }
    }
}
