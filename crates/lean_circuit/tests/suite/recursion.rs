//! The recursion circuit over leanXMSS leaves: valid children satisfy it and its proof verifies; a changed child
//! proof, or claims that are not the child's, fail it; the circuit depends on the children's shapes alone.

use lean_circuit::programs::common::{claim_lanes, empty_list_digest, list_digest, native_statement};
use lean_circuit::programs::xmss::XmssCircuit;
use lean_circuit::recursion::{Child, Node, node};
use lean_circuit::{check, prove};
use lean_vm_core::StableProver;
use verifier::circuit::verify_circuit;

struct Leaf {
    circuit: verifier::circuit::Circuit,
    claims: Vec<[u64; 8]>,
    proof: verifier::Proof,
}

fn leaf(n: usize, offset: usize) -> Leaf {
    let all = aggregation::signers_cache::get_signers::<StableProver>(offset + n);
    let signers = &all[offset..offset + n];
    let xmss = XmssCircuit::new(n);
    let (witness, public) = xmss.witness(signers);
    let (proof, _) = prove(&xmss.circuit, &witness, &public, RATE).expect("the leaf proves");
    let claims = signers
        .iter()
        .map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m))
        .collect();
    Leaf {
        circuit: xmss.circuit,
        claims,
        proof,
    }
}

/// The leaves' rate.
const RATE: usize = 2;

fn leaves() -> [Leaf; 2] {
    [leaf(2, 0), leaf(1, 2)]
}

fn children(leaves: &[Leaf]) -> Vec<Child<'_>> {
    leaves
        .iter()
        .map(|l| Child {
            circuit: &l.circuit,
            log_inv_rate: RATE,
            claims: &l.claims,
            proof: Some(&l.proof),
        })
        .collect()
}

/// A node fails if its builder saw a failed check and its witness fails its circuit.
fn assert_fails(node: &Node, what: &str) {
    assert!(!node.failures.is_empty(), "{what}: a check fails on the values");
    assert!(
        check(&node.circuit, &node.witness, &node.public).is_err(),
        "{what}: the witness fails the circuit"
    );
}

#[test]
fn two_leaves_recurse() {
    let leaves = leaves();
    let node = node(&children(&leaves));
    assert!(node.failures.is_empty(), "valid children: {:?}", node.failures);
    if let Err(errors) = check(&node.circuit, &node.witness, &node.public) {
        panic!(
            "{}",
            errors.iter().take(12).map(|e| format!("\n  {e}")).collect::<String>()
        );
    }
    let all: Vec<[u64; 8]> = leaves.iter().flat_map(|l| l.claims.iter().copied()).collect();
    assert_eq!(
        node.public,
        native_statement([list_digest(&all), empty_list_digest()], [0; 4]),
        "the node's statement is the merged list's"
    );
    // The verifier's circuit, from the children's shapes alone.
    let shapes: Vec<Child> = children(&leaves)
        .into_iter()
        .map(|c| Child { proof: None, ..c })
        .collect();
    let shape = lean_circuit::recursion::node(&shapes);
    assert_eq!(shape.circuit, node.circuit, "the circuit is the children's shapes'");
    let (proof, _) = prove(&node.circuit, &node.witness, &node.public, 1).expect("the node proves");
    verify_circuit(&shape.circuit, &node.public, &proof).expect("the node verifies");
    let mut other = node.public;
    other[0] ^= 1;
    assert!(
        verify_circuit(&shape.circuit, &other, &proof).is_err(),
        "another statement"
    );
}

#[test]
fn a_changed_child_proof_fails() {
    let leaves = leaves();
    let len = leaves[0].proof.stream.len();
    // Scalars across the whole stream: the commitment, the bus, the table sumcheck, the Keccak reduction, WHIR.
    for i in (0..len).step_by(len / 9).chain([len - 1]) {
        let mut proof = leaves[0].proof.clone();
        proof.stream[i].c1 ^= 1 << 5;
        let mut c = children(&leaves);
        c[0].proof = Some(&proof);
        assert_fails(&node(&c), &format!("stream scalar {i}"));
    }
    for phase in 0..leaves[1].proof.merkle_openings.len() {
        let mut proof = leaves[1].proof.clone();
        let path = &mut proof.merkle_openings[phase][0];
        path.siblings[1][7] ^= 1;
        let mut c = children(&leaves);
        c[1].proof = Some(&proof);
        assert_fails(&node(&c), &format!("a sibling of phase {phase}"));
        let mut proof = leaves[1].proof.clone();
        proof.merkle_openings[phase][1].leaf[3].0 ^= 1;
        let mut c = children(&leaves);
        c[1].proof = Some(&proof);
        assert_fails(&node(&c), &format!("a leaf word of phase {phase}"));
    }
}

#[test]
fn claims_that_are_not_the_childs_fail() {
    let leaves = leaves();
    let mut claims = leaves[0].claims.clone();
    claims[1][5] ^= 1;
    let mut c = children(&leaves);
    c[0].claims = &claims;
    assert_fails(&node(&c), "a changed claim");
    // The other leaf's proof under this leaf's claims.
    let mut c = children(&leaves);
    c[1].proof = Some(&leaves[0].proof);
    assert_fails(&node(&c), "a proof of other claims");
}

/// A node over children whose proof is not the one the native verifier reads: it never panics, and reports it.
fn assert_reported(leaves: &[Leaf], proof: &verifier::Proof, what: &str) {
    assert!(
        verify_circuit(&leaves[0].circuit, &leaf_statement(&leaves[0]), proof).is_err(),
        "{what}: the native verifier rejects it"
    );
    let mut c = children(leaves);
    c[0].proof = Some(proof);
    let node = node(&c);
    assert!(!node.failures.is_empty(), "{what}: reported");
}

fn leaf_statement(leaf: &Leaf) -> [u8; 32] {
    native_statement([list_digest(&leaf.claims), empty_list_digest()], [0; 4])
}

#[test]
fn a_proof_of_the_wrong_shape_is_reported() {
    let leaves = leaves();
    let honest = &leaves[0].proof;
    assert!(verify_circuit(&leaves[0].circuit, &leaf_statement(&leaves[0]), honest).is_ok());
    let mut p = honest.clone();
    p.stream.push(verifier::E::new(1, 0));
    assert_reported(&leaves, &p, "a trailing scalar");
    let mut p = honest.clone();
    p.stream.truncate(p.stream.len() / 2);
    assert_reported(&leaves, &p, "a truncated stream");
    let mut p = honest.clone();
    p.merkle_openings.push(p.merkle_openings[0].clone());
    assert_reported(&leaves, &p, "an extra phase of openings");
    let mut p = honest.clone();
    p.merkle_openings.clear();
    assert_reported(&leaves, &p, "no openings");
    let mut p = honest.clone();
    p.merkle_openings[1].pop();
    assert_reported(&leaves, &p, "a missing path");
    let mut p = honest.clone();
    p.merkle_openings[0][0].siblings.pop();
    assert_reported(&leaves, &p, "a short path");
    let mut p = honest.clone();
    p.merkle_openings[2][0].leaf.pop();
    assert_reported(&leaves, &p, "a short leaf");
    let mut p = honest.clone();
    p.merkle_openings[0][0].leaf_index ^= 1;
    assert_reported(&leaves, &p, "an opening at another position");
    // Longer than the protocol's: the circuit reads the protocol's prefix, which verifies, and the node reports it.
    let mut p = honest.clone();
    p.merkle_openings[0][0].siblings.push([0; 32]);
    assert_reported(&leaves, &p, "an extra sibling");
    let mut p = honest.clone();
    let extra = p.merkle_openings[1][0].clone();
    p.merkle_openings[1].push(extra);
    assert_reported(&leaves, &p, "an extra path");
    let mut p = honest.clone();
    p.merkle_openings[2][0].leaf.push(verifier::K(0));
    assert_reported(&leaves, &p, "an extra leaf word");
}

#[test]
fn node_verifies_recursion_child_with_deferred_wiring() {
    let leaves = leaves();
    let lvl1 = node(&children(&leaves));
    assert!(lvl1.failures.is_empty(), "{:?}", lvl1.failures);
    let (lvl1_proof, _) = prove(&lvl1.circuit, &lvl1.witness, &lvl1.public, 1).expect("level 1 proves");
    verify_circuit(&lvl1.circuit, &lvl1.public, &lvl1_proof).expect("level 1 verifies");

    let all_claims: Vec<_> = leaves.iter().flat_map(|l| l.claims.iter().copied()).collect();
    let child1 = Child {
        circuit: &lvl1.circuit,
        log_inv_rate: 1,
        claims: &all_claims,
        proof: Some(&lvl1_proof),
    };
    let lvl2 = node(&[child1]);
    assert!(lvl2.failures.is_empty(), "level 2 failures: {:?}", lvl2.failures);
    assert_eq!(lvl2.deferred.len(), 1);
    let stack = verifier::circuit::RegisteredStack::of_circuit(&lvl1.circuit);
    assert!(!stack.is_empty());
    assert_eq!(
        stack.evaluate(&lvl1.circuit, &lvl2.deferred[0].point),
        lvl2.deferred[0].value,
        "deferred wiring claim matches W(point)"
    );
    check(&lvl2.circuit, &lvl2.witness, &lvl2.public).expect("level 2 checks");
    let (lvl2_proof, _) = prove(&lvl2.circuit, &lvl2.witness, &lvl2.public, 1).expect("level 2 proves");
    verify_circuit(&lvl2.circuit, &lvl2.public, &lvl2_proof).expect("level 2 verifies");
}
