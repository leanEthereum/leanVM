use aggregation::AggregateProof;
use aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};
use fv_entry::{Error, decode_output, encode, prove};
use stable_lean_vm_core::StableProver;

/// A leaf from both schemes' signers, then a node of it, through the bytes: each proof verifies against its claims,
/// and a cut guest or input, or a child whose point is cut, is refused.
#[test]
fn a_leaf_and_its_parent_through_the_bytes() {
    <StableProver as isa::Prover>::init();
    let input = encode(
        1,
        &[],
        &get_signers::<StableProver>(2),
        &get_lean_sphincs_signers::<StableProver>(1),
    );
    let guest = aggregation::unified_guest().to_bytes();
    let mut out = vec![0; 1 << 24];
    let written = prove(&guest, &input, &mut out).expect("the leaf proves");
    let (claims, proof) = decode_output(&out[..written]).expect("the output decodes");
    assert_eq!((claims.lean_xmss.len(), claims.lean_sphincs.len()), (2, 1));
    assert!(proof.verify(&claims));
    assert_eq!(prove(&guest[..guest.len() - 1], &input, &mut out), Err(Error::Guest));
    assert_eq!(prove(&guest, &input[..input.len() - 1], &mut out), Err(Error::Decode));

    let (point, vm_proof) = proof.__parts();
    let cut = AggregateProof::__from_parts(point[1..].to_vec(), vm_proof.clone());
    assert_eq!(
        prove(&guest, &encode(1, &[(claims.clone(), cut)], &[], &[]), &mut out),
        Err(Error::Decode)
    );
    let input = encode(1, &[(claims.clone(), proof)], &[], &[]);
    let written = prove(&guest, &input, &mut out).expect("the parent proves");
    let (parent, proof) = decode_output(&out[..written]).expect("the output decodes");
    assert_eq!(parent, claims);
    assert!(proof.verify(&parent));
    assert_eq!(prove(&guest, &input[..input.len() - 1], &mut out), Err(Error::Decode));
}
