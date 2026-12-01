//! End-to-end drop-in tests for `lean_circuit::agg` mirroring `crates/lean_vm/tests/api.rs`.

use lean_circuit::agg::*;

const MSG_0: lean_xmss::Message = [0; lean_xmss::MESSAGE_LEN];
const MSG_1: lean_xmss::Message = [1; lean_xmss::MESSAGE_LEN];
const MSG_2: lean_xmss::Message = [2; lean_xmss::MESSAGE_LEN];

#[test]
fn dropin_api_end_to_end() {
    setup(0);

    // 1. Eight leanXMSS signatures over three messages, by four keys (exact mirror of `lean_vm/tests/api.rs`).
    let keys: Vec<_> = (0..4u8)
        .map(|k| lean_xmss::key_gen(&[k; lean_xmss::SECRET_KEY_LEN]))
        .collect();
    for (secret_key, _) in &keys {
        secret_key.set_bottom_tree_cache_size(4);
        secret_key.prepare(7);
    }
    let mut lean_xmss_input = Vec::new();
    for (leaf_index, (message, count)) in (7..).zip([(MSG_0, 3), (MSG_1, 4), (MSG_2, 1)]) {
        for (secret_key, pub_key) in &keys[..count] {
            let signature = lean_xmss::sign(secret_key, &message, leaf_index);
            lean_xmss_input.push((*pub_key, message, signature));
        }
    }

    // 2. Three leanSPHINCS signatures, each on its own message.
    let mut lean_sphincs_input = Vec::new();
    for signer in 0..3u8 {
        let secret_key = [signer; lean_sphincs::SECRET_KEY_LEN];
        let pub_key = lean_sphincs::key_gen(&secret_key);
        let message = [signer; lean_sphincs::MESSAGE_LEN];
        let signature = lean_sphincs::sign(&secret_key, &message);
        lean_sphincs_input.push((pub_key, message, signature));
    }

    // 3. Two mixed leaves (XMSS + SPHINCS + 1-blob DA), then a mixed root over both + 1 extra raw XMSS sig.
    let blobs: Vec<lean_da::Blob> = vec![std::array::from_fn(|i| i as u128)];
    let matrix = lean_da::BlobMatrix::build(&blobs).unwrap();
    let commitment = matrix.commitment();
    let left = aggregate(
        &[],
        lean_xmss_input[..4].to_vec(),
        lean_sphincs_input[..1].to_vec(),
        Some(&matrix),
        OutputClaims::All,
        2,
    )
    .unwrap();
    assert!(left.1.verify(&left.0));
    assert_eq!(left.0.da_commitment, Some(commitment));

    let other_blobs: Vec<lean_da::Blob> = blobs.iter().map(|blob| blob.map(|x| x ^ 42)).collect();
    let other_matrix = lean_da::BlobMatrix::build(&other_blobs).unwrap();
    let other_commitment = other_matrix.commitment();
    let right = aggregate(
        &[],
        lean_xmss_input[4..7].to_vec(),
        lean_sphincs_input[1..].to_vec(),
        Some(&other_matrix),
        OutputClaims::All,
        2,
    )
    .unwrap();
    assert!(right.1.verify(&right.0));
    assert_eq!(right.0.da_commitment, Some(other_commitment));

    // Root inherits the first child's DA commitment by default.
    let (claims, proof) = aggregate(
        &[left, right],
        lean_xmss_input[7..].to_vec(),
        vec![],
        None,
        OutputClaims::All,
        2,
    )
    .unwrap();
    assert_eq!(claims.num_signature_claims(), 11);
    assert_eq!(claims.da_commitment, Some(commitment));

    // 4. Wire round-trip and negative claim modification check.
    const { assert!(PROTOCOL_VERSION >= 1) };
    let received = AggregateProof::from_bytes(&proof.to_bytes()).unwrap();
    assert!(received.verify(&claims));
    let on = |message| claims.lean_xmss.iter().filter(|(_, m)| *m == message).count();
    assert_eq!((on(MSG_0), on(MSG_1), on(MSG_2)), (3, 4, 1));
    let mut fewer = claims.clone();
    fewer.lean_xmss.pop();
    assert!(!received.verify(&fewer));

    // 5. Removing selected signatures with `OutputClaims::Only`.
    let retained = AggregateClaims {
        lean_xmss: claims.lean_xmss.iter().filter(|(_, m)| *m != MSG_1).cloned().collect(),
        lean_sphincs: claims.lean_sphincs[1..].to_vec(),
        da_commitment: Some(commitment),
    };
    let narrowed = aggregate(
        &[(claims, received)],
        vec![],
        vec![],
        None,
        OutputClaims::Only(&retained),
        2,
    )
    .unwrap();
    assert!(narrowed.1.verify(&narrowed.0));
    assert_eq!(narrowed.0, retained);
    assert_eq!(narrowed.0.num_signature_claims(), 11 - 4 - 1);

    // 6. Dropping the blob claim (depth 3 recursion).
    let without_blobs = AggregateClaims {
        da_commitment: None,
        ..retained
    };
    let dropped = aggregate(&[narrowed], vec![], vec![], None, OutputClaims::Only(&without_blobs), 2).unwrap();
    assert!(dropped.1.verify(&dropped.0));
    assert_eq!(dropped.0, without_blobs);
}

#[test]
fn dropin_api_rejects_invalid_inputs_and_tampered_children() {
    setup(0);

    // Empty output rejected.
    assert!(matches!(
        aggregate(&[], vec![], vec![], None, OutputClaims::All, 2),
        Err(AggregateError::InvalidInput(_))
    ));
    // Out-of-range rate rejected.
    assert!(matches!(
        aggregate(&[], vec![], vec![], None, OutputClaims::All, 0),
        Err(AggregateError::InvalidInput(_))
    ));

    // Invalid raw signature rejected before proving.
    let (sk, pk) = lean_xmss::key_gen(&[9u8; lean_xmss::SECRET_KEY_LEN]);
    let sig = lean_xmss::sign(&sk, &MSG_0, 0);
    assert_eq!(
        aggregate(&[], vec![(pk, MSG_1, sig.clone())], vec![], None, OutputClaims::All, 2).unwrap_err(),
        AggregateError::InvalidSignature
    );

    // Valid leaf, then negative tests against it.
    let leaf = aggregate(&[], vec![(pk, MSG_0, sig)], vec![], None, OutputClaims::All, 1).unwrap();
    assert!(leaf.1.verify(&leaf.0));

    // Uncovered `OutputClaims::Only` rejected.
    let forged = AggregateClaims {
        lean_xmss: vec![(pk, MSG_1)],
        lean_sphincs: vec![],
        da_commitment: None,
    };
    assert!(matches!(
        aggregate(
            std::slice::from_ref(&leaf),
            vec![],
            vec![],
            None,
            OutputClaims::Only(&forged),
            1
        ),
        Err(AggregateError::InvalidInput(_))
    ));

    // Tampered child proof fails in-circuit and returns `ProvingFailed`.
    let mut bad_bytes = leaf.1.to_bytes();
    let last = bad_bytes.len() - 1;
    bad_bytes[last] ^= 1;
    if let Some(tampered) = AggregateProof::from_bytes(&bad_bytes) {
        assert!(!tampered.verify(&leaf.0));
        assert_eq!(
            aggregate(&[(leaf.0, tampered)], vec![], vec![], None, OutputClaims::All, 1).unwrap_err(),
            AggregateError::ProvingFailed
        );
    }
}
