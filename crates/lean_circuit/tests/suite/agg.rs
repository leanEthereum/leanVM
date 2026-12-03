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
    let leaf = aggregate(&[], vec![(pk, MSG_0, sig)], vec![], None, OutputClaims::All, 2).unwrap();
    // A child proved at another rate than the uniform step's is rejected before proving.
    let sig1 = lean_xmss::sign(&sk, &MSG_0, 3);
    let off_rate = aggregate(&[], vec![(pk, MSG_0, sig1)], vec![], None, OutputClaims::All, 1).unwrap();
    assert!(off_rate.1.verify(&off_rate.0), "a root at any rate verifies");
    assert_eq!(
        aggregate(&[off_rate], vec![], vec![], None, OutputClaims::All, 2).unwrap_err(),
        AggregateError::InvalidChild
    );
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
            aggregate(
                &[(leaf.0.clone(), tampered)],
                vec![],
                vec![],
                None,
                OutputClaims::All,
                1
            )
            .unwrap_err(),
            AggregateError::ProvingFailed
        );
    }

    // Tampered `w_point` fails deferred-wiring check and returns `ProvingFailed`.
    let mut bad_wpoint = leaf.1.to_bytes();
    bad_wpoint[8] ^= 1; // flip bit 0 of `w_point[0].c0`
    let bad_wp_proof = AggregateProof::from_bytes(&bad_wpoint).expect("still decodes");
    assert!(!bad_wp_proof.verify(&leaf.0));
    assert_eq!(
        aggregate(
            &[(leaf.0.clone(), bad_wp_proof)],
            vec![],
            vec![],
            None,
            OutputClaims::All,
            1
        )
        .unwrap_err(),
        AggregateError::ProvingFailed
    );

    // Empty child claims rejected as `InvalidChild`.
    let empty_claims = AggregateClaims {
        lean_xmss: vec![],
        lean_sphincs: vec![],
        da_commitment: None,
    };
    assert_eq!(
        aggregate(
            &[(empty_claims, leaf.1.clone())],
            vec![],
            vec![],
            None,
            OutputClaims::All,
            1
        )
        .unwrap_err(),
        AggregateError::InvalidChild
    );

    // Duplicate `(pk, msg)` where the second signature is invalid must still be rejected.
    let sig_valid = lean_xmss::sign(&sk, &MSG_0, 1);
    let sig_wrong_msg = lean_xmss::sign(&sk, &MSG_1, 2);
    assert_eq!(
        aggregate(
            &[],
            vec![(pk, MSG_0, sig_valid), (pk, MSG_0, sig_wrong_msg)],
            vec![],
            None,
            OutputClaims::All,
            1,
        )
        .unwrap_err(),
        AggregateError::InvalidSignature
    );
}

#[test]
fn dropin_api_multichunk_and_three_child_binary_tree_folding() {
    setup(0);

    // 18 unique leanXMSS signatures (> xmss_cap = 16 -> 2 Clean xmss_16.lcir leaf chunks)
    // + 5 unique leanSPHINCS signatures (> sphincs_cap = 4 -> 2 Clean sphincs_4.lcir leaf chunks).
    let (sk_x, pk_x) = lean_xmss::key_gen(&[11u8; lean_xmss::SECRET_KEY_LEN]);
    sk_x.set_bottom_tree_cache_size(4);
    sk_x.prepare(0);
    let xmss_18: Vec<_> = (0..18u8)
        .map(|i| {
            let msg = [i; lean_xmss::MESSAGE_LEN];
            let sig = lean_xmss::sign(&sk_x, &msg, u32::from(i));
            (pk_x, msg, sig)
        })
        .collect();
    let sphincs_5: Vec<_> = (0..5u8)
        .map(|i| {
            let sk = [100 + i; lean_sphincs::SECRET_KEY_LEN];
            let pk = lean_sphincs::key_gen(&sk);
            let msg = [200 + i; lean_sphincs::MESSAGE_LEN];
            let sig = lean_sphincs::sign(&sk, &msg);
            (pk, msg, sig)
        })
        .collect();

    let (multi_claims, multi_proof) = aggregate(&[], xmss_18, sphincs_5, None, OutputClaims::All, 1).unwrap();
    assert_eq!(multi_claims.lean_xmss.len(), 18);
    assert_eq!(multi_claims.lean_sphincs.len(), 5);
    assert!(multi_proof.verify(&multi_claims));

    // Three children at the uniform step's rate, with DA on child #2 (index 2), folded via binary tree
    // and narrowed via `OutputClaims::Only` keeping child #2's DA and a subset of claims from all three children.
    let (sk2, pk2) = lean_xmss::key_gen(&[22u8; lean_xmss::SECRET_KEY_LEN]);
    let s_a = lean_xmss::sign(&sk2, &MSG_0, 0);
    let s_b = lean_xmss::sign(&sk2, &MSG_1, 1);
    let s_c = lean_xmss::sign(&sk2, &MSG_2, 2);
    let blobs_c: Vec<lean_da::Blob> = vec![std::array::from_fn(|i| (i as u128).wrapping_mul(7))];
    let matrix_c = lean_da::BlobMatrix::build(&blobs_c).unwrap();
    let comm_c = matrix_c.commitment();

    let child0 = aggregate(&[], vec![(pk2, MSG_0, s_a)], vec![], None, OutputClaims::All, 2).unwrap();
    let child1 = aggregate(&[], vec![(pk2, MSG_1, s_b)], vec![], None, OutputClaims::All, 2).unwrap();
    let child2 = aggregate(
        &[],
        vec![(pk2, MSG_2, s_c)],
        vec![],
        Some(&matrix_c),
        OutputClaims::All,
        2,
    )
    .unwrap();

    let wanted = AggregateClaims {
        lean_xmss: vec![(pk2, MSG_0), (pk2, MSG_2)],
        lean_sphincs: vec![],
        da_commitment: Some(comm_c),
    };
    let (folded_claims, folded_proof) = aggregate(
        &[child0.clone(), child1, child2.clone()],
        vec![],
        vec![],
        None,
        OutputClaims::Only(&wanted),
        4,
    )
    .unwrap();
    assert_eq!(folded_claims, wanted);
    let rt = AggregateProof::from_bytes(&folded_proof.to_bytes()).unwrap();
    assert!(rt.verify(&folded_claims));

    // Two children merged with nothing else, the root at rate 1/2.
    let (pair_claims, pair_proof) =
        aggregate(&[child0, child2], vec![], vec![], None, OutputClaims::Only(&wanted), 1).unwrap();
    assert_eq!(pair_claims, wanted);
    assert!(pair_proof.verify(&pair_claims));
}
