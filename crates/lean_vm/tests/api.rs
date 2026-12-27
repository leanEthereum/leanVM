use lean_vm::*;

const MSG_0: lean_xmss::Message = [0; lean_xmss::MESSAGE_LEN];
const MSG_1: lean_xmss::Message = [1; lean_xmss::MESSAGE_LEN];
const MSG_2: lean_xmss::Message = [2; lean_xmss::MESSAGE_LEN];

#[test]
fn public_api_end_to_end() {
    setup(0);
    set_low_memory(false);

    // 1. Eight leanXMSS signatures over three messages, three of the first, four of the second, one of the third,
    //    by four keys pruned at `b = 4` (the full key, `lean_xmss::key_gen`, is too slow). A key signs each message at
    //    its own leaf index, which the statement does not record.
    let _: fn(&lean_xmss::SecretKey) -> _ = lean_xmss::key_gen;
    let keys: Vec<_> = (0..4u8)
        .map(|k| lean_xmss::LeanXmssExpandedSecretKey::pruned(&[k; lean_xmss::SECRET_KEY_LEN], 4).unwrap())
        .collect();
    assert_eq!(keys[0].leaf_indices(), 0..=15);
    let mut lean_xmss_input = Vec::new();
    for (leaf_index, (message, count)) in (7..).zip([(MSG_0, 3), (MSG_1, 4), (MSG_2, 1)]) {
        for secret_key in &keys[..count] {
            let signature = lean_xmss::sign(secret_key, &message, leaf_index);
            lean_xmss_input.push((secret_key.public_key(), message, signature));
        }
    }
    // A leanXMSS signature starts with its leaf index, 4 bytes big-endian.
    assert_eq!((lean_xmss::PUB_KEY_SIZE, lean_xmss::SIG_SIZE), (40, 2264));
    let (pk, message, signature): &(lean_xmss::LeanXmssPublicKey, _, lean_xmss::LeanXmssSignature) =
        &lean_xmss_input[0];
    assert!(lean_xmss::verify(pk, message, signature));
    let mut bytes = signature.to_bytes();
    assert_eq!(bytes[..4], 7u32.to_be_bytes());
    // A raw signature the native verifier refuses is refused before proving.
    bytes[lean_xmss::SIG_SIZE - 1] ^= 1;
    let forged = lean_xmss::LeanXmssSignature::from_bytes(&bytes);
    assert!(!lean_xmss::verify(pk, message, &forged));
    let refused = aggregate(
        &[],
        vec![(*pk, *message, forged)],
        vec![],
        vec![],
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    );
    assert_eq!(refused.err(), Some(AggregateError::InvalidSignature));

    // 2. Three leanSPHINCS signatures, each on its own message, far below a key's limit
    let mut lean_sphincs_input = Vec::new();
    assert_eq!(lean_sphincs::SIGNATURE_LIMIT, 130_687);
    for signer in 0..3u8 {
        let secret_key = [signer; lean_sphincs::SECRET_KEY_LEN];
        let pub_key = lean_sphincs::key_gen(&secret_key);
        let message = [signer; lean_sphincs::MESSAGE_LEN];
        let signature = lean_sphincs::sign(&secret_key, &message);
        lean_sphincs_input.push((pub_key, message, signature));
    }
    // An expanded key builds the kept part of the top tree once, and signs as `sign` does.
    let expanded = lean_sphincs::LeanSphincsExpandedSecretKey::new(&[1; lean_sphincs::SECRET_KEY_LEN]);
    let (pub_key, message, signature) = &lean_sphincs_input[1];
    assert_eq!(expanded.secret_key(), &[1; lean_sphincs::SECRET_KEY_LEN]);
    assert_eq!(
        (expanded.public_key(), expanded.sign(message)),
        (*pub_key, signature.clone())
    );
    assert_eq!((lean_sphincs::PUB_KEY_SIZE, lean_sphincs::SIG_SIZE), (40, 6772));
    let (pk, message, signature): &(
        lean_sphincs::LeanSphincsPublicKey,
        _,
        lean_sphincs::LeanSphincsSignature,
    ) = &lean_sphincs_input[0];
    assert!(lean_sphincs::verify(pk, message, signature));

    // 3. Two leaves, then a root over both. Both leaves hold claims on the second message; the root's claims are the union.
    let blobs: Vec<lean_da::Blob> = vec![std::array::from_fn(|i| i as u128)];
    let matrix = lean_da::BlobMatrix::build(&blobs).unwrap();
    let commitment = matrix.commitment();
    // A cell checks against the commitment alone.
    let cell: &[lean_da::Symbol; lean_da::CELL_SYMBOLS] = matrix.cell(0, 1).unwrap();
    let path: [_; lean_da::MERKLE_PATH_LEN] = matrix.merkle_path_for_cell(0, 1).unwrap();
    assert!(lean_da::verify_cell(&commitment, 1, 0, 1, cell, &path));
    assert!(!lean_da::verify_cell(&commitment, 1, 0, 2, cell, &path));
    let left = aggregate(
        &[],
        lean_xmss_input[..4].to_vec(),
        lean_sphincs_input[..1].to_vec(),
        vec![],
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
        vec![],
        Some(&other_matrix),
        OutputClaims::All,
        2,
    )
    .unwrap();
    assert_eq!(right.0.da_commitment, Some(other_commitment));
    let too_many = vec![right.clone(); MAX_RECURSIONS + 1];
    let refused = aggregate(
        &too_many,
        vec![],
        vec![],
        vec![],
        None,
        OutputClaims::All,
        MAX_LOG_INV_RATE,
    );
    assert!(matches!(refused, Err(AggregateError::InvalidInput(_))));
    // A proof carries one blob matrix: the root passes on one child's, by default the first's.
    let (claims, proof) = aggregate(
        &[left, right],
        lean_xmss_input[7..].to_vec(),
        vec![],
        vec![],
        None,
        OutputClaims::All,
        2,
    )
    .unwrap();
    assert_eq!(claims.num_signature_claims(), 11);
    assert_eq!(claims.da_commitment, Some(commitment));

    // 4. Onto the wire, which carries only the proof: the receiver rebuilds the claims it expects, and
    //    verifying says exactly these pubkeys signed exactly these messages.
    const { assert!(PROTOCOL_VERSION >= 1) };
    let received = AggregateProof::from_bytes(&proof.to_bytes()).unwrap();
    assert!(received.verify(&claims));
    // The bindings check the stark proof with the proved machine code of the verifier, through `__verify_with`.
    assert!(!received.__verify_with(&claims, |_, _, _| false));
    let on = |message| claims.lean_xmss.iter().filter(|(_, m)| *m == message).count();
    assert_eq!((on(MSG_0), on(MSG_1), on(MSG_2)), (3, 4, 1));
    // Claims the proof does not prove fail, here one signature claim short.
    let mut fewer = claims.clone();
    fewer.lean_xmss.pop();
    assert!(!received.verify(&fewer));

    // 5. Removing some signatures from the aggregate: `OutputClaims::Only` is what we keep. Here every claim on MSG_1 goes,
    //    and one leanSPHINCS claim.
    let retained = AggregateClaims {
        lean_xmss: claims.lean_xmss.iter().filter(|(_, m)| *m != MSG_1).cloned().collect(),
        lean_sphincs: claims.lean_sphincs[1..].to_vec(),
        lean_pcs: vec![],
        da_commitment: Some(commitment),
    };
    let narrowed = aggregate(
        &[(claims, received)],
        vec![],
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

    // And the blob claim.
    let without_blobs = AggregateClaims {
        da_commitment: None,
        ..retained
    };
    let dropped = aggregate(
        &[narrowed],
        vec![],
        vec![],
        vec![],
        None,
        OutputClaims::Only(&without_blobs),
        2,
    )
    .unwrap();
    assert!(dropped.1.verify(&dropped.0));
    assert_eq!(dropped.0, without_blobs);
}

#[test]
fn public_api_lean_pcs() {
    use lean_vm::lean_pcs::{Commitment, Committed, DIGEST_BYTES, Digest, E, PcsClaim, commit, open, statement};
    setup(0);
    let opening = |seed: u64| -> (PcsClaim, Vec<u8>) {
        let words: Vec<u64> = (0..1u64 << 16).map(|i| i + seed).collect();
        let committed: Committed = commit(words);
        let commitment: Commitment = committed.commitment();
        let point: Vec<_> = (0..16).map(|i| E::new(i + seed, 1, 2)).collect();
        let (claim, proof) = open(committed, &point);
        assert_eq!(claim.commitment, commitment);
        (claim, proof)
    };
    let openings = vec![opening(1), opening(2)];
    assert!(lean_pcs::verify(&openings[0].0, &openings[0].1));
    let wanted: LeanPcsStatement = statement(&[openings[0].0.clone(), openings[1].0.clone()]).unwrap();
    // A claim's bytes start with their version, and its table has from 16 to 32 variables.
    assert_eq!(openings[0].0.encode()[0], lean_pcs::VERSION);
    assert_eq!((lean_pcs::MIN_VARIABLES, lean_pcs::MAX_VARIABLES), (16, 32));
    // A statement is 40 bytes, over at most `MAX_CLAIMS_PER_STATEMENT` claims.
    assert_eq!(wanted.len(), lean_pcs::STATEMENT_BYTES);
    let too_many = vec![openings[0].0.clone(); lean_pcs::MAX_CLAIMS_PER_STATEMENT + 1];
    assert!(statement(&too_many).is_none());
    // One aggregation takes a statement of the most claims as raw opening proofs.
    assert_eq!(lean_pcs::MAX_RAW_LEAN_PCS_OPENINGS, lean_pcs::MAX_CLAIMS_PER_STATEMENT);
    // A claim is built from its parts.
    let claim = &openings[0].0;
    let root: [u8; DIGEST_BYTES] = claim.commitment.root.0;
    let rebuilt = PcsClaim {
        commitment: Commitment {
            root: Digest(root),
            ood: claim.commitment.ood,
        },
        point: claim.point.clone(),
        value: claim.value,
    };
    assert_eq!(&rebuilt, claim);
    // An opening proof the native verifier refuses is refused before proving.
    let mut forged = openings[0].clone();
    *forged.1.last_mut().unwrap() ^= 1;
    let refused = aggregate(
        &[],
        vec![],
        vec![],
        vec![vec![forged]],
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    );
    assert_eq!(refused.err(), Some(AggregateError::InvalidOpening));
    // A leaf verifies the opening proofs, and a parent carries the statement up.
    let leaf = aggregate(
        &[],
        vec![],
        vec![],
        vec![openings],
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    )
    .unwrap();
    assert!(leaf.1.verify(&leaf.0));
    assert_eq!(leaf.0.lean_pcs, vec![wanted]);
    let (claims, proof) = aggregate(
        &[leaf],
        vec![],
        vec![],
        vec![],
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    )
    .unwrap();
    assert_eq!(claims.lean_pcs, vec![wanted]);
    assert!(proof.verify(&claims));
}

#[test]
fn vrf_reveal() {
    let key = lean_vrf::VrfKey::pruned([7; 32], 100..=199).unwrap();
    let root: lean_vrf::VrfValue = key.root();
    assert_eq!(root.len(), lean_vrf::VRF_VALUE_LEN);
    assert!(lean_vrf::verify_vrf_proof(&root, 150, &key.proof(150).unwrap()));
}
