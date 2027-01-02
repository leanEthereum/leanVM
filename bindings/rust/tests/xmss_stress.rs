//! Differential and proptest checks of leanXMSS verification: the bindings' verifier (`lean_xmss`'s,
//! which aggregation runs) against `eth-xmss-vrf`'s, whose signer the bindings use.

use std::sync::LazyLock;

use lean_pq::xmss::{PublicKey, SecretKey, Signature, SIGNATURE_LEN};
use lean_pq::{Error, MESSAGE_LEN, PUBLIC_KEY_LEN};
use proptest::prelude::*;

const LEAF: u32 = 1;

static KEY: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::pruned([0x5a; 32], 2).unwrap());
static MESSAGE: [u8; MESSAGE_LEN] = [0x3c; MESSAGE_LEN];
static VALID_SIG: LazyLock<Signature> = LazyLock::new(|| KEY.sign(&MESSAGE, LEAF).unwrap());

fn reference_verify(
    pk: &[u8; PUBLIC_KEY_LEN],
    msg: &[u8; MESSAGE_LEN],
    sig: &[u8; SIGNATURE_LEN],
) -> bool {
    eth_xmss_vrf::xmss::verify_bytes(pk, msg, sig).is_ok()
}

/// The bindings' verifier, on raw bytes.
fn binding_verify(
    pk: &[u8; PUBLIC_KEY_LEN],
    msg: &[u8; MESSAGE_LEN],
    sig: &[u8; SIGNATURE_LEN],
) -> bool {
    PublicKey::from_bytes(pk)
        .unwrap()
        .verify(msg, &Signature::from_bytes(sig).unwrap())
        .is_ok()
}

#[test]
fn single_bit_flips_across_all_regions_rejected() {
    let pk_bytes = KEY.public_key().to_bytes();
    let sig_bytes = VALID_SIG.to_bytes();

    for bit in 0..(MESSAGE_LEN * 8) {
        let mut msg = MESSAGE;
        msg[bit / 8] ^= 1 << (bit % 8);
        assert_eq!(
            KEY.public_key().verify(&msg, &VALID_SIG),
            Err(Error::XmssVerify { leaf_index: LEAF })
        );
        assert!(!reference_verify(&pk_bytes, &msg, &sig_bytes));
    }
    for bit in 0..(PUBLIC_KEY_LEN * 8) {
        let mut pk = pk_bytes;
        pk[bit / 8] ^= 1 << (bit % 8);
        assert!(PublicKey::from_bytes(&pk)
            .unwrap()
            .verify(&MESSAGE, &VALID_SIG)
            .is_err());
        assert!(!reference_verify(&pk, &MESSAGE, &sig_bytes));
    }

    // Every bit of the leaf index, then a sample across the rest of the signature.
    for bit in 0..32 {
        let mut mutated = sig_bytes;
        mutated[bit / 8] ^= 1 << (bit % 8);
        assert!(!binding_verify(&pk_bytes, &MESSAGE, &mutated));
        assert!(!reference_verify(&pk_bytes, &MESSAGE, &mutated));
    }
    for byte_idx in (4..SIGNATURE_LEN).step_by(5) {
        for bit_in_byte in [0usize, 7] {
            let mut mutated = sig_bytes;
            mutated[byte_idx] ^= 1 << bit_in_byte;
            let got = binding_verify(&pk_bytes, &MESSAGE, &mutated);
            let want = reference_verify(&pk_bytes, &MESSAGE, &mutated);
            assert_eq!(got, want, "mismatch at byte {byte_idx} bit {bit_in_byte}");
            assert!(!got, "mutated signature accepted at byte {byte_idx}");
        }
    }
}

#[test]
fn a_signature_moved_to_another_leaf_index_is_rejected() {
    let pk_bytes = KEY.public_key().to_bytes();
    for other in [0, 2, 3, 0xA5C3_7E19, LEAF.swap_bytes(), u32::MAX] {
        let mut sig = VALID_SIG.to_bytes();
        sig[..4].copy_from_slice(&other.to_be_bytes());
        assert_eq!(
            binding_verify(&pk_bytes, &MESSAGE, &sig),
            reference_verify(&pk_bytes, &MESSAGE, &sig)
        );
        assert!(!reference_verify(&pk_bytes, &MESSAGE, &sig));
    }
}

fn pseudo_random_signature(seed: u64) -> [u8; SIGNATURE_LEN] {
    let mut sig = [0u8; SIGNATURE_LEN];
    let mut x = seed ^ 0x9e37_79b9_7f4a_7c15;
    for chunk in sig.chunks_mut(8) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let bytes = x.to_le_bytes();
        chunk.copy_from_slice(&bytes[..chunk.len()]);
    }
    sig
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn differential_mutation_matches_reference(
        target in 0u8..4,
        byte_pos in 0usize..SIGNATURE_LEN,
        mask in 1u8..=255u8,
        extra_flip in proptest::option::of((0usize..SIGNATURE_LEN, 1u8..=255u8)),
    ) {
        let mut pk = KEY.public_key().to_bytes();
        let mut msg = MESSAGE;
        let mut sig = VALID_SIG.to_bytes();

        match target {
            0 => pk[byte_pos % PUBLIC_KEY_LEN] ^= mask,
            1 => msg[byte_pos % MESSAGE_LEN] ^= mask,
            2 => sig[byte_pos] ^= mask,
            _ => {}
        }
        if let Some((pos, m)) = extra_flip {
            sig[pos] ^= m;
        }

        let got = binding_verify(&pk, &msg, &sig);
        let want = reference_verify(&pk, &msg, &sig);
        prop_assert_eq!(got, want);

        let via_api = PublicKey::from_bytes(&pk)
            .unwrap()
            .verify(&msg, &Signature::from_bytes(&sig).unwrap())
            .is_ok();
        prop_assert_eq!(via_api, want);
    }

    #[test]
    fn differential_random_inputs_match_reference(
        pk in any::<[u8; PUBLIC_KEY_LEN]>(),
        msg in any::<[u8; MESSAGE_LEN]>(),
        seed in any::<u64>(),
    ) {
        let sig = pseudo_random_signature(seed);
        let got = binding_verify(&pk, &msg, &sig);
        let want = reference_verify(&pk, &msg, &sig);
        prop_assert_eq!(got, want);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn fresh_signatures_at_random_leaf_indices_verify(
        leaf in 0u32..8,
        seed in any::<[u8; 32]>(),
        msg in any::<[u8; MESSAGE_LEN]>(),
    ) {
        let key = SecretKey::pruned(seed, 3).unwrap();
        let sig = key.sign(&msg, leaf).unwrap().to_bytes();
        let pk = key.public_key().to_bytes();
        prop_assert_eq!(&sig[..4], &leaf.to_be_bytes()[..]);
        prop_assert!(binding_verify(&pk, &msg, &sig));
        prop_assert!(reference_verify(&pk, &msg, &sig));
    }
}
