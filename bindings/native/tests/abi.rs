use lean_pq_native::*;
use std::ptr;

const OK: i32 = 0;
const ERROR: i32 = 1;

/// More than twice what stays resident after an aggregation here, so that the release shows.
const WARM: usize = 512 << 20;

/// Resident memory in bytes, on Linux.
fn resident() -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))?;
    let kib: usize = line.trim().strip_suffix("kB")?.trim().parse().ok()?;
    Some(kib << 10)
}

/// Checks that the last aggregation released the memory warmed before it.
fn assert_released(warmed: Option<usize>) {
    // Warming waits for the release.
    assert_eq!(lpq_warm_memory(0), OK);
    if let (Some(warmed), Some(after)) = (warmed, resident()) {
        assert!(
            after + WARM / 2 <= warmed,
            "an aggregation releases its memory: {warmed} -> {after} bytes resident"
        );
    }
}

unsafe fn take(buffer: LpqBuffer) -> Vec<u8> {
    let bytes = std::slice::from_raw_parts(buffer.data, buffer.len).to_vec();
    lpq_buffer_free(buffer.data, buffer.len);
    bytes
}

#[test]
fn native_abi_signs_verifies_and_aggregates() {
    std::thread::Builder::new()
        .name("native-abi-test".to_owned())
        .stack_size(32 * 1024 * 1024)
        .spawn(|| unsafe {
            assert_eq!(lpq_setup(0), OK);
            lpq_set_low_memory(0);
            assert_eq!(lpq_protocol_version(), lean_pq::PROTOCOL_VERSION);
            let message = [42u8; 32];
            let other = [43u8; 32];

            // leanXMSS: a pruned key over the leaf indices 4..=9; an empty range fails.
            let mut xmss_key = ptr::null_mut();
            assert_eq!(
                lpq_xmss_secret_key_from_bytes([7; 32].as_ptr(), 31, &mut xmss_key),
                ERROR
            );
            assert_eq!(
                lpq_xmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 9, 4, &mut xmss_key),
                ERROR
            );
            assert!(xmss_key.is_null());
            assert_eq!(
                lpq_xmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 4, 9, &mut xmss_key),
                OK
            );
            let (mut first, mut last) = (0, 0);
            assert_eq!(
                lpq_xmss_secret_key_leaf_indices(xmss_key, &mut first, &mut last),
                OK
            );
            assert_eq!((first, last), (4, 9));
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_xmss_secret_key_to_bytes(xmss_key, &mut buffer), OK);
            assert_eq!(take(buffer), [7; 32]);
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_xmss_secret_key_public_key(xmss_key, &mut buffer), OK);
            let xmss_pk = take(buffer);
            assert_eq!(xmss_pk.len(), 32);
            // Just outside the range, the key does not sign.
            let mut buffer = LpqBuffer::default();
            for outside in [3, 10] {
                assert_eq!(
                    lpq_xmss_secret_key_sign(xmss_key, message.as_ptr(), 32, outside, &mut buffer),
                    ERROR
                );
            }
            assert_eq!(
                lpq_xmss_secret_key_sign(xmss_key, message.as_ptr(), 32, 5, &mut buffer),
                OK
            );
            let xmss_sig = take(buffer);
            assert_eq!(xmss_sig.len(), lean_pq::xmss::SIGNATURE_LEN);
            assert_eq!(
                lpq_xmss_verify(
                    xmss_pk.as_ptr(),
                    32,
                    message.as_ptr(),
                    32,
                    xmss_sig.as_ptr(),
                    xmss_sig.len()
                ),
                OK
            );
            assert_eq!(
                lpq_xmss_verify(
                    xmss_pk.as_ptr(),
                    32,
                    other.as_ptr(),
                    32,
                    xmss_sig.as_ptr(),
                    xmss_sig.len()
                ),
                ERROR
            );
            let mut error = LpqBuffer::default();
            assert_eq!(lpq_last_error(&mut error), OK);
            assert!(!take(error).is_empty());

            // The key loads from its seed and its tree cache, and signs the same.
            let mut buffer = LpqBuffer::default();
            assert_eq!(
                lpq_xmss_secret_key_cache_to_bytes(xmss_key, &mut buffer),
                OK
            );
            let cache = take(buffer);
            let mut loaded = ptr::null_mut();
            assert_eq!(
                lpq_xmss_secret_key_from_cache_bytes(
                    [7; 32].as_ptr(),
                    32,
                    xmss_pk.as_ptr(),
                    xmss_pk.len(),
                    cache.as_ptr(),
                    cache.len(),
                    &mut loaded
                ),
                OK
            );
            let mut buffer = LpqBuffer::default();
            assert_eq!(
                lpq_xmss_secret_key_sign(loaded, message.as_ptr(), 32, 5, &mut buffer),
                OK
            );
            assert_eq!(take(buffer), xmss_sig);
            lpq_xmss_secret_key_destroy(loaded);
            let mut rejected = ptr::null_mut();
            assert_eq!(
                lpq_xmss_secret_key_from_cache_bytes(
                    [7; 32].as_ptr(),
                    32,
                    xmss_pk.as_ptr(),
                    xmss_pk.len(),
                    cache.as_ptr(),
                    cache.len() - 1,
                    &mut rejected
                ),
                ERROR
            );
            assert!(rejected.is_null());
            lpq_xmss_secret_key_destroy(xmss_key);

            // leanSPHINCS
            let mut sphincs_key = ptr::null_mut();
            assert_eq!(
                lpq_sphincs_secret_key_from_seed([9; 32].as_ptr(), 32, &mut sphincs_key),
                OK
            );
            let mut buffer = LpqBuffer::default();
            assert_eq!(
                lpq_sphincs_secret_key_to_bytes(sphincs_key, &mut buffer),
                OK
            );
            let sphincs_sk = take(buffer);
            assert_eq!(sphincs_sk, [9; 32]);
            let mut restored = ptr::null_mut();
            assert_eq!(
                lpq_sphincs_secret_key_from_bytes(
                    sphincs_sk.as_ptr(),
                    sphincs_sk.len(),
                    &mut restored
                ),
                OK
            );
            lpq_sphincs_secret_key_destroy(restored);
            let mut buffer = LpqBuffer::default();
            assert_eq!(
                lpq_sphincs_secret_key_public_key(sphincs_key, &mut buffer),
                OK
            );
            let sphincs_pk = take(buffer);
            let mut buffer = LpqBuffer::default();
            assert_eq!(
                lpq_sphincs_secret_key_sign(sphincs_key, message.as_ptr(), 32, &mut buffer),
                OK
            );
            let sphincs_sig = take(buffer);
            assert_eq!(sphincs_sig.len(), lean_pq::sphincs::SIGNATURE_LEN);
            assert_eq!(
                lpq_sphincs_verify(
                    sphincs_pk.as_ptr(),
                    32,
                    message.as_ptr(),
                    32,
                    sphincs_sig.as_ptr(),
                    sphincs_sig.len()
                ),
                OK
            );
            assert_eq!(
                lpq_sphincs_verify(
                    sphincs_pk.as_ptr(),
                    32,
                    other.as_ptr(),
                    32,
                    sphincs_sig.as_ptr(),
                    sphincs_sig.len()
                ),
                ERROR
            );
            lpq_sphincs_secret_key_destroy(sphincs_key);

            // Aggregate one record of each scheme.
            let xmss_record = [&xmss_pk[..], &message, &xmss_sig].concat();
            let sphincs_record = [&sphincs_pk[..], &message, &sphincs_sig].concat();
            let mut aggregate = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_create(
                    ptr::null(),
                    0,
                    xmss_record.as_ptr(),
                    1,
                    sphincs_record.as_ptr(),
                    1,
                    &mut aggregate
                ),
                OK
            );
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_aggregate_to_bytes(aggregate, &mut buffer), OK);
            let aggregate_bytes = take(buffer);
            lpq_aggregate_destroy(aggregate);

            // Warming waits for the aggregation's release. The warmed memory stays until the next
            // aggregation ends.
            assert_eq!(lpq_warm_memory(0), OK);
            let before = resident();
            assert_eq!(lpq_warm_memory(WARM), OK);
            let warmed = resident();
            if let (Some(before), Some(warmed)) = (before, warmed) {
                assert!(
                    warmed >= before + WARM * 3 / 4,
                    "warming keeps its memory: {before} -> {warmed} bytes resident"
                );
            }

            // Decoding takes the claims the proof must prove, as 64-byte records.
            let xmss_claim = [&xmss_pk[..], &message].concat();
            let sphincs_claim = [&sphincs_pk[..], &message].concat();
            let mut decoded = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_from_bytes(
                    aggregate_bytes.as_ptr(),
                    aggregate_bytes.len(),
                    xmss_claim.as_ptr(),
                    1,
                    sphincs_claim.as_ptr(),
                    1,
                    &mut decoded
                ),
                OK
            );
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_aggregate_xmss_claims(decoded, &mut buffer), OK);
            assert_eq!(take(buffer), xmss_claim);
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_aggregate_sphincs_claims(decoded, &mut buffer), OK);
            assert_eq!(take(buffer), sphincs_claim);

            // Re-aggregating it can keep only the leanXMSS claim.
            let mut only = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_create_only(
                    &decoded,
                    1,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    xmss_claim.as_ptr(),
                    1,
                    ptr::null(),
                    0,
                    &mut only
                ),
                OK
            );
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_aggregate_xmss_claims(only, &mut buffer), OK);
            assert_eq!(take(buffer), xmss_claim);
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_aggregate_sphincs_claims(only, &mut buffer), OK);
            assert!(take(buffer).is_empty());
            lpq_aggregate_destroy(only);
            assert_released(warmed);

            // A claim the inputs do not cover fails, and leaves no handle.
            let uncovered = [&xmss_pk[..], &other].concat();
            let mut rejected = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_create_only(
                    &decoded,
                    1,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    uncovered.as_ptr(),
                    1,
                    ptr::null(),
                    0,
                    &mut rejected
                ),
                ERROR
            );
            assert!(rejected.is_null());
            lpq_aggregate_destroy(decoded);

            // The same proof against one claim short fails, and leaves no handle.
            let mut rejected = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_from_bytes(
                    aggregate_bytes.as_ptr(),
                    aggregate_bytes.len(),
                    xmss_claim.as_ptr(),
                    1,
                    ptr::null(),
                    0,
                    &mut rejected
                ),
                ERROR
            );
            assert!(rejected.is_null());
        })
        .expect("test thread starts")
        .join()
        .expect("test thread completes");
}

#[test]
fn native_abi_signs_at_the_last_leaf_index() {
    unsafe {
        let message = [42u8; 32];
        let mut key = ptr::null_mut();
        assert_eq!(
            lpq_xmss_secret_key_from_seed_pruned(
                [7; 32].as_ptr(),
                32,
                u32::MAX - 1,
                u32::MAX,
                &mut key
            ),
            OK
        );
        let (mut first, mut last) = (0, 0);
        assert_eq!(
            lpq_xmss_secret_key_leaf_indices(key, &mut first, &mut last),
            OK
        );
        assert_eq!((first, last), (u32::MAX - 1, u32::MAX));
        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_xmss_secret_key_public_key(key, &mut buffer), OK);
        let public_key = take(buffer);
        let mut buffer = LpqBuffer::default();
        assert_eq!(
            lpq_xmss_secret_key_sign(key, message.as_ptr(), 32, u32::MAX, &mut buffer),
            OK
        );
        let signature = take(buffer);
        assert_eq!(
            lpq_xmss_verify(
                public_key.as_ptr(),
                32,
                message.as_ptr(),
                32,
                signature.as_ptr(),
                signature.len()
            ),
            OK
        );
        lpq_xmss_secret_key_destroy(key);
    }
}

// Each call would hash the whole tree if it built the key before checking its arguments.
#[test]
fn native_abi_checks_a_whole_tree_key_before_building_it() {
    unsafe {
        let mut key = ptr::null_mut();
        assert_eq!(lpq_xmss_secret_key_generate(ptr::null_mut()), ERROR);
        assert_eq!(
            lpq_xmss_secret_key_from_bytes([7; 32].as_ptr(), 32, ptr::null_mut()),
            ERROR
        );
        assert_eq!(
            lpq_xmss_secret_key_from_bytes([7; 33].as_ptr(), 33, &mut key),
            ERROR
        );
        assert!(key.is_null());
    }
}

#[test]
fn native_abi_reveals_and_verifies_vrf_proofs() {
    unsafe {
        let seed = [9u8; 32];
        let mut key = ptr::null_mut();
        // The whole tree is the default; its seed is checked before any hashing.
        assert_eq!(lpq_vrf_key_from_seed(seed.as_ptr(), 31, &mut key), ERROR);
        assert_eq!(
            lpq_vrf_key_from_seed_pruned(seed.as_ptr(), 32, 5, 5, &mut key),
            ERROR
        );
        assert_eq!(
            lpq_vrf_key_from_seed_pruned(seed.as_ptr(), 32, 100, 200, &mut key),
            OK
        );

        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_vrf_key_root(key, &mut buffer), OK);
        let root = take(buffer);
        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_vrf_key_proof(key, 99, &mut buffer), ERROR);
        assert_eq!(lpq_vrf_key_proof(key, 150, &mut buffer), OK);
        let proof = take(buffer);
        assert_eq!(proof.len(), lean_pq::vrf::PROOF_LEN);
        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_vrf_key_cache_to_bytes(key, &mut buffer), OK);
        let cache = take(buffer);
        lpq_vrf_key_destroy(key);

        let mut key = ptr::null_mut();
        assert_eq!(
            lpq_vrf_key_from_cache_bytes(
                seed.as_ptr(),
                32,
                [0; 32].as_ptr(),
                32,
                cache.as_ptr(),
                cache.len(),
                &mut key
            ),
            ERROR
        );
        assert_eq!(
            lpq_vrf_key_from_cache_bytes(
                seed.as_ptr(),
                32,
                root.as_ptr(),
                32,
                cache.as_ptr(),
                cache.len(),
                &mut key
            ),
            OK
        );
        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_vrf_key_root(key, &mut buffer), OK);
        assert_eq!(take(buffer), root);
        lpq_vrf_key_destroy(key);

        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 32, 150, proof.as_ptr(), proof.len()),
            OK
        );
        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 32, 151, proof.as_ptr(), proof.len()),
            ERROR
        );
        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 32, 150, proof.as_ptr(), 32),
            ERROR
        );
    }
}
