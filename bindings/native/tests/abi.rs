use lean_pq_native::*;
use std::ptr;
use std::time::{Duration, Instant};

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

/// Longer than memory stays after the last aggregation.
const IDLE: Duration = Duration::from_secs(20);

/// Checks that memory stays for a while after the last aggregation, then returns to the kernel.
fn assert_kept_then_released(warmed: Option<usize>) {
    let Some(warmed) = warmed else {
        return;
    };
    // Well within the delay, and long after an immediate release would have ended.
    std::thread::sleep(Duration::from_secs(1));
    let kept = resident().unwrap();
    assert!(
        kept + WARM / 4 >= warmed,
        "memory stays for the next aggregation: {warmed} -> {kept} bytes resident"
    );
    let idle = Instant::now();
    while let Some(after) = resident().filter(|after| after + WARM / 2 > warmed) {
        assert!(
            idle.elapsed() < IDLE,
            "an idle process releases its memory: {warmed} -> {after} bytes resident"
        );
        std::thread::sleep(Duration::from_millis(100));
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
            let message = [42u8; 36];
            let other = [43u8; 36];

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
            assert_eq!(xmss_pk.len(), 36);
            // Just outside the range, the key does not sign.
            let mut buffer = LpqBuffer::default();
            for outside in [3, 10] {
                assert_eq!(
                    lpq_xmss_secret_key_sign(
                        xmss_key,
                        message.as_ptr(),
                        message.len(),
                        outside,
                        &mut buffer
                    ),
                    ERROR
                );
            }
            assert_eq!(
                lpq_xmss_secret_key_sign(xmss_key, message.as_ptr(), message.len(), 5, &mut buffer),
                OK
            );
            let xmss_sig = take(buffer);
            assert_eq!(xmss_sig.len(), lean_pq::xmss::SIGNATURE_LEN);
            assert_eq!(
                lpq_xmss_verify(
                    xmss_pk.as_ptr(),
                    xmss_pk.len(),
                    message.as_ptr(),
                    message.len(),
                    xmss_sig.as_ptr(),
                    xmss_sig.len()
                ),
                OK
            );
            assert_eq!(
                lpq_xmss_verify(
                    xmss_pk.as_ptr(),
                    xmss_pk.len(),
                    other.as_ptr(),
                    other.len(),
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
                lpq_xmss_secret_key_sign(loaded, message.as_ptr(), message.len(), 5, &mut buffer),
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
                lpq_sphincs_secret_key_sign(
                    sphincs_key,
                    message.as_ptr(),
                    message.len(),
                    &mut buffer
                ),
                OK
            );
            let sphincs_sig = take(buffer);
            assert_eq!(sphincs_sig.len(), lean_pq::sphincs::SIGNATURE_LEN);
            assert_eq!(
                lpq_sphincs_verify(
                    sphincs_pk.as_ptr(),
                    sphincs_pk.len(),
                    message.as_ptr(),
                    message.len(),
                    sphincs_sig.as_ptr(),
                    sphincs_sig.len()
                ),
                OK
            );
            assert_eq!(
                lpq_sphincs_verify(
                    sphincs_pk.as_ptr(),
                    sphincs_pk.len(),
                    other.as_ptr(),
                    other.len(),
                    sphincs_sig.as_ptr(),
                    sphincs_sig.len()
                ),
                ERROR
            );
            lpq_sphincs_secret_key_destroy(sphincs_key);

            // Warming maps memory, which stays until the next aggregation.
            let before = resident();
            assert_eq!(lpq_warm_memory(WARM), OK);
            let warmed = resident();
            if let (Some(before), Some(warmed)) = (before, warmed) {
                assert!(
                    warmed >= before + WARM * 3 / 4,
                    "warming maps its memory: {before} -> {warmed} bytes resident"
                );
                std::thread::sleep(IDLE);
                let kept = resident().unwrap();
                assert!(
                    kept + WARM / 4 >= warmed,
                    "warmed memory stays: {warmed} -> {kept} bytes resident"
                );
            }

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
            assert_kept_then_released(warmed);

            // Decoding takes the claims the proof must prove, as 72-byte records.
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
        let message = [42u8; 36];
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
            lpq_xmss_secret_key_sign(key, message.as_ptr(), message.len(), u32::MAX, &mut buffer),
            OK
        );
        let signature = take(buffer);
        assert_eq!(
            lpq_xmss_verify(
                public_key.as_ptr(),
                public_key.len(),
                message.as_ptr(),
                message.len(),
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
            lpq_vrf_key_from_seed_pruned(seed.as_ptr(), 32, 5, 4, &mut key),
            ERROR
        );
        assert_eq!(
            lpq_vrf_key_from_seed_pruned(seed.as_ptr(), 32, 100, 199, &mut key),
            OK
        );

        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_vrf_key_root(key, &mut buffer), OK);
        let root = take(buffer);
        assert_eq!(root.len(), lean_pq::vrf::VALUE_LEN);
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
                [0; 36].as_ptr(),
                36,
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
                36,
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
            lpq_vrf_verify(root.as_ptr(), 36, 150, proof.as_ptr(), proof.len()),
            OK
        );
        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 36, 151, proof.as_ptr(), proof.len()),
            ERROR
        );
        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 36, 150, proof.as_ptr(), 36),
            ERROR
        );
    }
}

#[test]
fn native_abi_rejects_malformed_pointers_and_lengths() {
    let byte = 0x5au8;
    let dummy_ptr: *const u8 = &byte;
    let over_isize = (isize::MAX as usize) + 1;
    let valid_pk = [0u8; lean_pq::PUBLIC_KEY_LEN];
    let valid_msg = [0u8; lean_pq::MESSAGE_LEN];
    let valid_xmss_sig = [0u8; lean_pq::xmss::SIGNATURE_LEN];
    let valid_sphincs_sig = [0u8; lean_pq::sphincs::SIGNATURE_LEN];
    let valid_vrf_root = [0u8; lean_pq::vrf::VALUE_LEN];
    let valid_vrf_proof = [0u8; lean_pq::vrf::PROOF_LEN];

    unsafe {
        // 1. Lengths exceeding `isize::MAX` with a non-null pointer must return `LPQ_ERROR`,
        // never trigger a `slice::from_raw_parts` precondition panic (`LPQ_PANIC`) or UB.
        for bad_len in [over_isize, usize::MAX] {
            let mut xmss_key = ptr::null_mut();
            assert_eq!(
                lpq_xmss_secret_key_from_bytes(dummy_ptr, bad_len, &mut xmss_key),
                ERROR
            );
            assert!(xmss_key.is_null());
            assert_eq!(
                lpq_xmss_secret_key_from_seed_pruned(dummy_ptr, bad_len, 0, 0, &mut xmss_key),
                ERROR
            );
            assert!(xmss_key.is_null());
            assert_eq!(
                lpq_xmss_verify(
                    dummy_ptr,
                    bad_len,
                    valid_msg.as_ptr(),
                    valid_msg.len(),
                    valid_xmss_sig.as_ptr(),
                    valid_xmss_sig.len(),
                ),
                ERROR
            );
            assert_eq!(
                lpq_xmss_verify(
                    valid_pk.as_ptr(),
                    valid_pk.len(),
                    dummy_ptr,
                    bad_len,
                    valid_xmss_sig.as_ptr(),
                    valid_xmss_sig.len(),
                ),
                ERROR
            );
            assert_eq!(
                lpq_xmss_verify(
                    valid_pk.as_ptr(),
                    valid_pk.len(),
                    valid_msg.as_ptr(),
                    valid_msg.len(),
                    dummy_ptr,
                    bad_len,
                ),
                ERROR
            );

            let mut sphincs_key = ptr::null_mut();
            assert_eq!(
                lpq_sphincs_secret_key_from_seed(dummy_ptr, bad_len, &mut sphincs_key),
                ERROR
            );
            assert!(sphincs_key.is_null());
            assert_eq!(
                lpq_sphincs_secret_key_from_bytes(dummy_ptr, bad_len, &mut sphincs_key),
                ERROR
            );
            assert!(sphincs_key.is_null());
            assert_eq!(
                lpq_sphincs_verify(
                    dummy_ptr,
                    bad_len,
                    valid_msg.as_ptr(),
                    valid_msg.len(),
                    valid_sphincs_sig.as_ptr(),
                    valid_sphincs_sig.len(),
                ),
                ERROR
            );

            let mut vrf_key = ptr::null_mut();
            assert_eq!(
                lpq_vrf_key_from_seed(dummy_ptr, bad_len, &mut vrf_key),
                ERROR
            );
            assert!(vrf_key.is_null());
            assert_eq!(
                lpq_vrf_key_from_seed_pruned(dummy_ptr, bad_len, 0, 0, &mut vrf_key),
                ERROR
            );
            assert!(vrf_key.is_null());
            assert_eq!(
                lpq_vrf_verify(
                    dummy_ptr,
                    bad_len,
                    0,
                    valid_vrf_proof.as_ptr(),
                    valid_vrf_proof.len(),
                ),
                ERROR
            );
            assert_eq!(
                lpq_vrf_verify(
                    valid_vrf_root.as_ptr(),
                    valid_vrf_root.len(),
                    0,
                    dummy_ptr,
                    bad_len,
                ),
                ERROR
            );

            let mut aggregate = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_from_bytes(
                    dummy_ptr,
                    bad_len,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    &mut aggregate,
                ),
                ERROR
            );
            assert!(aggregate.is_null());
        }

        // 2. Record counts whose byte length stays within `usize::MAX` but exceeds `isize::MAX`.
        let xmss_record_len =
            lean_pq::PUBLIC_KEY_LEN + lean_pq::MESSAGE_LEN + lean_pq::xmss::SIGNATURE_LEN;
        let sphincs_record_len =
            lean_pq::PUBLIC_KEY_LEN + lean_pq::MESSAGE_LEN + lean_pq::sphincs::SIGNATURE_LEN;
        let claim_record_len = lean_pq::PUBLIC_KEY_LEN + lean_pq::MESSAGE_LEN;
        let mut aggregate = ptr::null_mut();
        assert_eq!(
            lpq_aggregate_create(
                ptr::null(),
                0,
                dummy_ptr,
                (isize::MAX as usize / xmss_record_len) + 1,
                ptr::null(),
                0,
                &mut aggregate,
            ),
            ERROR
        );
        assert_eq!(
            lpq_aggregate_create(
                ptr::null(),
                0,
                ptr::null(),
                0,
                dummy_ptr,
                (isize::MAX as usize / sphincs_record_len) + 1,
                &mut aggregate,
            ),
            ERROR
        );
        assert_eq!(
            lpq_aggregate_from_bytes(
                ptr::null(),
                0,
                dummy_ptr,
                (isize::MAX as usize / claim_record_len) + 1,
                ptr::null(),
                0,
                &mut aggregate,
            ),
            ERROR
        );
        assert_eq!(
            lpq_aggregate_create_only(
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null(),
                0,
                dummy_ptr,
                (isize::MAX as usize / claim_record_len) + 1,
                &mut aggregate,
            ),
            ERROR
        );
        assert!(aggregate.is_null());

        // 3. `child_count > MAX_CHILDREN` (including `isize::MAX` overflow) must reject before
        // forming a slice over `children`.
        let null_child: *mut AggregateHandle = ptr::null_mut();
        let child_overflow =
            (isize::MAX as usize / std::mem::size_of::<*mut AggregateHandle>()) + 1;
        for bad_children in [lean_pq::MAX_CHILDREN + 1, child_overflow, usize::MAX] {
            assert_eq!(
                lpq_aggregate_create(
                    &null_child,
                    bad_children,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    &mut aggregate,
                ),
                ERROR
            );
            assert_eq!(
                lpq_aggregate_create_only(
                    &null_child,
                    bad_children,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    &mut aggregate,
                ),
                ERROR
            );
            assert!(aggregate.is_null());
        }
        // An unaligned non-null `children` pointer must reject before forming a pointer slice.
        let unaligned_children = ([0u8; 16].as_ptr().add(1)) as *const *mut AggregateHandle;
        assert_eq!(
            lpq_aggregate_create(
                unaligned_children,
                1,
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut aggregate,
            ),
            ERROR
        );
        assert!(aggregate.is_null());

        // 4. Null handles, null output slots, and null non-zero buffers return `LPQ_ERROR`.
        let mut buf = LpqBuffer::default();
        assert_eq!(
            lpq_xmss_secret_key_to_bytes(ptr::null_mut(), &mut buf),
            ERROR
        );
        assert_eq!(
            lpq_xmss_secret_key_public_key(ptr::null_mut(), &mut buf),
            ERROR
        );
        assert_eq!(
            lpq_xmss_secret_key_sign(
                ptr::null_mut(),
                valid_msg.as_ptr(),
                valid_msg.len(),
                0,
                &mut buf,
            ),
            ERROR
        );
        assert_eq!(
            lpq_xmss_secret_key_sign(
                ptr::null_mut(),
                valid_msg.as_ptr(),
                valid_msg.len(),
                0,
                ptr::null_mut(),
            ),
            ERROR
        );
        assert_eq!(lpq_sphincs_secret_key_generate(ptr::null_mut()), ERROR);
        assert_eq!(
            lpq_sphincs_secret_key_sign(
                ptr::null_mut(),
                valid_msg.as_ptr(),
                valid_msg.len(),
                ptr::null_mut(),
            ),
            ERROR
        );
        assert_eq!(
            lpq_vrf_key_from_seed(valid_pk.as_ptr(), 32, ptr::null_mut()),
            ERROR
        );
        assert_eq!(
            lpq_vrf_key_proof(ptr::null_mut(), 0, ptr::null_mut()),
            ERROR
        );
        assert_eq!(
            lpq_aggregate_create(
                ptr::null(),
                1,
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut aggregate
            ),
            ERROR
        );
        assert_eq!(
            lpq_aggregate_from_bytes(
                ptr::null(),
                1,
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut aggregate
            ),
            ERROR
        );
        assert_eq!(
            lpq_aggregate_from_bytes(
                valid_pk.as_ptr(),
                valid_pk.len(),
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut aggregate,
            ),
            ERROR
        );
        assert!(aggregate.is_null());

        // 5. Null output buffer on signing fails before running signing work.
        let mut xmss_key = ptr::null_mut();
        assert_eq!(
            lpq_xmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 0, 0, &mut xmss_key),
            OK
        );
        assert_eq!(
            lpq_xmss_secret_key_sign(
                xmss_key,
                valid_msg.as_ptr(),
                valid_msg.len(),
                0,
                ptr::null_mut(),
            ),
            ERROR
        );
        let mut first = 0u32;
        assert_eq!(
            lpq_xmss_secret_key_leaf_indices(xmss_key, &mut first, ptr::null_mut()),
            ERROR
        );
        assert_eq!(
            lpq_xmss_secret_key_leaf_indices(xmss_key, ptr::null_mut(), &mut first),
            ERROR
        );
        lpq_xmss_secret_key_destroy(xmss_key);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn lpq_sphincs_verify_respects_guard_pages_on_all_three_inputs() {
    use std::ffi::c_void;

    const PROT_NONE: i32 = 0;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 0x02;
    const MAP_ANONYMOUS: i32 = 0x20;
    const SC_PAGESIZE: i32 = 30;

    extern "C" {
        fn mmap(
            addr: *mut c_void,
            length: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            offset: isize,
        ) -> *mut c_void;
        fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;
        fn munmap(addr: *mut c_void, length: usize) -> i32;
        fn sysconf(name: i32) -> isize;
    }

    struct GuardedBuf {
        base: *mut u8,
        total: usize,
        ptr: *const u8,
    }

    impl GuardedBuf {
        unsafe fn new(data: &[u8], flush_right: bool) -> Self {
            let page = usize::try_from(sysconf(SC_PAGESIZE)).expect("positive page size");
            let data_pages = data.len().div_ceil(page).max(1);
            let total = (data_pages + 2) * page;
            let raw = mmap(
                ptr::null_mut(),
                total,
                PROT_NONE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            );
            assert_ne!(raw, usize::MAX as *mut c_void, "mmap failed");
            let base = raw.cast::<u8>();
            let usable = base.add(page);
            let usable_len = data_pages * page;
            assert_eq!(
                mprotect(usable.cast(), usable_len, PROT_READ | PROT_WRITE),
                0,
                "mprotect RW failed"
            );
            let offset = if flush_right {
                usable_len - data.len()
            } else {
                0
            };
            let dst = usable.add(offset);
            ptr::copy_nonoverlapping(data.as_ptr(), dst, data.len());
            assert_eq!(
                mprotect(usable.cast(), usable_len, PROT_READ),
                0,
                "mprotect RO failed"
            );
            Self {
                base,
                total,
                ptr: dst,
            }
        }
    }

    impl Drop for GuardedBuf {
        fn drop(&mut self) {
            // SAFETY: `GuardedBuf::new` mapped `total` bytes at `base` with `mmap`, nothing else
            // unmaps them, and no pointer into the mapping outlives `self`.
            unsafe {
                let _ = munmap(self.base.cast(), self.total);
            }
        }
    }

    // SAFETY: each `GuardedBuf::new` copies `data` into a fresh mapping it checked succeeded, and
    // keeps the copy within the mapping's read-write pages. The FFI calls get pointers to live
    // local arrays or to `GuardedBuf` copies of their stated lengths, which stay mapped and
    // unchanged until the guards drop at the end of each iteration; `take` gets buffers the
    // library filled, and the key is destroyed once.
    unsafe {
        let message = [0x42u8; 36];
        let mut bad_message = message;
        bad_message[35] ^= 1;

        let mut key = ptr::null_mut();
        assert_eq!(
            lpq_sphincs_secret_key_from_seed([0x19; 32].as_ptr(), 32, &mut key),
            OK
        );
        let mut buf = LpqBuffer::default();
        assert_eq!(lpq_sphincs_secret_key_public_key(key, &mut buf), OK);
        let pk = take(buf);
        let mut buf = LpqBuffer::default();
        assert_eq!(
            lpq_sphincs_secret_key_sign(key, message.as_ptr(), message.len(), &mut buf),
            OK
        );
        let sig = take(buf);
        lpq_sphincs_secret_key_destroy(key);

        // Test both flush-left (immediately after a PROT_NONE page) and flush-right
        // (ending immediately before a PROT_NONE page; also unaligned for 5646-byte sig).
        for flush_right in [false, true] {
            let g_pk = GuardedBuf::new(&pk, flush_right);
            let g_msg = GuardedBuf::new(&message, flush_right);
            let g_bad = GuardedBuf::new(&bad_message, flush_right);
            let g_sig = GuardedBuf::new(&sig, flush_right);

            assert_eq!(
                lpq_sphincs_verify(
                    g_pk.ptr,
                    pk.len(),
                    g_msg.ptr,
                    message.len(),
                    g_sig.ptr,
                    sig.len()
                ),
                OK
            );
            assert_eq!(
                lpq_sphincs_verify(
                    g_pk.ptr,
                    pk.len(),
                    g_bad.ptr,
                    bad_message.len(),
                    g_sig.ptr,
                    sig.len()
                ),
                ERROR
            );
        }
    }
}
