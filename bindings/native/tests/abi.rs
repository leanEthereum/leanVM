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

/// A leanXMSS public key and its signature of `message` at `leaf`, from a key over that leaf alone.
unsafe fn xmss_key_and_signature(seed: u8, leaf: u32, message: &[u8; 40]) -> (Vec<u8>, Vec<u8>) {
    let mut key = ptr::null_mut();
    assert_eq!(
        lpq_xmss_secret_key_from_seed_pruned([seed; 32].as_ptr(), 32, leaf, leaf, &mut key),
        OK
    );
    let mut buf = LpqBuffer::default();
    assert_eq!(lpq_xmss_secret_key_public_key(key, &mut buf), OK);
    let pk = take(buf);
    let mut buf = LpqBuffer::default();
    assert_eq!(
        lpq_xmss_secret_key_sign(key, message.as_ptr(), message.len(), leaf, &mut buf),
        OK
    );
    let sig = take(buf);
    assert_eq!(sig[..4], leaf.to_be_bytes());
    lpq_xmss_secret_key_destroy(key);
    (pk, sig)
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
            lpq_abi_4();
            let message = [42u8; 40];
            let other = [43u8; 40];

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
            assert_eq!(xmss_pk.len(), 40);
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
            // The signature verifies at its leaf index only, which its first bytes hold.
            let mut moved = xmss_sig.clone();
            moved[..4].copy_from_slice(&6u32.to_be_bytes());
            for (signed, signature, expected) in [
                (&message, &xmss_sig, OK),
                (&other, &xmss_sig, ERROR),
                (&message, &moved, ERROR),
            ] {
                assert_eq!(
                    lpq_xmss_verify(
                        xmss_pk.as_ptr(),
                        xmss_pk.len(),
                        signed.as_ptr(),
                        signed.len(),
                        signature.as_ptr(),
                        signature.len()
                    ),
                    expected
                );
            }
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

            // And from its cache in a file, after 2 other bytes.
            let path = std::env::temp_dir().join(format!("lean_pq_native_{}", std::process::id()));
            std::fs::write(&path, [&[0; 2][..], &cache].concat()).unwrap();
            let path = path.to_str().unwrap().as_bytes();
            let from_file =
                |path: &[u8], offset, next: *const u32, out: &mut *mut XmssSecretKeyHandle| {
                    lpq_xmss_secret_key_from_cache_file(
                        [7; 32].as_ptr(),
                        32,
                        xmss_pk.as_ptr(),
                        xmss_pk.len(),
                        path.as_ptr(),
                        path.len(),
                        offset,
                        next,
                        out,
                    )
                };
            // Loaded with no next leaf, or prepared for leaf 5 by loading it so, or later: the key
            // signs as the key.
            let next = 5u32;
            for (next, prepare) in [
                (ptr::null(), false),
                (&raw const next, false),
                (ptr::null(), true),
            ] {
                let mut loaded = ptr::null_mut();
                assert_eq!(from_file(path, 2, next, &mut loaded), OK);
                if prepare {
                    assert_eq!(lpq_xmss_secret_key_prepare(loaded, 5), OK);
                }
                let mut buffer = LpqBuffer::default();
                assert_eq!(
                    lpq_xmss_secret_key_sign(
                        loaded,
                        message.as_ptr(),
                        message.len(),
                        5,
                        &mut buffer
                    ),
                    OK
                );
                assert_eq!(take(buffer), xmss_sig);
                // Preparing outside the range fails, as signing there does.
                assert_eq!(lpq_xmss_secret_key_prepare(loaded, 1 << 20), ERROR);
                assert_eq!(lpq_xmss_secret_key_prepare(ptr::null_mut(), 5), ERROR);
                lpq_xmss_secret_key_destroy(loaded);
            }
            // At another offset, through a path that is not UTF-8, or for a next leaf outside the
            // range, it is refused.
            let outside = 1u32 << 20;
            for (path, offset, next) in [
                (path, 1, ptr::null()),
                (&[0xff][..], 2, ptr::null()),
                (path, 2, &raw const outside),
            ] {
                let mut rejected = ptr::null_mut();
                assert_eq!(from_file(path, offset, next, &mut rejected), ERROR);
                assert!(rejected.is_null());
            }
            std::fs::remove_file(std::str::from_utf8(path).unwrap()).unwrap();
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

            // Decoding takes the claims the proof must prove, as 80-byte records.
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
        // A key over the top two leaf indices reports both.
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
        lpq_xmss_secret_key_destroy(key);

        let message = [42u8; 40];
        let (public_key, signature) = xmss_key_and_signature(7, u32::MAX, &message);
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
    }
}

// The known answer's leaf index needs four bytes and has bit 31 set: it must survive the signature's bytes. The
// thread has 64 KiB of stack: aggregation proves on a thread of its own.
#[test]
fn native_abi_aggregates_a_leaf_index_of_four_bytes() {
    const LEAF: u32 = 0xA5C3_7E19;
    std::thread::Builder::new()
        .name("native-abi-leaf-test".to_owned())
        .stack_size(64 * 1024)
        .spawn(|| unsafe {
            assert_eq!(lpq_setup(0), OK);
            let message = [42u8; 40];
            let (public_key, signature) = xmss_key_and_signature(7, LEAF, &message);
            let record = [&public_key[..], &message, &signature].concat();
            let mut aggregate = ptr::null_mut();
            assert_eq!(
                lpq_aggregate_create(
                    ptr::null(),
                    0,
                    record.as_ptr(),
                    1,
                    ptr::null(),
                    0,
                    &mut aggregate
                ),
                OK
            );
            lpq_aggregate_destroy(aggregate);

            // One off, the signature does not verify and aggregation refuses it.
            let mut refused = ptr::null_mut();
            let mut off_by_one = record;
            let at = public_key.len() + message.len();
            off_by_one[at..at + 4].copy_from_slice(&(LEAF + 1).to_be_bytes());
            assert_eq!(
                lpq_aggregate_create(
                    ptr::null(),
                    0,
                    off_by_one.as_ptr(),
                    1,
                    ptr::null(),
                    0,
                    &mut refused
                ),
                ERROR
            );
            assert!(refused.is_null());
        })
        .expect("test thread starts")
        .join()
        .expect("test thread completes");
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
                [0; 40].as_ptr(),
                40,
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
                40,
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
            lpq_vrf_verify(root.as_ptr(), 40, 150, proof.as_ptr(), proof.len()),
            OK
        );
        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 40, 151, proof.as_ptr(), proof.len()),
            ERROR
        );
        assert_eq!(
            lpq_vrf_verify(root.as_ptr(), 40, 150, proof.as_ptr(), 40),
            ERROR
        );
    }
}

/// Asserts that a call returned `LPQ_ERROR` with the error message `expected`.
unsafe fn assert_error(code: i32, expected: &str) {
    let mut error = LpqBuffer::default();
    assert_eq!(lpq_last_error(&mut error), OK);
    let message = String::from_utf8(take(error)).expect("the error is UTF-8");
    assert_eq!((code, message.as_str()), (ERROR, expected));
}

#[test]
fn native_abi_rejects_malformed_pointers_and_lengths() {
    // One readable byte: every length below exceeds it, so each call must fail before it reads.
    let one: *const u8 = &0u8;
    let null: *const u8 = ptr::null();
    let root = [0u8; lean_pq::vrf::VALUE_LEN];
    // A leanXMSS record: key, message, signature.
    let record = lean_pq::PUBLIC_KEY_LEN + lean_pq::MESSAGE_LEN + lean_pq::xmss::SIGNATURE_LEN;
    unsafe {
        let mut key = ptr::null_mut();
        let mut aggregate = ptr::null_mut();

        // A byte length above `isize::MAX`, given directly or as a record count.
        for len in [isize::MAX as usize + 1, usize::MAX] {
            let code = lpq_xmss_secret_key_from_bytes(one, len, &mut key);
            assert_error(code, "secret key length overflow");
        }
        // A count whose byte length wraps `usize`: only a checked product refuses it.
        for count in [usize::MAX, 1 << 61] {
            let code = lpq_aggregate_create(ptr::null(), 0, one, count, null, 0, &mut aggregate);
            assert_error(code, "leanXMSS records length overflow");
        }
        let code = lpq_aggregate_create(ptr::null(), 0, null, 0, one, 1 << 62, &mut aggregate);
        assert_error(code, "leanSPHINCS records length overflow");
        let code = lpq_aggregate_create_only(
            ptr::null(),
            0,
            null,
            0,
            null,
            0,
            one,
            1 << 60,
            null,
            0,
            &mut aggregate,
        );
        assert_error(code, "leanXMSS claims length overflow");
        for count in [isize::MAX as usize / record + 1, usize::MAX / record] {
            let code = lpq_aggregate_create(ptr::null(), 0, one, count, null, 0, &mut aggregate);
            assert_error(code, "leanXMSS records length overflow");
        }

        // A fixed-length input: a wrong length fails first, even with a null pointer.
        for (data, len) in [(one, usize::MAX), (null, 31), (null, 32)] {
            let expected = match len {
                32 => "seed must not be null when its length is non-zero".to_owned(),
                _ => format!("seed must be exactly 32 bytes, got {len}"),
            };
            assert_error(
                lpq_sphincs_secret_key_from_seed(data, len, &mut ptr::null_mut()),
                &expected,
            );
        }
        let n = lean_pq::vrf::PROOF_LEN;
        for (data, len) in [(one, usize::MAX), (null, n - 1), (null, n)] {
            let expected = match len == n {
                true => "proof must not be null when its length is non-zero".to_owned(),
                false => format!("proof must be exactly {n} bytes, got {len}"),
            };
            assert_error(
                lpq_vrf_verify(root.as_ptr(), root.len(), 0, data, len),
                &expected,
            );
        }

        // Children: a count above `MAX_CHILDREN` fails before any handle is read.
        let max = lean_pq::MAX_CHILDREN;
        assert_eq!(max, 32, "LPQ_MAX_CHILDREN in the header");
        let nulls = [ptr::null_mut::<AggregateHandle>(); lean_pq::MAX_CHILDREN + 1];
        for count in [max + 1, usize::MAX] {
            let code =
                lpq_aggregate_create(nulls.as_ptr(), count, null, 0, null, 0, &mut aggregate);
            assert_error(
                code,
                &lean_pq::Error::TooManyChildren { count, max }.to_string(),
            );
        }
        // The handles are read unaligned: these zeroed words hold two null handles.
        let words = [0usize; 3];
        let unaligned = words.as_ptr().cast::<u8>().add(1).cast();
        let code = lpq_aggregate_create(unaligned, 2, null, 0, null, 0, &mut aggregate);
        assert_error(code, "aggregate handle must not be null");
    }
}

#[test]
fn native_abi_verify_names_the_first_malformed_input() {
    type Verify = unsafe extern "C" fn(*const u8, usize, *const u8, usize, *const u8, usize) -> i32;
    // One readable byte: a call with it and a wrong length must fail before it reads.
    let one: *const u8 = &0u8;
    let null: *const u8 = ptr::null();
    let key = [0u8; lean_pq::PUBLIC_KEY_LEN];
    let message = [0u8; lean_pq::MESSAGE_LEN];
    let length = |encoding, expected, actual| {
        lean_pq::Error::InvalidLength {
            encoding,
            expected,
            actual,
        }
        .to_string()
    };
    let schemes: [(Verify, lean_pq::Encoding, lean_pq::Encoding, usize); 2] = [
        (
            lpq_xmss_verify,
            lean_pq::Encoding::XmssPublicKey,
            lean_pq::Encoding::XmssSignature,
            lean_pq::xmss::SIGNATURE_LEN,
        ),
        (
            lpq_sphincs_verify,
            lean_pq::Encoding::SphincsPublicKey,
            lean_pq::Encoding::SphincsSignature,
            lean_pq::sphincs::SIGNATURE_LEN,
        ),
    ];
    // SAFETY: each call fails on a length or a null pointer before it reads an input: the
    // inputs before the malformed one are live arrays of their stated lengths, and the inputs
    // after it are not reached.
    unsafe {
        for (verify, pk_encoding, sig_encoding, sig_len) in schemes {
            // An empty input, then a null one, then a readable one of a wrong length. A zero
            // length is reported before a null pointer, and a null pointer before any other wrong
            // length.
            for (data, len, is_null) in [
                (null, 0, false),
                (one, 0, false),
                (null, 35, true),
                (null, usize::MAX, true),
                (one, 35, false),
                (one, usize::MAX, false),
            ] {
                let expected = match is_null {
                    true => "public key must not be null when its length is non-zero".to_owned(),
                    false => length(pk_encoding, key.len(), len),
                };
                assert_error(verify(data, len, null, 0, null, 0), &expected);

                let expected = match is_null {
                    true => "message must not be null when its length is non-zero".to_owned(),
                    false => format!("message must be exactly {} bytes, got {len}", message.len()),
                };
                assert_error(
                    verify(key.as_ptr(), key.len(), data, len, null, 0),
                    &expected,
                );

                let expected = match is_null {
                    true => "signature must not be null when its length is non-zero".to_owned(),
                    false => length(sig_encoding, sig_len, len),
                };
                let code = verify(
                    key.as_ptr(),
                    key.len(),
                    message.as_ptr(),
                    message.len(),
                    data,
                    len,
                );
                assert_error(code, &expected);
            }
            // A null input of the right length.
            assert_error(
                verify(null, key.len(), null, 0, null, 0),
                "public key must not be null when its length is non-zero",
            );
            assert_error(
                verify(key.as_ptr(), key.len(), null, message.len(), null, 0),
                "message must not be null when its length is non-zero",
            );
            let code = verify(
                key.as_ptr(),
                key.len(),
                message.as_ptr(),
                message.len(),
                null,
                sig_len,
            );
            assert_error(
                code,
                "signature must not be null when its length is non-zero",
            );
        }
    }
}

#[cfg(target_os = "linux")]
mod guard {
    use super::*;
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

    pub struct GuardedBuf {
        base: *mut u8,
        total: usize,
        pub ptr: *const u8,
    }

    impl GuardedBuf {
        pub unsafe fn new(data: &[u8], flush_right: bool) -> Self {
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
}

#[cfg(target_os = "linux")]
#[test]
fn lpq_sphincs_verify_respects_guard_pages_on_all_three_inputs() {
    use guard::GuardedBuf;

    // SAFETY: each `GuardedBuf::new` copies `data` into a fresh mapping it checked succeeded, and
    // keeps the copy within the mapping's read-write pages. The FFI calls get pointers to live
    // local arrays or to `GuardedBuf` copies of their stated lengths, which stay mapped and
    // unchanged until the guards drop at the end of each iteration; `take` gets buffers the
    // library filled, and the key is destroyed once.
    unsafe {
        let message = [0x42u8; 40];
        let mut bad_message = message;
        bad_message[39] ^= 1;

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
        // (ending immediately before a PROT_NONE page, so the signature is unaligned too).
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

#[cfg(target_os = "linux")]
#[test]
fn lpq_xmss_verify_respects_guard_pages_on_all_three_inputs() {
    use guard::GuardedBuf;

    // SAFETY: as in the leanSPHINCS test above: the FFI calls get pointers to live arrays or to
    // `GuardedBuf` copies of their stated lengths, which stay mapped until the guards drop.
    unsafe {
        let message = [0x42u8; 40];
        let mut bad_message = message;
        bad_message[39] ^= 1;
        let (pk, sig) = xmss_key_and_signature(0x19, 0xA5C3_7E19, &message);
        let mut bad_leaf = sig.clone();
        bad_leaf[0] ^= 1;

        for flush_right in [false, true] {
            let g_pk = GuardedBuf::new(&pk, flush_right);
            let g_msg = GuardedBuf::new(&message, flush_right);
            let g_bad = GuardedBuf::new(&bad_message, flush_right);
            let g_sig = GuardedBuf::new(&sig, flush_right);
            let g_bad_leaf = GuardedBuf::new(&bad_leaf, flush_right);

            let verify =
                |m: *const u8, s: *const u8| lpq_xmss_verify(g_pk.ptr, 40, m, 40, s, sig.len());
            assert_eq!(verify(g_msg.ptr, g_sig.ptr), OK);
            assert_eq!(verify(g_bad.ptr, g_sig.ptr), ERROR);
            assert_eq!(verify(g_msg.ptr, g_bad_leaf.ptr), ERROR);
            // A wrong length is refused before any byte is read.
            for (pk_len, msg_len, sig_len) in [
                (41, 40, sig.len()),
                (40, 41, sig.len()),
                (40, 40, sig.len() + 1),
                (40, 40, sig.len() - 1),
                (usize::MAX, 40, sig.len()),
                (40, 40, usize::MAX),
            ] {
                assert_eq!(
                    lpq_xmss_verify(g_pk.ptr, pk_len, g_msg.ptr, msg_len, g_sig.ptr, sig_len),
                    ERROR
                );
            }
        }
    }
}

#[test]
fn lpq_xmss_verify_accepts_unaligned_buffers() {
    // SAFETY: each pointer is into a live buffer with at least the stated length after the offset.
    unsafe {
        let message = [0x42u8; 40];
        let (pk, sig) = xmss_key_and_signature(0x23, 0x8000_0001, &message);
        for offset in 0..16 {
            let mut pk_buf = vec![0xa5u8; pk.len() + 16];
            let mut msg_buf = vec![0x5au8; message.len() + 16];
            let mut sig_buf = vec![0x3cu8; sig.len() + 16];
            pk_buf[offset..offset + pk.len()].copy_from_slice(&pk);
            msg_buf[offset..offset + message.len()].copy_from_slice(&message);
            sig_buf[offset..offset + sig.len()].copy_from_slice(&sig);
            let verify = |sig_buf: &[u8]| {
                lpq_xmss_verify(
                    pk_buf[offset..].as_ptr(),
                    pk.len(),
                    msg_buf[offset..].as_ptr(),
                    message.len(),
                    sig_buf[offset..].as_ptr(),
                    sig.len(),
                )
            };
            assert_eq!(verify(&sig_buf), OK);
            sig_buf[offset + 100] ^= 1;
            assert_eq!(verify(&sig_buf), ERROR);
        }
    }
}

#[test]
fn lpq_xmss_verify_is_safe_on_many_threads() {
    // SAFETY: the buffers are shared read-only and outlive the scope.
    unsafe {
        let message = [0x42u8; 40];
        let (pk, sig) = xmss_key_and_signature(0x31, 7, &message);
        let verify = |message: &[u8; 40]| {
            lpq_xmss_verify(
                pk.as_ptr(),
                40,
                message.as_ptr(),
                40,
                sig.as_ptr(),
                sig.len(),
            )
        };
        std::thread::scope(|scope| {
            for thread in 0..32usize {
                scope.spawn(move || {
                    for iteration in 0..64usize {
                        let mut bad_message = message;
                        bad_message[(thread + iteration) % 40] ^= 1;
                        assert_eq!(verify(&message), OK);
                        assert_eq!(verify(&bad_message), ERROR);
                    }
                });
            }
        });
    }
}
