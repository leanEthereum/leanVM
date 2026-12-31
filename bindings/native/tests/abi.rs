use lean_pq_native::*;
use std::ptr;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

const OK: i32 = 0;
const ERROR: i32 = 1;

/// The `log_inv_rate` of most proofs here.
const LOG_INV_RATE: u32 = 2;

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

/// Held by a test while it uses the prover: the end of a prover call in another test would release
/// the memory whose stay a test watches.
static PROVER: Mutex<()> = Mutex::new(());

fn prover() -> MutexGuard<'static, ()> {
    PROVER.lock().unwrap_or_else(PoisonError::into_inner)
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

/// `crates/lean_xmss`'s known answer: a public key, the message `7i + 3` and its signature at leaf index
/// `0xA5C37E19`, too high for a test's pruned key.
fn xmss_known_answer() -> (Vec<u8>, [u8; 40], Vec<u8>) {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../crates/lean_xmss/tests/lean_xmss/known_answer.hex"
    );
    let text = std::fs::read_to_string(path).unwrap();
    let mut lines = text.split_whitespace().map(|hex| {
        (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect::<Vec<u8>>()
    });
    let (public_key, signature) = (lines.next().unwrap(), lines.next().unwrap());
    (
        public_key,
        std::array::from_fn(|i| (7 * i + 3) as u8),
        signature,
    )
}

/// A leanXMSS public key and its signature of `message` at `leaf` (below 8), from a key pruned at 3.
unsafe fn xmss_key_and_signature(seed: u8, leaf: u32, message: &[u8; 40]) -> (Vec<u8>, Vec<u8>) {
    let mut key = ptr::null_mut();
    assert_eq!(
        lpq_xmss_secret_key_from_seed_pruned([seed; 32].as_ptr(), 32, 3, &mut key),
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
    let _prover = prover();
    std::thread::Builder::new()
        .name("native-abi-test".to_owned())
        .stack_size(32 * 1024 * 1024)
        .spawn(|| unsafe {
            assert_eq!(lpq_setup(0), OK);
            lpq_set_low_memory(0);
            assert_eq!(lpq_protocol_version(), lean_pq::PROTOCOL_VERSION);
            lpq_abi_9();
            let message = [42u8; 40];
            let other = [43u8; 40];

            // leanXMSS: a key pruned at 3 has the leaf indices 0..=7. b = 33 fails.
            let mut xmss_key = ptr::null_mut();
            assert_eq!(
                lpq_xmss_secret_key_from_bytes([7; 32].as_ptr(), 31, &mut xmss_key),
                ERROR
            );
            assert_eq!(
                lpq_xmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 33, &mut xmss_key),
                ERROR
            );
            assert!(xmss_key.is_null());
            assert_eq!(
                lpq_xmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 3, &mut xmss_key),
                OK
            );
            let (mut first, mut last) = (0, 0);
            assert_eq!(
                lpq_xmss_secret_key_leaf_indices(xmss_key, &mut first, &mut last),
                OK
            );
            assert_eq!((first, last), (0, 7));
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_xmss_secret_key_to_bytes(xmss_key, &mut buffer), OK);
            assert_eq!(take(buffer), [7; 32]);
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_xmss_secret_key_public_key(xmss_key, &mut buffer), OK);
            let xmss_pk = take(buffer);
            assert_eq!(xmss_pk.len(), 40);
            // It signs at no leaf from 8 on.
            let mut buffer = LpqBuffer::default();
            for outside in [8, u32::MAX] {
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
                    ptr::null(),
                    0,
                    ptr::null_mut(),
                    LOG_INV_RATE,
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
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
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
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    ptr::null_mut(),
                    ptr::null(),
                    0,
                    LOG_INV_RATE,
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
                    ptr::null(),
                    0,
                    ptr::null(),
                    0,
                    ptr::null_mut(),
                    ptr::null(),
                    0,
                    LOG_INV_RATE,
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
                    ptr::null(),
                    0,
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

/// Children forked while a thread runs the first verification of a process verify the same proof, or
/// fail with an error. None waits for a thread that only the parent has.
#[cfg(unix)]
#[test]
fn a_child_forked_during_the_first_verification_returns() {
    // The first verification builds what every later one reads: it runs in a process of its own.
    const PROOF: &str = "LEAN_PQ_TEST_FORK_PROOF";
    const TEST: &str = "a_child_forked_during_the_first_verification_returns";
    /// Seconds after which the kernel kills a child: far more than a first verification takes.
    const LIMIT: u32 = 30;

    extern "C" {
        fn fork() -> i32;
        fn alarm(seconds: u32) -> u32;
        fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
        fn _exit(code: i32) -> !;
    }

    // SAFETY: `bytes` is an 80-byte claim and a proof, and the result is destroyed once.
    unsafe fn verify(bytes: &[u8]) -> i32 {
        let (claim, proof) = bytes.split_at(80);
        let mut aggregate = ptr::null_mut();
        let code = lpq_aggregate_from_bytes(
            proof.as_ptr(),
            proof.len(),
            claim.as_ptr(),
            1,
            ptr::null(),
            0,
            ptr::null(),
            0,
            ptr::null(),
            0,
            &mut aggregate,
        );
        lpq_aggregate_destroy(aggregate);
        code
    }

    if let Some(path) = std::env::var_os(PROOF) {
        let bytes = std::fs::read(path).unwrap();
        let mut children = Vec::new();
        std::thread::scope(|scope| {
            let first = scope.spawn(|| unsafe { verify(&bytes) });
            while !first.is_finished() {
                // SAFETY: the child calls the library, which states what it does after a fork, and
                // leaves without returning into the test harness.
                let child = unsafe { fork() };
                if child == 0 {
                    unsafe {
                        alarm(LIMIT);
                        _exit(verify(&bytes));
                    }
                }
                assert!(child > 0, "fork failed");
                children.push(child);
                std::thread::sleep(Duration::from_millis(10));
            }
            assert_eq!(first.join().unwrap(), OK);
        });
        for (at, &child) in children.iter().enumerate() {
            let mut status = 0;
            // SAFETY: `child` is an unreaped child of this process.
            assert_eq!(unsafe { waitpid(child, &mut status, 0) }, child);
            // An exit with `OK` or `ERROR` is status `code << 8`. A signal is in the low bits.
            assert!(
                status == OK << 8 || status == ERROR << 8,
                "child {at} of {} did not return: status {status}",
                children.len()
            );
        }
        return;
    }

    let _prover = prover();
    let bytes = unsafe {
        let message = [0x42; 40];
        let (public_key, signature) = xmss_key_and_signature(9, 1, &message);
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
                ptr::null(),
                0,
                ptr::null_mut(),
                LOG_INV_RATE,
                &mut aggregate
            ),
            OK
        );
        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_aggregate_to_bytes(aggregate, &mut buffer), OK);
        lpq_aggregate_destroy(aggregate);
        [&record[..80], &take(buffer)].concat()
    };
    let path = std::env::temp_dir().join(format!("lean-pq-fork-{}", std::process::id()));
    std::fs::write(&path, bytes).unwrap();
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", TEST, "--nocapture"])
        .env(PROOF, &path)
        .status()
        .unwrap();
    std::fs::remove_file(&path).unwrap();
    assert!(status.success());
}

// The known answer's leaf index needs four bytes and has bit 31 set: it must survive the signature's bytes. The
// thread has 64 KiB of stack: aggregation proves on a thread of its own.
#[test]
fn native_abi_aggregates_a_leaf_index_of_four_bytes() {
    let _prover = prover();
    const LEAF: u32 = 0xA5C3_7E19;
    std::thread::Builder::new()
        .name("native-abi-leaf-test".to_owned())
        .stack_size(64 * 1024)
        .spawn(|| unsafe {
            assert_eq!(lpq_setup(0), OK);
            let (public_key, message, signature) = xmss_known_answer();
            assert_eq!(signature[..4], LEAF.to_be_bytes());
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
                    ptr::null(),
                    0,
                    ptr::null_mut(),
                    LOG_INV_RATE,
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
                    ptr::null(),
                    0,
                    ptr::null_mut(),
                    LOG_INV_RATE,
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

// An aggregation over blobs carries their commitment, which decoding checks.
#[test]
fn native_abi_aggregates_blobs() {
    let _prover = prover();
    unsafe {
        let (null, len) = (ptr::null(), lean_pq::da::BLOB_LEN);
        let mut matrix = ptr::null_mut();
        for count in [0, lean_pq::da::MAX_BLOBS + 1] {
            let code = lpq_blob_matrix_create(null, count, &mut matrix);
            assert_error(code, &lean_pq::Error::BlobCount { count }.to_string());
        }
        let blob = vec![7u8; len];
        assert_eq!(lpq_blob_matrix_create(blob.as_ptr(), 1, &mut matrix), OK);
        let mut commitment = LpqBuffer::default();
        assert_eq!(lpq_blob_matrix_commitment(matrix, &mut commitment), OK);
        let commitment = take(commitment);
        assert_eq!(commitment.len(), lean_pq::da::COMMITMENT_LEN);

        let mut aggregate = ptr::null_mut();
        let code = lpq_aggregate_create(
            ptr::null(),
            0,
            null,
            0,
            null,
            0,
            null,
            0,
            matrix,
            LOG_INV_RATE,
            &mut aggregate,
        );
        assert_eq!(code, OK);
        lpq_blob_matrix_destroy(matrix);
        let mut carried = LpqBuffer::default();
        assert_eq!(lpq_aggregate_da_commitment(aggregate, &mut carried), OK);
        assert_eq!(take(carried), commitment);
        let mut bytes = LpqBuffer::default();
        assert_eq!(lpq_aggregate_to_bytes(aggregate, &mut bytes), OK);
        let bytes = take(bytes);
        lpq_aggregate_destroy(aggregate);

        // Decoding takes the commitment, of 40 bytes or none, and checks it.
        let decode = |da: &[u8], out: &mut *mut AggregateHandle| {
            let data = if da.is_empty() { null } else { da.as_ptr() };
            lpq_aggregate_from_bytes(
                bytes.as_ptr(),
                bytes.len(),
                null,
                0,
                null,
                0,
                null,
                0,
                data,
                da.len(),
                out,
            )
        };
        let mut received = ptr::null_mut();
        assert_eq!(decode(&commitment, &mut received), OK);
        lpq_aggregate_destroy(received);
        let mut refused = ptr::null_mut();
        assert_eq!(decode(&[], &mut refused), ERROR);
        assert_error(
            decode(&commitment[1..], &mut refused),
            "DA commitment must be exactly 40 bytes, got 39",
        );
        assert!(refused.is_null());
    }
}

// A higher `log_inv_rate` gives a smaller proof: the rate reaches the prover.
#[test]
fn native_abi_proves_at_the_rate_asked() {
    let _prover = prover();
    let [fast, small] =
        [lean_pq::MIN_LOG_INV_RATE, lean_pq::MAX_LOG_INV_RATE].map(|log_inv_rate| unsafe {
            let mut aggregate = ptr::null_mut();
            let (children, null) = (ptr::null(), ptr::null());
            let code = lpq_aggregate_create(
                children,
                0,
                null,
                0,
                null,
                0,
                null,
                0,
                ptr::null_mut(),
                log_inv_rate as u32,
                &mut aggregate,
            );
            assert_eq!(code, OK);
            let mut bytes = LpqBuffer::default();
            assert_eq!(lpq_aggregate_to_bytes(aggregate, &mut bytes), OK);
            lpq_aggregate_destroy(aggregate);
            take(bytes).len()
        });
    assert!(small < fast, "{small} >= {fast}");
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The bytes after their length, 4 bytes little-endian.
fn prefixed(bytes: &[u8]) -> Vec<u8> {
    let len = u32::try_from(bytes.len()).unwrap().to_le_bytes();
    [&len[..], bytes].concat()
}

/// Raw leanPCS opening proofs as an aggregation takes them: each claim then its opening proof, each
/// after its length.
fn leanpcs_opening_proof_list(opening_proofs: &[(impl AsRef<[u8]>, impl AsRef<[u8]>)]) -> Vec<u8> {
    let pairs = opening_proofs.iter().flat_map(|(claim, opening_proof)| {
        [prefixed(claim.as_ref()), prefixed(opening_proof.as_ref())].concat()
    });
    pairs.collect()
}

/// The inputs of the vectors the bindings' tests pin: the `2^16` words `i + seed`, and the point whose
/// coordinate `j` is the element `(j + seed, 1, 2)`. `bindings/rust/tests/leanpcs.rs` says where the
/// expected values come from.
fn leanpcs_words_and_point(seed: u64) -> (Vec<u64>, Vec<u8>) {
    let words = (0..1 << 16).map(|i| i + seed).collect();
    let point = (0..16)
        .flat_map(|j| [2, 1, j + seed])
        .flat_map(u64::to_be_bytes)
        .collect();
    (words, point)
}

/// Commits to the vector's words and opens at its point: the claim and its opening proof.
unsafe fn leanpcs_opening_proof(seed: u64) -> (Vec<u8>, Vec<u8>) {
    let (words, point) = leanpcs_words_and_point(seed);
    let mut committed = ptr::null_mut();
    assert_eq!(
        lpq_leanpcs_commit(words.as_ptr(), words.len(), &mut committed),
        OK
    );
    let (mut claim, mut opening_proof) = (LpqBuffer::default(), LpqBuffer::default());
    assert_eq!(
        lpq_leanpcs_committed_open(
            committed,
            point.as_ptr(),
            point.len(),
            &mut claim,
            &mut opening_proof
        ),
        OK
    );
    lpq_leanpcs_committed_destroy(committed);
    (take(claim), take(opening_proof))
}

/// The leanPCS statements an aggregate proves, as 40-byte records.
unsafe fn leanpcs_statements(aggregate: *mut AggregateHandle) -> Vec<u8> {
    let mut buffer = LpqBuffer::default();
    assert_eq!(lpq_aggregate_leanpcs_statements(aggregate, &mut buffer), OK);
    take(buffer)
}

#[test]
fn native_abi_commits_opens_and_verifies_leanpcs() {
    const COMMITMENT: &str = "ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e\
                              2d8222a36a22789b";
    const VALUE: &str = "0019894023964876000d628cda7e47f100802d6ed580eaaa";
    const S12: &str =
        "dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0";
    let _prover = prover();
    unsafe {
        let (words, point) = leanpcs_words_and_point(1);
        // The words are read as bytes: here from an odd address.
        let mut unaligned = vec![0u8];
        unaligned.extend(words.iter().flat_map(|word| word.to_ne_bytes()));
        let mut committed = ptr::null_mut();
        assert_eq!(
            lpq_leanpcs_commit(unaligned[1..].as_ptr().cast(), words.len(), &mut committed),
            OK
        );
        let commitment = |committed| {
            let mut buffer = LpqBuffer::default();
            assert_eq!(lpq_leanpcs_committed_commitment(committed, &mut buffer), OK);
            hex(&take(buffer))
        };
        assert_eq!(commitment(committed), COMMITMENT);

        // A call refused for an argument writes no buffer and leaves the commitment to open.
        let (mut claim, mut opening_proof) = (LpqBuffer::default(), LpqBuffer::default());
        for len in [0, 360, 383, 385] {
            assert_error(
                lpq_leanpcs_committed_open(
                    committed,
                    point.as_ptr(),
                    len,
                    &mut claim,
                    &mut opening_proof,
                ),
                &format!("leanPCS point must be 384 bytes, got {len}"),
            );
        }
        // The point is a byte string as any other: its pointer and length are checked first.
        assert_error(
            lpq_leanpcs_committed_open(committed, ptr::null(), 384, &mut claim, &mut opening_proof),
            "point must not be null when its length is non-zero",
        );
        let len = usize::MAX;
        assert_error(
            lpq_leanpcs_committed_open(
                committed,
                point.as_ptr(),
                len,
                &mut claim,
                &mut opening_proof,
            ),
            "point length overflow",
        );
        for (claim, opening_proof) in [
            (ptr::null_mut(), &raw mut opening_proof),
            (&raw mut claim, ptr::null_mut()),
        ] {
            assert_error(
                lpq_leanpcs_committed_open(
                    committed,
                    point.as_ptr(),
                    point.len(),
                    claim,
                    opening_proof,
                ),
                "buffer output pointer must not be null",
            );
        }
        assert!(claim.data.is_null() && opening_proof.data.is_null());

        // It opens once, and keeps its commitment.
        let open = |claim: &mut LpqBuffer, opening_proof: &mut LpqBuffer| {
            lpq_leanpcs_committed_open(committed, point.as_ptr(), point.len(), claim, opening_proof)
        };
        assert_eq!(open(&mut claim, &mut opening_proof), OK);
        let (claim, opening_proof) = (take(claim), take(opening_proof));
        assert_eq!(
            hex(&claim),
            format!("0110{COMMITMENT}{}{VALUE}", hex(&point))
        );
        assert_eq!(opening_proof.len(), 252_576);
        let (mut again, mut other) = (LpqBuffer::default(), LpqBuffer::default());
        assert_error(
            open(&mut again, &mut other),
            "this leanPCS commitment is already opened",
        );
        assert!(again.data.is_null() && other.data.is_null());
        assert_eq!(commitment(committed), COMMITMENT);
        lpq_leanpcs_committed_destroy(committed);

        // Verification: the opening proof, a changed one, and bytes that are not a claim.
        let verify = |claim: &[u8], opening_proof: &[u8]| {
            lpq_leanpcs_verify(
                claim.as_ptr(),
                claim.len(),
                opening_proof.as_ptr(),
                opening_proof.len(),
            )
        };
        assert_eq!(verify(&claim, &opening_proof), OK);
        let mut tampered = opening_proof.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert_error(
            verify(&claim, &tampered),
            "leanPCS opening proof does not verify",
        );
        assert_error(verify(&claim, &[]), "leanPCS opening proof does not verify");
        let malformed = lean_pq::Error::MalformedLeanpcsClaim.to_string();
        assert_error(
            verify(&claim[..claim.len() - 1], &opening_proof),
            &malformed,
        );
        assert_error(verify(&[], &opening_proof), &malformed);

        // A statement: its claims in order, each after its length.
        let (second, _) = leanpcs_opening_proof(2);
        let statement = |claims: &[u8], out: &mut LpqBuffer| {
            lpq_leanpcs_statement(claims.as_ptr(), claims.len(), out)
        };
        let mut buffer = LpqBuffer::default();
        let claims = [prefixed(&claim), prefixed(&second)].concat();
        assert_eq!(statement(&claims, &mut buffer), OK);
        assert_eq!(hex(&take(buffer)), S12);
        let mut buffer = LpqBuffer::default();
        let max = lean_pq::leanpcs::MAX_CLAIMS_PER_STATEMENT;
        for (count, claims) in [(0, vec![]), (max + 1, prefixed(&claim).repeat(max + 1))] {
            assert_error(
                statement(&claims, &mut buffer),
                &lean_pq::Error::LeanpcsClaimCount { count }.to_string(),
            );
        }
        assert_eq!(statement(&prefixed(&claim).repeat(max), &mut buffer), OK);
        assert_eq!(take(buffer).len(), 40);
        let mut buffer = LpqBuffer::default();
        // A length that runs past the end, and a length cut short.
        for truncated in [&claims[..claims.len() - 1], &claims[..2]] {
            assert_error(
                statement(truncated, &mut buffer),
                "leanPCS claims are truncated",
            );
        }
        assert_error(statement(&prefixed(&claim[1..]), &mut buffer), &malformed);
        assert!(buffer.data.is_null());
    }
}

#[test]
fn native_abi_aggregates_leanpcs_opening_proofs() {
    let _prover = prover();
    unsafe {
        let ((c1, o1), (c2, o2)) = (leanpcs_opening_proof(1), leanpcs_opening_proof(2));
        let statement = |claims: &[&Vec<u8>]| {
            let claims: Vec<u8> = claims.iter().flat_map(|claim| prefixed(claim)).collect();
            let mut buffer = LpqBuffer::default();
            assert_eq!(
                lpq_leanpcs_statement(claims.as_ptr(), claims.len(), &mut buffer),
                OK
            );
            take(buffer)
        };
        let (s12, s1) = (statement(&[&c1, &c2]), statement(&[&c1]));
        let null: *const u8 = ptr::null();
        let create =
            |children: &[*mut AggregateHandle], leanpcs_opening_proofs: &[u8], out: &mut *mut _| {
                let (children, count) = (children.as_ptr(), children.len());
                lpq_aggregate_create(
                    children,
                    count,
                    null,
                    0,
                    null,
                    0,
                    leanpcs_opening_proofs.as_ptr(),
                    leanpcs_opening_proofs.len(),
                    ptr::null_mut(),
                    LOG_INV_RATE,
                    out,
                )
            };
        let from_bytes = |bytes: &[u8], statements: &[u8], out: &mut *mut _| {
            let count = statements.len() / 40;
            let statements = statements.as_ptr();
            lpq_aggregate_from_bytes(
                bytes.as_ptr(),
                bytes.len(),
                null,
                0,
                null,
                0,
                statements,
                count,
                ptr::null(),
                0,
                out,
            )
        };

        // One statement of two opening proofs: the aggregate proves it.
        let mut leaf = ptr::null_mut();
        let leanpcs_opening_proofs = leanpcs_opening_proof_list(&[(&c1, &o1), (&c2, &o2)]);
        assert_eq!(create(&[], &leanpcs_opening_proofs, &mut leaf), OK);
        assert_eq!(leanpcs_statements(leaf), s12);
        let mut buffer = LpqBuffer::default();
        assert_eq!(lpq_aggregate_to_bytes(leaf, &mut buffer), OK);
        let bytes = take(buffer);

        // Decoding takes the statements the proof must prove, as 40-byte records.
        let mut decoded = ptr::null_mut();
        assert_eq!(from_bytes(&bytes, &s12, &mut decoded), OK);
        assert_eq!(leanpcs_statements(decoded), s12);
        lpq_aggregate_destroy(decoded);
        let mut rejected = ptr::null_mut();
        let both = [&s12[..], &s1].concat();
        for statements in [&[][..], &s1[..], &both[..]] {
            assert_error(
                from_bytes(&bytes, statements, &mut rejected),
                "the aggregate does not prove the given claims",
            );
        }
        assert!(rejected.is_null());

        // A parent adds a statement, and the statements come sorted by their bytes.
        let mut parent = ptr::null_mut();
        let leanpcs_opening_proofs = leanpcs_opening_proof_list(&[(&c1, &o1)]);
        assert_eq!(create(&[leaf], &leanpcs_opening_proofs, &mut parent), OK);
        assert!(s1 < s12);
        assert_eq!(leanpcs_statements(parent), [&s1[..], &s12].concat());

        // Only one of them kept.
        let mut only = ptr::null_mut();
        let create_only = |statements: &[u8], out: &mut *mut _| {
            let count = statements.len() / 40;
            lpq_aggregate_create_only(
                [parent].as_ptr(),
                1,
                null,
                0,
                null,
                0,
                null,
                0,
                null,
                0,
                null,
                0,
                statements.as_ptr(),
                count,
                ptr::null_mut(),
                ptr::null(),
                0,
                LOG_INV_RATE,
                out,
            )
        };
        assert_eq!(create_only(&s1, &mut only), OK);
        assert_eq!(leanpcs_statements(only), s1);
        lpq_aggregate_destroy(only);
        let s2 = statement(&[&c2]);
        let code = create_only(&s2, &mut rejected);
        let mut error = LpqBuffer::default();
        assert_eq!(lpq_last_error(&mut error), OK);
        let message = String::from_utf8(take(error)).unwrap();
        assert!(
            code == ERROR && message.contains("not covered by the inputs"),
            "{message}"
        );
        lpq_aggregate_destroy(parent);
        lpq_aggregate_destroy(leaf);

        // A raw opening proof that does not verify is named by its index.
        let mut forged = o1.clone();
        *forged.last_mut().unwrap() ^= 1;
        let leanpcs_opening_proofs =
            leanpcs_opening_proof_list(&[(&c2, &o2), (&c1, &o1), (&c1, &forged)]);
        assert_error(
            create(&[], &leanpcs_opening_proofs, &mut rejected),
            "leanPCS opening proof 2 does not verify",
        );

        // One claim more than a statement takes.
        let max = lean_pq::leanpcs::MAX_CLAIMS_PER_STATEMENT;
        let leanpcs_opening_proofs = leanpcs_opening_proof_list(&vec![(&c1[..], &o1[..]); max + 1]);
        assert_error(
            create(&[], &leanpcs_opening_proofs, &mut rejected),
            &format!(
                "a leanPCS statement takes 1 to {max} claims, got {}",
                max + 1
            ),
        );

        // A buffer that ends early, a forged length, a claim without its opening proof, and bytes that
        // are not a claim.
        let leanpcs_opening_proofs = leanpcs_opening_proof_list(&[(&c1, &o1)]);
        let mut forged_length = leanpcs_opening_proofs.clone();
        forged_length[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        for truncated in [
            &leanpcs_opening_proofs[..leanpcs_opening_proofs.len() - 1],
            &leanpcs_opening_proofs[..3],
            &leanpcs_opening_proofs[..4 + c1.len()],
            &forged_length[..],
        ] {
            assert_error(
                create(&[], truncated, &mut rejected),
                "leanPCS opening proofs are truncated",
            );
        }
        let leanpcs_opening_proofs = leanpcs_opening_proof_list(&[(&c1[1..], &o1)]);
        assert_error(
            create(&[], &leanpcs_opening_proofs, &mut rejected),
            &lean_pq::Error::MalformedLeanpcsClaim.to_string(),
        );
        assert!(rejected.is_null());
    }
}

#[test]
fn the_header_states_the_limits_of_the_library() {
    use lean_pq::leanpcs;
    let header = include_str!("../include/lean_pq_native.h");
    for (name, value) in [
        ("LPQ_MAX_CHILDREN", lean_pq::MAX_CHILDREN),
        ("LPQ_MIN_LOG_INV_RATE", lean_pq::MIN_LOG_INV_RATE),
        ("LPQ_MAX_LOG_INV_RATE", lean_pq::MAX_LOG_INV_RATE),
        ("LPQ_BLOB_LEN", lean_pq::da::BLOB_LEN),
        ("LPQ_MAX_BLOBS", lean_pq::da::MAX_BLOBS),
        ("LPQ_DA_COMMITMENT_LEN", lean_pq::da::COMMITMENT_LEN),
        ("LPQ_LEANPCS_MIN_VARIABLES", leanpcs::MIN_VARIABLES),
        ("LPQ_LEANPCS_MAX_VARIABLES", leanpcs::MAX_VARIABLES),
        (
            "LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT",
            leanpcs::MAX_CLAIMS_PER_STATEMENT,
        ),
    ] {
        let define = format!("#define {name} {value}");
        assert!(header.lines().any(|line| line == define), "{define}");
    }
}

#[test]
fn native_abi_releases_the_memory_of_a_commitment_destroyed_unopened() {
    /// `2^24` words.
    const WORDS: usize = 1 << 24;
    let _prover = prover();
    if resident().is_none() {
        return;
    }
    unsafe {
        let mut committed = ptr::null_mut();
        let words = vec![1u64; WORDS];
        assert_eq!(
            lpq_leanpcs_commit(words.as_ptr(), WORDS, &mut committed),
            OK
        );
        drop(words);
        // Past the release that follows the commitment, which the handle's memory outlives.
        std::thread::sleep(IDLE);
        let held = resident().unwrap();
        lpq_leanpcs_committed_destroy(committed);
        let idle = Instant::now();
        // The handle held its copy of the words, 8 bytes each, at least.
        while let Some(after) = resident().filter(|after| after + 4 * WORDS > held) {
            assert!(
                idle.elapsed() < IDLE,
                "a destroyed commitment returns its memory: {held} -> {after} bytes resident"
            );
            std::thread::sleep(Duration::from_millis(100));
        }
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
            let code = lpq_aggregate_create(
                ptr::null(),
                0,
                one,
                count,
                null,
                0,
                ptr::null(),
                0,
                ptr::null_mut(),
                LOG_INV_RATE,
                &mut aggregate,
            );
            assert_error(code, "leanXMSS records length overflow");
        }
        let code = lpq_aggregate_create(
            ptr::null(),
            0,
            null,
            0,
            one,
            1 << 62,
            ptr::null(),
            0,
            ptr::null_mut(),
            LOG_INV_RATE,
            &mut aggregate,
        );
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
            ptr::null(),
            0,
            ptr::null(),
            0,
            ptr::null_mut(),
            ptr::null(),
            0,
            LOG_INV_RATE,
            &mut aggregate,
        );
        assert_error(code, "leanXMSS claims length overflow");
        for count in [isize::MAX as usize / record + 1, usize::MAX / record] {
            let code = lpq_aggregate_create(
                ptr::null(),
                0,
                one,
                count,
                null,
                0,
                ptr::null(),
                0,
                ptr::null_mut(),
                LOG_INV_RATE,
                &mut aggregate,
            );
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
        let nulls = [ptr::null_mut::<AggregateHandle>(); lean_pq::MAX_CHILDREN + 1];
        for count in [max + 1, usize::MAX] {
            let code = lpq_aggregate_create(
                nulls.as_ptr(),
                count,
                null,
                0,
                null,
                0,
                ptr::null(),
                0,
                ptr::null_mut(),
                LOG_INV_RATE,
                &mut aggregate,
            );
            assert_error(
                code,
                &lean_pq::Error::TooManyChildren { count, max }.to_string(),
            );
        }
        // A rate outside the range fails before proving.
        for log_inv_rate in [lean_pq::MIN_LOG_INV_RATE - 1, lean_pq::MAX_LOG_INV_RATE + 1] {
            let code = lpq_aggregate_create(
                ptr::null(),
                0,
                null,
                0,
                null,
                0,
                null,
                0,
                ptr::null_mut(),
                log_inv_rate as u32,
                &mut aggregate,
            );
            assert_error(
                code,
                &lean_pq::Error::InvalidLogInvRate { log_inv_rate }.to_string(),
            );
        }
        // The leanPCS inputs: a null buffer, a statement count whose byte length wraps, and words
        // whose count is refused before any is read.
        let code = lpq_aggregate_create(
            ptr::null(),
            0,
            null,
            0,
            null,
            0,
            null,
            5,
            ptr::null_mut(),
            LOG_INV_RATE,
            &mut aggregate,
        );
        assert_error(
            code,
            "leanPCS opening proofs must not be null when its length is non-zero",
        );
        let code = lpq_aggregate_from_bytes(
            null,
            0,
            null,
            0,
            null,
            0,
            one,
            1 << 60,
            ptr::null(),
            0,
            &mut aggregate,
        );
        assert_error(code, "leanPCS statements length overflow");
        let mut committed = ptr::null_mut();
        for count in [0, 3, 1 << 15, 1 << 33, usize::MAX] {
            let code = lpq_leanpcs_commit(one.cast(), count, &mut committed);
            assert_error(
                code,
                &lean_pq::Error::InvalidLeanpcsWords { count }.to_string(),
            );
        }
        assert_error(
            lpq_leanpcs_commit(ptr::null(), 1 << 16, &mut committed),
            "words must not be null",
        );
        assert_error(
            lpq_leanpcs_commit(one.cast(), 1 << 16, ptr::null_mut()),
            "leanPCS commitment output pointer must not be null",
        );
        assert!(committed.is_null());
        let mut buffer = LpqBuffer::default();
        assert_error(
            lpq_leanpcs_committed_commitment(ptr::null_mut(), &mut buffer),
            "leanPCS commitment handle must not be null",
        );
        assert_error(
            lpq_leanpcs_committed_open(ptr::null_mut(), null, 0, &mut buffer, &mut buffer),
            "leanPCS commitment handle must not be null",
        );
        lpq_leanpcs_committed_destroy(ptr::null_mut());
        assert_error(
            lpq_leanpcs_verify(null, 474, null, 0),
            "claim must not be null when its length is non-zero",
        );
        assert_error(
            lpq_leanpcs_statement(null, 4, &mut buffer),
            "leanPCS claims must not be null when its length is non-zero",
        );
        assert!(buffer.data.is_null());

        // The handles are read unaligned: these zeroed words hold two null handles.
        let words = [0usize; 3];
        let unaligned = words.as_ptr().cast::<u8>().add(1).cast();
        let code = lpq_aggregate_create(
            unaligned,
            2,
            null,
            0,
            null,
            0,
            ptr::null(),
            0,
            ptr::null_mut(),
            LOG_INV_RATE,
            &mut aggregate,
        );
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
        let (pk, sig) = xmss_key_and_signature(0x19, 5, &message);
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
        let (pk, sig) = xmss_key_and_signature(0x23, 6, &message);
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
