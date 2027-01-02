//! The internal C ABI of the Java, .NET, Go, Zig and Nim bindings over the `lean_pq` facade: opaque
//! handles and owned buffers, not a public API.
#![allow(clippy::missing_safety_doc)] // Safety contract is documented in include/lean_pq_native.h.

use lean_pq::da::{self, BlobMatrix};
use lean_pq::{leanpcs, sphincs, vrf, xmss, Aggregate, Message, MESSAGE_LEN, PUBLIC_KEY_LEN};
use std::cell::RefCell;
use std::ffi::c_int;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::ptr::{self, NonNull};

lean_pq::__cpu_baseline_check!();

pub const LPQ_OK: c_int = 0;
pub const LPQ_ERROR: c_int = 1;
pub const LPQ_PANIC: c_int = 2;

const XMSS_RECORD_LEN: usize = PUBLIC_KEY_LEN + MESSAGE_LEN + xmss::SIGNATURE_LEN;
const SPHINCS_RECORD_LEN: usize = PUBLIC_KEY_LEN + MESSAGE_LEN + sphincs::SIGNATURE_LEN;
const CLAIM_RECORD_LEN: usize = PUBLIC_KEY_LEN + MESSAGE_LEN;

thread_local! {
    static LAST_ERROR: RefCell<String> = const { RefCell::new(String::new()) };
}

#[repr(C)]
#[derive(Default)]
pub struct LpqBuffer {
    pub data: *mut u8,
    pub len: usize,
}

/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct XmssSecretKeyHandle(xmss::SecretKey);
/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct SphincsSecretKeyHandle(sphincs::SecretKey);
/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct AggregateHandle(Aggregate);
/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct VrfKeyHandle(vrf::Key);
/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct LeanpcsCommittedHandle(leanpcs::Committed);
/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct BlobMatrixHandle(BlobMatrix);

fn set_error(message: impl Into<String>) {
    LAST_ERROR.with(|error| *error.borrow_mut() = message.into());
}

fn ffi(operation: impl FnOnce() -> Result<(), String>) -> c_int {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(())) => {
            set_error("");
            LPQ_OK
        }
        Ok(Err(error)) => {
            set_error(error);
            LPQ_ERROR
        }
        Err(panic) => {
            let reason = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("");
            set_error(format!("native lean-pq operation panicked: {reason}"));
            LPQ_PANIC
        }
    }
}

unsafe fn bytes<'a>(data: *const u8, len: usize, name: &str) -> Result<&'a [u8], String> {
    if len == 0 {
        return Ok(&[]);
    }
    if data.is_null() {
        return Err(format!(
            "{name} must not be null when its length is non-zero"
        ));
    }
    if len > isize::MAX as usize {
        return Err(format!("{name} length overflow"));
    }
    // SAFETY: `len` is non-zero and at most `isize::MAX`, `data` is non-null, and the C ABI
    // requires `data` to point to `len` readable bytes for the duration of the call.
    Ok(std::slice::from_raw_parts(data, len))
}

unsafe fn array<const N: usize>(
    data: *const u8,
    len: usize,
    name: &str,
) -> Result<[u8; N], String> {
    if len != N {
        return Err(format!("{name} must be exactly {N} bytes, got {len}"));
    }
    Ok(bytes(data, len, name)?.try_into().expect("the length is N"))
}

unsafe fn records<'a>(
    data: *const u8,
    count: usize,
    record_len: usize,
    name: &str,
) -> Result<std::slice::ChunksExact<'a, u8>, String> {
    let len = count
        .checked_mul(record_len)
        .ok_or_else(|| format!("{name} length overflow"))?;
    Ok(bytes(data, len, name)?.chunks_exact(record_len))
}

fn split_record(record: &[u8]) -> (&[u8], Message, &[u8]) {
    let (public_key, rest) = record.split_at(PUBLIC_KEY_LEN);
    let (message, signature) = rest.split_at(MESSAGE_LEN);
    let message = message.try_into().expect("record has message length");
    (public_key, message, signature)
}

unsafe fn handle<'a, T>(handle: *mut T, name: &str) -> Result<&'a T, String> {
    handle
        .as_ref()
        .ok_or_else(|| format!("{name} handle must not be null"))
}

/// The slot a constructor returns its handle in: checked first, since building a key can be slow.
unsafe fn handle_slot<T>(out: *mut *mut T, name: &str) -> Result<NonNull<*mut T>, String> {
    NonNull::new(out).ok_or_else(|| format!("{name} output pointer must not be null"))
}

unsafe fn put_handle<T>(out: NonNull<*mut T>, value: T) {
    out.as_ptr().write(Box::into_raw(Box::new(value)));
}

/// Writes through the raw pointer, as [`put_handle`] does: the caller's memory may be uninitialized, so no
/// reference to it is made.
unsafe fn put_buffer(out: *mut LpqBuffer, value: Vec<u8>) -> Result<(), String> {
    let out =
        NonNull::new(out).ok_or_else(|| "buffer output pointer must not be null".to_owned())?;
    let len = value.len();
    let data = Box::into_raw(value.into_boxed_slice()) as *mut u8;
    out.as_ptr().write(LpqBuffer { data, len });
    Ok(())
}

unsafe fn destroy<T>(handle: *mut T) {
    if !handle.is_null() {
        drop(Box::from_raw(handle));
    }
}

fn claims<const N: usize>(claims: impl IntoIterator<Item = ([u8; N], Message)>) -> Vec<u8> {
    claims
        .into_iter()
        .flat_map(|(public_key, message)| public_key.into_iter().chain(message))
        .collect()
}

/// The ABI revision marker, declared in the header: bump its name with every record or signature change.
#[no_mangle]
pub extern "C" fn lpq_abi_9() {}

#[no_mangle]
pub extern "C" fn lpq_setup(threads: usize) -> c_int {
    ffi(|| lean_pq::setup(threads).map_err(|e| e.to_string()))
}

#[no_mangle]
pub extern "C" fn lpq_set_low_memory(on: i32) {
    lean_pq::set_low_memory(on != 0);
}

#[no_mangle]
pub extern "C" fn lpq_warm_memory(bytes: usize) -> c_int {
    ffi(|| lean_pq::warm_memory(bytes).map_err(|e| e.to_string()))
}

#[no_mangle]
pub extern "C" fn lpq_protocol_version() -> u32 {
    lean_pq::PROTOCOL_VERSION
}

#[no_mangle]
pub unsafe extern "C" fn lpq_last_error(out: *mut LpqBuffer) -> c_int {
    ffi(|| {
        let bytes = LAST_ERROR.with(|error| error.borrow().as_bytes().to_vec());
        put_buffer(out, bytes)
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_buffer_free(data: *mut u8, len: usize) {
    if !data.is_null() && len != 0 {
        let mut buffer = Box::from_raw(ptr::slice_from_raw_parts_mut(data, len));
        // A buffer can hold a secret key's seed: wiped, best effort, as a dropped key wipes its own.
        lean_sphincs::internals::wipe(&mut buffer);
    }
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_generate(out: *mut *mut XmssSecretKeyHandle) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        put_handle(out, XmssSecretKeyHandle(xmss::SecretKey::generate()));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_from_bytes(
    data: *const u8,
    len: usize,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let key = xmss::SecretKey::from_bytes(bytes(data, len, "secret key")?)
            .map_err(|e| e.to_string())?;
        put_handle(out, XmssSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_from_seed_pruned(
    seed: *const u8,
    seed_len: usize,
    b: u32,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let seed = array(seed, seed_len, "seed")?;
        let key = xmss::SecretKey::pruned(seed, b).map_err(|e| e.to_string())?;
        put_handle(out, XmssSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_to_bytes(
    key: *mut XmssSecretKeyHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(key, "secret-key")?.0.to_bytes().to_vec()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_from_cache_bytes(
    seed: *const u8,
    seed_len: usize,
    public_key: *const u8,
    public_key_len: usize,
    cache: *const u8,
    cache_len: usize,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let seed = array(seed, seed_len, "seed")?;
        let public_key =
            xmss::PublicKey::from_bytes(bytes(public_key, public_key_len, "public key")?)
                .map_err(|e| e.to_string())?;
        let key =
            xmss::SecretKey::from_cache_bytes(seed, &public_key, bytes(cache, cache_len, "cache")?)
                .map_err(|e| e.to_string())?;
        put_handle(out, XmssSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_cache_to_bytes(
    key: *mut XmssSecretKeyHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(key, "secret-key")?.0.cache_to_bytes()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_public_key(
    key: *mut XmssSecretKeyHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let public_key = handle(key, "secret-key")?.0.public_key().to_bytes();
        put_buffer(out, public_key.to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_leaf_indices(
    key: *mut XmssSecretKeyHandle,
    first: *mut u32,
    last: *mut u32,
) -> c_int {
    ffi(|| {
        let range = handle(key, "secret-key")?.0.leaf_indices();
        // Raw writes, not references: the two pointers may be uninitialized or the same.
        let (Some(first), Some(last)) = (NonNull::new(first), NonNull::new(last)) else {
            return Err("leaf-index output pointers must not be null".to_owned());
        };
        let (start, end) = range.into_inner();
        first.as_ptr().write(start);
        last.as_ptr().write(end);
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_sign(
    key: *mut XmssSecretKeyHandle,
    message: *const u8,
    message_len: usize,
    leaf_index: u32,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let key = handle(key, "secret-key")?;
        let message = array(message, message_len, "message")?;
        let signature = key
            .0
            .sign(&message, leaf_index)
            .map_err(|e| e.to_string())?;
        put_buffer(out, signature.to_bytes().to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_secret_key_destroy(key: *mut XmssSecretKeyHandle) {
    destroy(key)
}

#[no_mangle]
pub unsafe extern "C" fn lpq_xmss_verify(
    public_key: *const u8,
    public_key_len: usize,
    message: *const u8,
    message_len: usize,
    signature: *const u8,
    signature_len: usize,
) -> c_int {
    ffi(|| {
        // SAFETY: the caller's contract for these buffers is `verify_raw_rust`'s.
        let result = unsafe {
            proved_sphincs::verify_raw_rust(
                public_key,
                public_key_len,
                message,
                message_len,
                signature,
                signature_len,
                xmss_verifies,
            )
        };
        let lengths = (public_key_len, message_len, signature_len);
        let encodings = (
            lean_pq::Encoding::XmssPublicKey,
            lean_pq::Encoding::XmssSignature,
        );
        verified(result, lengths, encodings, xmss::SIGNATURE_LEN, || {
            // The lengths were checked, so the signature decodes: its leaf index names the failure.
            let signature = bytes(signature, signature_len, "signature")
                .and_then(|bytes| xmss::Signature::from_bytes(bytes).map_err(|e| e.to_string()));
            match signature {
                Ok(signature) => lean_pq::Error::XmssVerify {
                    leaf_index: signature.leaf_index(),
                }
                .to_string(),
                Err(error) => error,
            }
        })
    })
}

/// Whether `signature` signs `message` under `public_key`, by `lean-pq`'s leanXMSS verifier.
fn xmss_verifies(
    public_key: &[u8; lean_pq::PUBLIC_KEY_LEN],
    message: &lean_pq::Message,
    signature: &[u8; xmss::SIGNATURE_LEN],
) -> bool {
    let signature = xmss::Signature::from_bytes(signature).expect("a signature's length");
    xmss::PublicKey::from_bytes(public_key)
        .expect("a public key's length")
        .verify(message, &signature)
        .is_ok()
}

/// A `verify_raw` result as the C ABI reports it: the error `invalid()` words for a signature that
/// does not verify, else the argument's error, worded as [`bytes`] and [`array`] word it.
fn verified(
    result: proved_sphincs::RawVerifyResult,
    (public_key_len, message_len, signature_len): (usize, usize, usize),
    (public_key, signature): (lean_pq::Encoding, lean_pq::Encoding),
    signature_expected: usize,
    invalid: impl FnOnce() -> String,
) -> Result<(), String> {
    use proved_sphincs::RawVerifyResult::*;
    let null = |name: &str| {
        Err(format!(
            "{name} must not be null when its length is non-zero"
        ))
    };
    let length = |encoding, expected, actual| {
        Err(lean_pq::Error::InvalidLength {
            encoding,
            expected,
            actual,
        }
        .to_string())
    };
    match result {
        Valid => Ok(()),
        InvalidSignature => Err(invalid()),
        PkNull => null("public key"),
        PkLen => length(public_key, PUBLIC_KEY_LEN, public_key_len),
        MsgNull => null("message"),
        MsgLen => Err(format!(
            "message must be exactly {MESSAGE_LEN} bytes, got {message_len}"
        )),
        SigNull => null("signature"),
        SigLen => length(signature, signature_expected, signature_len),
    }
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_generate(
    out: *mut *mut SphincsSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        put_handle(out, SphincsSecretKeyHandle(sphincs::SecretKey::generate()));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_from_seed(
    seed: *const u8,
    seed_len: usize,
    out: *mut *mut SphincsSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let seed = array(seed, seed_len, "seed")?;
        put_handle(
            out,
            SphincsSecretKeyHandle(sphincs::SecretKey::from_seed(seed)),
        );
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_from_bytes(
    data: *const u8,
    len: usize,
    out: *mut *mut SphincsSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let key = sphincs::SecretKey::from_bytes(bytes(data, len, "secret key")?)
            .map_err(|e| e.to_string())?;
        put_handle(out, SphincsSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_to_bytes(
    key: *mut SphincsSecretKeyHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(key, "secret-key")?.0.to_bytes().to_vec()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_public_key(
    key: *mut SphincsSecretKeyHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let public_key = handle(key, "secret-key")?.0.public_key().to_bytes();
        put_buffer(out, public_key.to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_sign(
    key: *mut SphincsSecretKeyHandle,
    message: *const u8,
    message_len: usize,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let key = handle(key, "secret-key")?;
        let message = array(message, message_len, "message")?;
        let signature = key.0.sign(&message);
        put_buffer(out, signature.to_bytes().to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_secret_key_destroy(key: *mut SphincsSecretKeyHandle) {
    destroy(key)
}

#[no_mangle]
pub unsafe extern "C" fn lpq_sphincs_verify(
    public_key: *const u8,
    public_key_len: usize,
    message: *const u8,
    message_len: usize,
    signature: *const u8,
    signature_len: usize,
) -> c_int {
    ffi(|| {
        let result = proved_sphincs::verify_raw(
            public_key,
            public_key_len,
            message,
            message_len,
            signature,
            signature_len,
        );
        let lengths = (public_key_len, message_len, signature_len);
        let encodings = (
            lean_pq::Encoding::SphincsPublicKey,
            lean_pq::Encoding::SphincsSignature,
        );
        verified(result, lengths, encodings, sphincs::SIGNATURE_LEN, || {
            lean_pq::Error::SphincsVerify.to_string()
        })
    })
}

/// An aggregation call's children and raw signatures.
type Inputs<'a> = (
    Vec<&'a Aggregate>,
    Vec<(xmss::PublicKey, Message, xmss::Signature)>,
    Vec<(sphincs::PublicKey, Message, sphincs::Signature)>,
);

/// Reads a 4-byte little-endian length and that many bytes off the front of `data`.
fn take_prefixed<'a>(data: &mut &'a [u8], name: &str) -> Result<&'a [u8], String> {
    let truncated = || format!("{name} are truncated");
    let (len, rest) = data.split_first_chunk::<4>().ok_or_else(truncated)?;
    let len = u32::from_le_bytes(*len) as usize;
    let (bytes, rest) = rest.split_at_checked(len).ok_or_else(truncated)?;
    *data = rest;
    Ok(bytes)
}

/// A list of leanPCS claims, each after its length.
unsafe fn leanpcs_claims(data: *const u8, len: usize) -> Result<Vec<leanpcs::Claim>, String> {
    let name = "leanPCS claims";
    let mut rest = bytes(data, len, name)?;
    let mut claims = Vec::new();
    while !rest.is_empty() {
        let claim = leanpcs::Claim::from_bytes(take_prefixed(&mut rest, name)?);
        claims.push(claim.map_err(|e| e.to_string())?);
    }
    Ok(claims)
}

/// An aggregation call's raw leanPCS opening proofs: each claim then its opening proof, each after
/// its length.
unsafe fn leanpcs_opening_proofs(
    data: *const u8,
    len: usize,
) -> Result<Vec<(leanpcs::Claim, Vec<u8>)>, String> {
    let name = "leanPCS opening proofs";
    let mut rest = bytes(data, len, name)?;
    let mut opening_proofs = Vec::new();
    while !rest.is_empty() {
        let claim = leanpcs::Claim::from_bytes(take_prefixed(&mut rest, name)?)
            .map_err(|e| e.to_string())?;
        opening_proofs.push((claim, take_prefixed(&mut rest, name)?.to_vec()));
    }
    Ok(opening_proofs)
}

/// leanPCS statements, from concatenated 40-byte records.
unsafe fn leanpcs_statements(
    data: *const u8,
    count: usize,
) -> Result<Vec<leanpcs::Statement>, String> {
    let records = records(data, count, leanpcs::STATEMENT_LEN, "leanPCS statements")?;
    Ok(records
        .map(|record| record.try_into().expect("a 40-byte record"))
        .collect())
}

unsafe fn inputs<'a>(
    children: *const *mut AggregateHandle,
    child_count: usize,
    xmss_records: *const u8,
    xmss_count: usize,
    sphincs_records: *const u8,
    sphincs_count: usize,
) -> Result<Inputs<'a>, String> {
    let children = if child_count == 0 {
        Vec::new()
    } else {
        if children.is_null() {
            return Err("children must not be null when the count is non-zero".to_owned());
        }
        if child_count > lean_pq::MAX_CHILDREN {
            return Err(lean_pq::Error::TooManyChildren {
                count: child_count,
                max: lean_pq::MAX_CHILDREN,
            }
            .to_string());
        }
        // SAFETY: `children` is non-null, `i < child_count <= MAX_CHILDREN`, and the C ABI
        // requires `children` to point to `child_count` readable handle pointers. Each is read
        // unaligned, so `children` needs no alignment.
        (0..child_count)
            .map(|i| handle(children.add(i).read_unaligned(), "aggregate").map(|child| &child.0))
            .collect::<Result<Vec<_>, _>>()?
    };
    let xmss = records(
        xmss_records,
        xmss_count,
        XMSS_RECORD_LEN,
        "leanXMSS records",
    )?
    .map(|record| {
        let (public_key, message, signature) = split_record(record);
        Ok((
            xmss::PublicKey::from_bytes(public_key)?,
            message,
            xmss::Signature::from_bytes(signature)?,
        ))
    })
    .collect::<Result<Vec<_>, lean_pq::Error>>()
    .map_err(|e| e.to_string())?;
    let sphincs = records(
        sphincs_records,
        sphincs_count,
        SPHINCS_RECORD_LEN,
        "leanSPHINCS records",
    )?
    .map(|record| {
        let (public_key, message, signature) = split_record(record);
        Ok((
            sphincs::PublicKey::from_bytes(public_key)?,
            message,
            sphincs::Signature::from_bytes(signature)?,
        ))
    })
    .collect::<Result<Vec<_>, lean_pq::Error>>()
    .map_err(|e| e.to_string())?;
    Ok((children, xmss, sphincs))
}

/// Claim lists, from concatenated 80-byte public key | message records.
type Claims = (
    Vec<(xmss::PublicKey, Message)>,
    Vec<(sphincs::PublicKey, Message)>,
);

unsafe fn claim_lists(
    xmss_claims: *const u8,
    xmss_count: usize,
    sphincs_claims: *const u8,
    sphincs_count: usize,
) -> Result<Claims, String> {
    let xmss = records(xmss_claims, xmss_count, CLAIM_RECORD_LEN, "leanXMSS claims")?
        .map(|record| {
            let (public_key, message, _) = split_record(record);
            Ok((xmss::PublicKey::from_bytes(public_key)?, message))
        })
        .collect::<Result<Vec<_>, lean_pq::Error>>()
        .map_err(|e| e.to_string())?;
    let sphincs = records(
        sphincs_claims,
        sphincs_count,
        CLAIM_RECORD_LEN,
        "leanSPHINCS claims",
    )?
    .map(|record| {
        let (public_key, message, _) = split_record(record);
        Ok((sphincs::PublicKey::from_bytes(public_key)?, message))
    })
    .collect::<Result<Vec<_>, lean_pq::Error>>()
    .map_err(|e| e.to_string())?;
    Ok((xmss, sphincs))
}

/// The blob matrix an aggregation takes, if any.
unsafe fn blobs<'a>(matrix: *mut BlobMatrixHandle) -> Option<&'a BlobMatrix> {
    matrix.as_ref().map(|handle| &handle.0)
}

/// A DA commitment: none for 0 bytes.
unsafe fn da_commitment(data: *const u8, len: usize) -> Result<Option<da::Commitment>, String> {
    Ok(match len {
        0 => None,
        _ => Some(array(data, len, "DA commitment")?),
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_blob_matrix_create(
    blob_records: *const u8,
    blob_count: usize,
    out: *mut *mut BlobMatrixHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "blob matrix")?;
        // The count is checked before any blob is read.
        if !(1..=da::MAX_BLOBS).contains(&blob_count) {
            return Err(lean_pq::Error::BlobCount { count: blob_count }.to_string());
        }
        let blobs: Vec<_> = records(blob_records, blob_count, da::BLOB_LEN, "blobs")?.collect();
        let matrix = BlobMatrix::build(&blobs).map_err(|e| e.to_string())?;
        put_handle(out, BlobMatrixHandle(matrix));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_blob_matrix_commitment(
    matrix: *mut BlobMatrixHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(matrix, "blob matrix")?.0.commitment().to_vec()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_blob_matrix_destroy(matrix: *mut BlobMatrixHandle) {
    destroy(matrix)
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_create(
    children: *const *mut AggregateHandle,
    child_count: usize,
    xmss_records: *const u8,
    xmss_count: usize,
    sphincs_records: *const u8,
    sphincs_count: usize,
    leanpcs_opening_proofs_data: *const u8,
    leanpcs_opening_proofs_len: usize,
    blob_matrix: *mut BlobMatrixHandle,
    log_inv_rate: u32,
    out: *mut *mut AggregateHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "aggregate")?;
        let (children, xmss, sphincs) = inputs(
            children,
            child_count,
            xmss_records,
            xmss_count,
            sphincs_records,
            sphincs_count,
        )?;
        let leanpcs_opening_proofs =
            leanpcs_opening_proofs(leanpcs_opening_proofs_data, leanpcs_opening_proofs_len)?;
        let aggregate = lean_pq::aggregate(
            &children,
            &xmss,
            &sphincs,
            &leanpcs_opening_proofs,
            blobs(blob_matrix),
            log_inv_rate as usize,
        )
        .map_err(|e| e.to_string())?;
        put_handle(out, AggregateHandle(aggregate));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_create_only(
    children: *const *mut AggregateHandle,
    child_count: usize,
    xmss_records: *const u8,
    xmss_count: usize,
    sphincs_records: *const u8,
    sphincs_count: usize,
    xmss_claims: *const u8,
    xmss_claim_count: usize,
    sphincs_claims: *const u8,
    sphincs_claim_count: usize,
    leanpcs_opening_proofs_data: *const u8,
    leanpcs_opening_proofs_len: usize,
    leanpcs_statement_records: *const u8,
    leanpcs_statement_count: usize,
    blob_matrix: *mut BlobMatrixHandle,
    da_commitment_data: *const u8,
    da_commitment_len: usize,
    log_inv_rate: u32,
    out: *mut *mut AggregateHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "aggregate")?;
        let (children, xmss, sphincs) = inputs(
            children,
            child_count,
            xmss_records,
            xmss_count,
            sphincs_records,
            sphincs_count,
        )?;
        let (xmss_claims, sphincs_claims) = claim_lists(
            xmss_claims,
            xmss_claim_count,
            sphincs_claims,
            sphincs_claim_count,
        )?;
        let leanpcs_opening_proofs =
            leanpcs_opening_proofs(leanpcs_opening_proofs_data, leanpcs_opening_proofs_len)?;
        let leanpcs_statements =
            leanpcs_statements(leanpcs_statement_records, leanpcs_statement_count)?;
        let da_commitment = da_commitment(da_commitment_data, da_commitment_len)?;
        let aggregate = lean_pq::aggregate_only(
            &children,
            &xmss,
            &sphincs,
            &xmss_claims,
            &sphincs_claims,
            &leanpcs_opening_proofs,
            &leanpcs_statements,
            blobs(blob_matrix),
            da_commitment.as_ref(),
            log_inv_rate as usize,
        )
        .map_err(|e| e.to_string())?;
        put_handle(out, AggregateHandle(aggregate));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_from_bytes(
    data: *const u8,
    len: usize,
    xmss_claims: *const u8,
    xmss_count: usize,
    sphincs_claims: *const u8,
    sphincs_count: usize,
    leanpcs_statement_records: *const u8,
    leanpcs_statement_count: usize,
    da_commitment_data: *const u8,
    da_commitment_len: usize,
    out: *mut *mut AggregateHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "aggregate")?;
        let (xmss, sphincs) = claim_lists(xmss_claims, xmss_count, sphincs_claims, sphincs_count)?;
        let leanpcs_statements =
            leanpcs_statements(leanpcs_statement_records, leanpcs_statement_count)?;
        let da_commitment = da_commitment(da_commitment_data, da_commitment_len)?;
        let aggregate = Aggregate::from_bytes(
            bytes(data, len, "aggregate")?,
            &xmss,
            &sphincs,
            &leanpcs_statements,
            da_commitment.as_ref(),
        )
        .map_err(|e| e.to_string())?;
        put_handle(out, AggregateHandle(aggregate));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_to_bytes(
    aggregate: *mut AggregateHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(aggregate, "aggregate")?.0.to_bytes()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_xmss_claims(
    aggregate: *mut AggregateHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let aggregate = handle(aggregate, "aggregate")?;
        let claims = claims(
            aggregate
                .0
                .xmss_claims()
                .into_iter()
                .map(|(public_key, message)| (public_key.to_bytes(), message)),
        );
        put_buffer(out, claims)
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_sphincs_claims(
    aggregate: *mut AggregateHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let aggregate = handle(aggregate, "aggregate")?;
        let claims = claims(
            aggregate
                .0
                .sphincs_claims()
                .into_iter()
                .map(|(public_key, message)| (public_key.to_bytes(), message)),
        );
        put_buffer(out, claims)
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_leanpcs_statements(
    aggregate: *mut AggregateHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let statements = handle(aggregate, "aggregate")?.0.leanpcs_statements();
        put_buffer(out, statements.concat())
    })
}

/// The DA commitment: 40 bytes, or none for an aggregate without one.
#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_da_commitment(
    aggregate: *mut AggregateHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let commitment = handle(aggregate, "aggregate")?.0.da_commitment();
        put_buffer(
            out,
            commitment.map_or_else(Vec::new, |commitment| commitment.to_vec()),
        )
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_aggregate_destroy(aggregate: *mut AggregateHandle) {
    destroy(aggregate)
}

#[no_mangle]
pub unsafe extern "C" fn lpq_leanpcs_commit(
    words: *const u64,
    word_count: usize,
    out: *mut *mut LeanpcsCommittedHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "leanPCS commitment")?;
        // Checked before the words are read: no other count is copied.
        let variables = word_count.trailing_zeros() as usize;
        if !word_count.is_power_of_two()
            || !(leanpcs::MIN_VARIABLES..=leanpcs::MAX_VARIABLES).contains(&variables)
        {
            return Err(lean_pq::Error::InvalidLeanpcsWords { count: word_count }.to_string());
        }
        if words.is_null() {
            return Err("words must not be null".to_owned());
        }
        let mut copy: Vec<u64> = Vec::new();
        copy.try_reserve_exact(word_count)
            .map_err(|_| format!("cannot allocate a copy of {word_count} words"))?;
        // SAFETY: `words` is non-null, and the C ABI requires it to point to `word_count` readable
        // 64-bit words. They are copied as bytes, so `words` needs no alignment, into the capacity
        // reserved for that many words, which it cannot overlap and which is then initialized.
        ptr::copy_nonoverlapping(
            words.cast::<u8>(),
            copy.as_mut_ptr().cast::<u8>(),
            8 * word_count,
        );
        copy.set_len(word_count);
        let committed = leanpcs::commit(copy).map_err(|e| e.to_string())?;
        put_handle(out, LeanpcsCommittedHandle(committed));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_leanpcs_committed_commitment(
    committed: *mut LeanpcsCommittedHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let committed = handle(committed, "leanPCS commitment")?;
        put_buffer(out, committed.0.commitment().to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_leanpcs_committed_open(
    committed: *mut LeanpcsCommittedHandle,
    point: *const u8,
    point_len: usize,
    claim: *mut LpqBuffer,
    opening_proof: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let committed = handle(committed, "leanPCS commitment")?;
        // Checked before the commitment opens, so that a refused call leaves it to open.
        if claim.is_null() || opening_proof.is_null() || claim == opening_proof {
            return Err("buffer output pointers must be non-null and distinct".to_owned());
        }
        let point = bytes(point, point_len, "point")?;
        let (opened, proof) = committed.0.open(point).map_err(|e| e.to_string())?;
        put_buffer(claim, opened.to_bytes())?;
        put_buffer(opening_proof, proof)
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_leanpcs_committed_destroy(committed: *mut LeanpcsCommittedHandle) {
    destroy(committed)
}

#[no_mangle]
pub unsafe extern "C" fn lpq_leanpcs_verify(
    claim: *const u8,
    claim_len: usize,
    opening_proof: *const u8,
    opening_proof_len: usize,
) -> c_int {
    ffi(|| {
        let claim = leanpcs::Claim::from_bytes(bytes(claim, claim_len, "claim")?)
            .map_err(|e| e.to_string())?;
        claim
            .verify(bytes(opening_proof, opening_proof_len, "opening proof")?)
            .map_err(|e| e.to_string())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_leanpcs_statement(
    claims: *const u8,
    claims_len: usize,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let statement = leanpcs::statement(&leanpcs_claims(claims, claims_len)?);
        put_buffer(out, statement.map_err(|e| e.to_string())?.to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_from_seed(
    seed: *const u8,
    seed_len: usize,
    out: *mut *mut VrfKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "VRF key")?;
        let seed = array(seed, seed_len, "seed")?;
        put_handle(out, VrfKeyHandle(vrf::Key::new(seed)));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_from_seed_pruned(
    seed: *const u8,
    seed_len: usize,
    first: u32,
    last: u32,
    out: *mut *mut VrfKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "VRF key")?;
        let seed = array(seed, seed_len, "seed")?;
        let key = vrf::Key::pruned(seed, first..=last).map_err(|e| e.to_string())?;
        put_handle(out, VrfKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_from_cache_bytes(
    seed: *const u8,
    seed_len: usize,
    root: *const u8,
    root_len: usize,
    cache: *const u8,
    cache_len: usize,
    out: *mut *mut VrfKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "VRF key")?;
        let seed = array(seed, seed_len, "seed")?;
        let root = array(root, root_len, "root")?;
        let key = vrf::Key::from_cache_bytes(seed, &root, bytes(cache, cache_len, "cache")?)
            .map_err(|e| e.to_string())?;
        put_handle(out, VrfKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_cache_to_bytes(
    key: *mut VrfKeyHandle,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(key, "VRF key")?.0.cache_to_bytes()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_root(key: *mut VrfKeyHandle, out: *mut LpqBuffer) -> c_int {
    ffi(|| put_buffer(out, handle(key, "VRF key")?.0.root().to_vec()))
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_proof(
    key: *mut VrfKeyHandle,
    slot: u32,
    out: *mut LpqBuffer,
) -> c_int {
    ffi(|| {
        let proof = handle(key, "VRF key")?
            .0
            .proof(slot)
            .map_err(|e| e.to_string())?;
        put_buffer(out, proof.as_flattened().to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_key_destroy(key: *mut VrfKeyHandle) {
    destroy(key)
}

#[no_mangle]
pub unsafe extern "C" fn lpq_vrf_verify(
    root: *const u8,
    root_len: usize,
    slot: u64,
    proof: *const u8,
    proof_len: usize,
) -> c_int {
    ffi(|| {
        let root = array(root, root_len, "root")?;
        let proof = array::<{ vrf::PROOF_LEN }>(proof, proof_len, "proof")?;
        let (values, _) = proof.as_chunks::<{ vrf::VALUE_LEN }>();
        let proof: vrf::Proof = values.try_into().expect("a proof is 32 values");
        vrf::verify(&root, slot, &proof).map_err(|e| e.to_string())
    })
}
