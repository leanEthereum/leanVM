//! Thin verified FFI wrappers around `sphincs_verify` for `bindings/proved_sphincs` and
//! `bindings/native`, and the same two wrappers around `xmss_verify`.
//!
//! Compiled as a separate pinned compilation unit (`asm/wrapper-{x86_64,aarch64}.s`) so that
//! `signatures-{x86_64,aarch64}.s` remains bit-for-bit unchanged.

#![no_std]
#![no_builtins]

const PUB_KEY_SIZE: usize = 36;
const MESSAGE_LEN: usize = 36;
const SIG_SIZE: usize = 9930;

/// Return codes for `sphincs_verify_checked` and `xmss_verify_checked`.
pub const WRAPPER_OK: i32 = 0;
pub const WRAPPER_ERR_VERIFY: i32 = 1;
pub const WRAPPER_ERR_PK_NULL: i32 = 2;
pub const WRAPPER_ERR_PK_LEN: i32 = 3;
pub const WRAPPER_ERR_MSG_NULL: i32 = 4;
pub const WRAPPER_ERR_MSG_LEN: i32 = 5;
pub const WRAPPER_ERR_SIG_NULL: i32 = 6;
pub const WRAPPER_ERR_SIG_LEN: i32 = 7;

unsafe extern "C" {
    fn sphincs_verify(
        pk: *const [u8; PUB_KEY_SIZE],
        msg: *const [u8; MESSAGE_LEN],
        sig: *const [u8; SIG_SIZE],
    ) -> u64;
}

/// Verified boolean bridge over `sphincs_verify` for typed Rust callers (`proved_sphincs::verify_bytes`).
///
/// # Safety
/// Same buffer preconditions as `sphincs_verify`, plus at least `30,176` bytes of stack below the
/// entry stack pointer on x86-64 (`30,032` bytes on AArch64, 16-byte aligned), accounting for the
/// wrapper's 16-byte frame on top of `sphincs_verify`'s `30,160` / `30,016` byte frame.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sphincs_verify_bool(
    pk: *const [u8; PUB_KEY_SIZE],
    msg: *const [u8; MESSAGE_LEN],
    sig: *const [u8; SIG_SIZE],
) -> bool {
    // SAFETY: caller satisfies `sphincs_verify`'s contract.
    unsafe { sphincs_verify(pk, msg, sig) == 1 }
}

/// Verified C-ABI validation and dispatch bridge over `sphincs_verify` (`lpq_sphincs_verify`).
///
/// Checks `pk_len == 32`, `msg_len == 32`, `sig_len == 7740` and non-null pointers in the exact
/// order expected by `lpq_sphincs_verify` before calling `sphincs_verify`. Rejects invalid inputs
/// with codes `2..=7` without dereferencing any input pointer.
///
/// # Safety
/// When `pk_len == 32`, `msg_len == 32`, `sig_len == 7740`, and all three pointers are non-null,
/// `pk`, `msg`, and `sig` must satisfy `sphincs_verify`'s buffer preconditions and the caller must
/// provide at least `30,176` bytes of stack below the entry stack pointer on x86-64 (`30,032` bytes
/// on AArch64, 16-byte aligned; `16 + sphincsStackSize`). Otherwise the input pointers are never
/// dereferenced and no stack frame beyond the x86-64 return address is accessed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sphincs_verify_checked(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> i32 {
    if pk_len == 0 {
        return WRAPPER_ERR_PK_LEN;
    }
    if pk.is_null() {
        return WRAPPER_ERR_PK_NULL;
    }
    if pk_len != PUB_KEY_SIZE {
        return WRAPPER_ERR_PK_LEN;
    }
    if msg_len == 0 {
        return WRAPPER_ERR_MSG_LEN;
    }
    if msg.is_null() {
        return WRAPPER_ERR_MSG_NULL;
    }
    if msg_len != MESSAGE_LEN {
        return WRAPPER_ERR_MSG_LEN;
    }
    if sig_len == 0 {
        return WRAPPER_ERR_SIG_LEN;
    }
    if sig.is_null() {
        return WRAPPER_ERR_SIG_NULL;
    }
    if sig_len != SIG_SIZE {
        return WRAPPER_ERR_SIG_LEN;
    }
    // SAFETY: all lengths match and all pointers are non-null; caller satisfies `sphincs_verify`.
    if unsafe { sphincs_verify(pk.cast(), msg.cast(), sig.cast()) } == 1 {
        WRAPPER_OK
    } else {
        WRAPPER_ERR_VERIFY
    }
}

const XMSS_PUB_KEY_SIZE: usize = 36;
const XMSS_MESSAGE_LEN: usize = 36;
const XMSS_SIG_SIZE: usize = 1894;

unsafe extern "C" {
    fn xmss_verify(
        pk: *const [u8; XMSS_PUB_KEY_SIZE],
        msg: *const [u8; XMSS_MESSAGE_LEN],
        sig: *const [u8; XMSS_SIG_SIZE],
    ) -> u64;
}

/// Verified boolean bridge over `xmss_verify` for typed Rust callers.
///
/// # Safety
/// Same buffer preconditions as `xmss_verify`, plus at least `5,888` bytes of stack below the
/// entry stack pointer on x86-64 (`5,792` bytes on AArch64, 16-byte aligned), accounting for the
/// wrapper's 16-byte frame on top of `xmss_verify`'s `5,872` / `5,776` byte frame.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify_bool(
    pk: *const [u8; XMSS_PUB_KEY_SIZE],
    msg: *const [u8; XMSS_MESSAGE_LEN],
    sig: *const [u8; XMSS_SIG_SIZE],
) -> bool {
    // SAFETY: caller satisfies `xmss_verify`'s contract.
    unsafe { xmss_verify(pk, msg, sig) == 1 }
}

/// Verified C-ABI validation and dispatch bridge over `xmss_verify`.
///
/// Checks `pk_len == 36`, `msg_len == 36`, `sig_len == 1894` and non-null pointers, in the order
/// and with the codes of `sphincs_verify_checked`, before calling `xmss_verify`. Rejects invalid
/// inputs with codes `2..=7` without dereferencing any input pointer.
///
/// # Safety
/// When `pk_len == 36`, `msg_len == 36`, `sig_len == 1894`, and all three pointers are non-null,
/// `pk`, `msg`, and `sig` must satisfy `xmss_verify`'s buffer preconditions and the caller must
/// provide at least `5,888` bytes of stack below the entry stack pointer on x86-64 (`5,792` bytes
/// on AArch64, 16-byte aligned; `16 + xmssStackSize`). Otherwise the input pointers are never
/// dereferenced and no stack frame beyond the x86-64 return address is accessed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify_checked(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> i32 {
    if pk_len == 0 {
        return WRAPPER_ERR_PK_LEN;
    }
    if pk.is_null() {
        return WRAPPER_ERR_PK_NULL;
    }
    if pk_len != XMSS_PUB_KEY_SIZE {
        return WRAPPER_ERR_PK_LEN;
    }
    if msg_len == 0 {
        return WRAPPER_ERR_MSG_LEN;
    }
    if msg.is_null() {
        return WRAPPER_ERR_MSG_NULL;
    }
    if msg_len != XMSS_MESSAGE_LEN {
        return WRAPPER_ERR_MSG_LEN;
    }
    if sig_len == 0 {
        return WRAPPER_ERR_SIG_LEN;
    }
    if sig.is_null() {
        return WRAPPER_ERR_SIG_NULL;
    }
    if sig_len != XMSS_SIG_SIZE {
        return WRAPPER_ERR_SIG_LEN;
    }
    // SAFETY: all lengths match and all pointers are non-null; caller satisfies `xmss_verify`.
    if unsafe { xmss_verify(pk.cast(), msg.cast(), sig.cast()) } == 1 {
        WRAPPER_OK
    } else {
        WRAPPER_ERR_VERIFY
    }
}
