//! Thin verified FFI wrappers around `xmss_verify`, the leanXMSS counterparts of `wrapper.rs`.
//!
//! Compiled as its own pinned compilation unit (`asm/xmss-wrapper-{x86_64,aarch64}.s`), so that
//! `signatures-{x86_64,aarch64}.s` and `wrapper-{x86_64,aarch64}.s`, which
//! `bindings/proved_sphincs` assembles, remain bit-for-bit unchanged.

#![no_std]
#![no_builtins]

/// Return codes for `xmss_verify_checked`, those of `sphincs_verify_checked`.
pub const WRAPPER_OK: i32 = 0;
pub const WRAPPER_ERR_VERIFY: i32 = 1;
pub const WRAPPER_ERR_PK_NULL: i32 = 2;
pub const WRAPPER_ERR_PK_LEN: i32 = 3;
pub const WRAPPER_ERR_MSG_NULL: i32 = 4;
pub const WRAPPER_ERR_MSG_LEN: i32 = 5;
pub const WRAPPER_ERR_SIG_NULL: i32 = 6;
pub const WRAPPER_ERR_SIG_LEN: i32 = 7;

const XMSS_PUB_KEY_SIZE: usize = 40;
const XMSS_MESSAGE_LEN: usize = 40;
const XMSS_SIG_SIZE: usize = 2260;

unsafe extern "C" {
    fn xmss_verify(
        pk: *const [u8; XMSS_PUB_KEY_SIZE],
        msg: *const [u8; XMSS_MESSAGE_LEN],
        sig: *const [u8; XMSS_SIG_SIZE],
        leaf_index: u32,
    ) -> u64;
}

/// Verified boolean bridge over `xmss_verify` for typed Rust callers.
///
/// # Safety
/// Same buffer preconditions as `xmss_verify`, plus at least `16 + xmssStackSize` bytes of stack
/// below the entry stack pointer (16-byte aligned on AArch64), accounting for the wrapper's
/// 16-byte frame on top of `xmss_verify`'s frame.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify_bool(
    pk: *const [u8; XMSS_PUB_KEY_SIZE],
    msg: *const [u8; XMSS_MESSAGE_LEN],
    sig: *const [u8; XMSS_SIG_SIZE],
    leaf_index: u32,
) -> bool {
    // SAFETY: caller satisfies `xmss_verify`'s contract.
    unsafe { xmss_verify(pk, msg, sig, leaf_index) == 1 }
}

/// Verified C-ABI validation and dispatch bridge over `xmss_verify`.
///
/// Checks `pk_len == 40`, `msg_len == 40`, `sig_len == 2260` and non-null pointers, in the order
/// and with the codes of `sphincs_verify_checked`, before calling `xmss_verify`. Rejects invalid
/// inputs with codes `2..=7` without dereferencing any input pointer. `leaf_index`, the seventh
/// argument, is on the stack on x86-64.
///
/// # Safety
/// When `pk_len == 40`, `msg_len == 40`, `sig_len == 2260`, and all three pointers are non-null,
/// `pk`, `msg`, and `sig` must satisfy `xmss_verify`'s buffer preconditions and the caller must
/// provide at least `16 + xmssStackSize` bytes of stack below the entry stack pointer (16-byte
/// aligned on AArch64). Otherwise the input pointers are never dereferenced and no stack frame
/// beyond the x86-64 return address is accessed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify_checked(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
    leaf_index: u32,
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
    if unsafe { xmss_verify(pk.cast(), msg.cast(), sig.cast(), leaf_index) } == 1 {
        WRAPPER_OK
    } else {
        WRAPPER_ERR_VERIFY
    }
}
