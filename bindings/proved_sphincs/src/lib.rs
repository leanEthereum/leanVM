//! Internal bridge to the formally verified `lean_sphincs::verify` and `lean_xmss::verify`
//! assembly on Linux (`x86_64` and `aarch64`), falling back to safe Rust on other targets.
//!
//! The crate root is leanSPHINCS; [`xmss`] is leanXMSS.

use lean_sphincs::{MESSAGE_LEN, PUB_KEY_SIZE, SIG_SIZE};

const _: () = assert!(PUB_KEY_SIZE == 40);
const _: () = assert!(MESSAGE_LEN == 40);
const _: () = assert!(SIG_SIZE == 6772);

/// Whether this target links and runs the formally verified `sphincs_verify` and `xmss_verify`
/// assembly.
pub const USING_PROVED_ASM: bool = cfg!(proved_sphincs_asm);

/// Outcome of checking raw C-ABI pointer/length arguments and verifying a leanSPHINCS or leanXMSS
/// signature. The lengths named below are leanSPHINCS's; [`xmss::verify_raw`] checks leanXMSS's
/// (40, 40 and 2260 bytes).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RawVerifyResult {
    /// All pointers were non-null and all lengths matched, and the signature verified. The caller
    /// supplies readability and lifetime under the safety contract of [`verify_raw`].
    Valid,
    /// All pointers were non-null and all lengths matched, and the signature did not verify. The
    /// caller supplies readability and lifetime under the safety contract of [`verify_raw`].
    InvalidSignature,
    /// The public key pointer was null with a non-zero length.
    PkNull,
    /// The public key length was not `PUB_KEY_SIZE` (40 bytes).
    PkLen,
    /// The message pointer was null with a non-zero length.
    MsgNull,
    /// The message length was not `MESSAGE_LEN` (40 bytes).
    MsgLen,
    /// The signature pointer was null with a non-zero length.
    SigNull,
    /// The signature length was not `SIG_SIZE` (6772 bytes).
    SigLen,
}

#[cfg(proved_sphincs_asm)]
extern "C" {
    #[link_name = "__leanvm_proved_sphincs_verify_bool"]
    fn sphincs_verify_bool(
        pk: *const [u8; PUB_KEY_SIZE],
        msg: *const [u8; MESSAGE_LEN],
        sig: *const [u8; SIG_SIZE],
    ) -> bool;

    #[link_name = "__leanvm_proved_sphincs_verify_checked"]
    fn sphincs_verify_checked(
        pk: *const u8,
        pk_len: usize,
        msg: *const u8,
        msg_len: usize,
        sig: *const u8,
        sig_len: usize,
    ) -> i32;
}

/// Verifies a leanSPHINCS signature over raw public key, message, and signature bytes.
///
/// On Linux (`x86_64` and `aarch64`), this calls the formally verified `sphincs_verify_bool`
/// wrapper, which requires at least `20,048` bytes of stack below the entry stack pointer on
/// x86-64 (`19,904` bytes on `AArch64`; `16 + sphincsStackSize`).
#[must_use]
pub fn verify_bytes(
    pk: &[u8; PUB_KEY_SIZE],
    msg: &[u8; MESSAGE_LEN],
    sig: &[u8; SIG_SIZE],
) -> bool {
    #[cfg(proved_sphincs_asm)]
    {
        // SAFETY: `pk`, `msg`, and `sig` are non-null pointers to 40, 40, and 6772 readable
        // bytes respectively. `sphincs_verify_bool` requires at least 20,048 bytes of stack on
        // x86-64 (19,904 bytes on AArch64); standard OS thread stacks provide megabytes with a
        // guard page (callers on tiny custom stacks without a guard page must reserve that much).
        // `sphincs_verify_bool` forwards the buffers to `sphincs_verify` and returns a boolean.
        unsafe { sphincs_verify_bool(pk, msg, sig) }
    }
    #[cfg(not(proved_sphincs_asm))]
    {
        let pk = lean_sphincs::LeanSphincsPublicKey::from_bytes(pk);
        let sig = lean_sphincs::LeanSphincsSignature::from_bytes(sig);
        lean_sphincs::verify(&pk, msg, &sig)
    }
}

/// Checks raw C-ABI pointer/length arguments and verifies a leanSPHINCS signature via the
/// formally verified `sphincs_verify_checked` wrapper on Linux (`x86_64` and `aarch64`).
///
/// # Safety
/// When `pk_len == 40`, `msg_len == 40`, `sig_len == 6772`, and all three pointers are non-null,
/// `pk`, `msg`, and `sig` must point to 40, 40, and 6772 readable bytes respectively, which stay
/// unchanged until the call returns (no other thread writes them), on every target. Otherwise the
/// input pointers are never dereferenced.
///
/// On Linux the caller must also provide at least `20,048` bytes of stack below the entry stack
/// pointer on x86-64 (`19,904` bytes on `AArch64`; `16 + sphincsStackSize`), and each of the three
/// buffers, as the proof of the Linux verifier assumes besides their being unchanged:
/// - does not wrap around the end of the address space;
/// - does not overlap that stack region below the entry stack pointer.
#[must_use]
pub unsafe fn verify_raw(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> RawVerifyResult {
    #[cfg(proved_sphincs_asm)]
    {
        // SAFETY: `sphincs_verify_checked` dereferences the pointers only after its own null and
        // length checks pass; then the `# Safety` contract of this function makes them point to
        // readable buffers of those lengths that stay unchanged, provides the stack it needs and
        // upholds the two other premises of its proof.
        match unsafe { sphincs_verify_checked(pk, pk_len, msg, msg_len, sig, sig_len) } {
            0 => RawVerifyResult::Valid,
            1 => RawVerifyResult::InvalidSignature,
            2 => RawVerifyResult::PkNull,
            3 => RawVerifyResult::PkLen,
            4 => RawVerifyResult::MsgNull,
            5 => RawVerifyResult::MsgLen,
            6 => RawVerifyResult::SigNull,
            _ => RawVerifyResult::SigLen,
        }
    }
    #[cfg(not(proved_sphincs_asm))]
    {
        if pk_len == 0 {
            return RawVerifyResult::PkLen;
        }
        if pk.is_null() {
            return RawVerifyResult::PkNull;
        }
        if pk_len != PUB_KEY_SIZE {
            return RawVerifyResult::PkLen;
        }
        if msg_len == 0 {
            return RawVerifyResult::MsgLen;
        }
        if msg.is_null() {
            return RawVerifyResult::MsgNull;
        }
        if msg_len != MESSAGE_LEN {
            return RawVerifyResult::MsgLen;
        }
        if sig_len == 0 {
            return RawVerifyResult::SigLen;
        }
        if sig.is_null() {
            return RawVerifyResult::SigNull;
        }
        if sig_len != SIG_SIZE {
            return RawVerifyResult::SigLen;
        }
        // SAFETY: the checks above found each pointer non-null with exactly the array's length, and
        // the `# Safety` contract of this function makes those bytes readable and unchanged for the
        // call; `[u8; N]` has alignment 1, so any non-null pointer is aligned for it.
        let pk_arr = unsafe { &*pk.cast::<[u8; PUB_KEY_SIZE]>() };
        // SAFETY: as for `pk_arr`, with `msg_len == MESSAGE_LEN`.
        let msg_arr = unsafe { &*msg.cast::<[u8; MESSAGE_LEN]>() };
        // SAFETY: as for `pk_arr`, with `sig_len == SIG_SIZE`.
        let sig_arr = unsafe { &*sig.cast::<[u8; SIG_SIZE]>() };
        if verify_bytes(pk_arr, msg_arr, sig_arr) {
            RawVerifyResult::Valid
        } else {
            RawVerifyResult::InvalidSignature
        }
    }
}

/// leanXMSS: the formally verified `xmss_verify` wrappers on Linux, and the Rust verifier elsewhere.
pub mod xmss {
    use super::RawVerifyResult;
    use lean_xmss::{LeafIndex, MESSAGE_LEN, PUB_KEY_SIZE, SIG_SIZE};

    const _: () = assert!(PUB_KEY_SIZE == 40);
    const _: () = assert!(MESSAGE_LEN == 40);
    const _: () = assert!(SIG_SIZE == 2260);

    #[cfg(proved_sphincs_asm)]
    extern "C" {
        #[link_name = "__leanvm_proved_xmss_verify_bool"]
        fn xmss_verify_bool(
            pk: *const [u8; PUB_KEY_SIZE],
            msg: *const [u8; MESSAGE_LEN],
            sig: *const [u8; SIG_SIZE],
            leaf_index: LeafIndex,
        ) -> bool;

        #[link_name = "__leanvm_proved_xmss_verify_checked"]
        fn xmss_verify_checked(
            pk: *const u8,
            pk_len: usize,
            msg: *const u8,
            msg_len: usize,
            sig: *const u8,
            sig_len: usize,
            leaf_index: LeafIndex,
        ) -> i32;
    }

    /// Verifies a leanXMSS signature over raw public key, message, and signature bytes, made at
    /// `leaf_index`.
    ///
    /// On Linux (`x86_64` and `aarch64`), this calls the formally verified `xmss_verify_bool`
    /// wrapper, which requires at least `7,344` bytes of stack below the entry stack pointer on
    /// x86-64 (`7,216` bytes on `AArch64`; `16 + xmssStackSize`).
    #[must_use]
    pub fn verify_bytes(
        pk: &[u8; PUB_KEY_SIZE],
        msg: &[u8; MESSAGE_LEN],
        sig: &[u8; SIG_SIZE],
        leaf_index: LeafIndex,
    ) -> bool {
        #[cfg(proved_sphincs_asm)]
        {
            // SAFETY: `pk`, `msg`, and `sig` are non-null pointers to 40, 40, and 2260 readable
            // bytes respectively. `xmss_verify_bool` requires at least 7,344 bytes of stack on
            // x86-64 (7,216 bytes on AArch64); standard OS thread stacks provide megabytes with a
            // guard page (callers on tiny custom stacks without a guard page must reserve that
            // much). `xmss_verify_bool` forwards the buffers to `xmss_verify` and returns a boolean.
            unsafe { xmss_verify_bool(pk, msg, sig, leaf_index) }
        }
        #[cfg(not(proved_sphincs_asm))]
        {
            let pk = lean_xmss::LeanXmssPublicKey::from_bytes(pk);
            let sig = lean_xmss::LeanXmssSignature::from_bytes(leaf_index, sig);
            lean_xmss::verify(&pk, msg, &sig)
        }
    }

    /// Checks raw C-ABI pointer/length arguments and verifies a leanXMSS signature, made at
    /// `leaf_index`, via the formally verified `xmss_verify_checked` wrapper on Linux (`x86_64`
    /// and `aarch64`).
    ///
    /// # Safety
    /// When `pk_len == 40`, `msg_len == 40`, `sig_len == 2260`, and all three pointers are
    /// non-null, `pk`, `msg`, and `sig` must point to 40, 40, and 2260 readable bytes respectively,
    /// which stay unchanged until the call returns (no other thread writes them), on every target.
    /// Otherwise the input pointers are never dereferenced.
    ///
    /// On Linux the caller must also provide at least `7,344` bytes of stack below the entry stack
    /// pointer on x86-64 (`7,216` bytes on `AArch64`; `16 + xmssStackSize`), and each of the three
    /// buffers, as the proof of the Linux verifier assumes besides their being unchanged:
    /// - does not wrap around the end of the address space;
    /// - does not overlap that stack region below the entry stack pointer.
    #[must_use]
    pub unsafe fn verify_raw(
        pk: *const u8,
        pk_len: usize,
        msg: *const u8,
        msg_len: usize,
        sig: *const u8,
        sig_len: usize,
        leaf_index: LeafIndex,
    ) -> RawVerifyResult {
        #[cfg(proved_sphincs_asm)]
        {
            // SAFETY: `xmss_verify_checked` dereferences the pointers only after its own null and
            // length checks pass; then the `# Safety` contract of this function makes them point
            // to readable buffers of those lengths that stay unchanged, provides the stack it
            // needs and upholds the two other premises of its proof.
            match unsafe { xmss_verify_checked(pk, pk_len, msg, msg_len, sig, sig_len, leaf_index) } {
                0 => RawVerifyResult::Valid,
                1 => RawVerifyResult::InvalidSignature,
                2 => RawVerifyResult::PkNull,
                3 => RawVerifyResult::PkLen,
                4 => RawVerifyResult::MsgNull,
                5 => RawVerifyResult::MsgLen,
                6 => RawVerifyResult::SigNull,
                _ => RawVerifyResult::SigLen,
            }
        }
        #[cfg(not(proved_sphincs_asm))]
        {
            if pk_len == 0 {
                return RawVerifyResult::PkLen;
            }
            if pk.is_null() {
                return RawVerifyResult::PkNull;
            }
            if pk_len != PUB_KEY_SIZE {
                return RawVerifyResult::PkLen;
            }
            if msg_len == 0 {
                return RawVerifyResult::MsgLen;
            }
            if msg.is_null() {
                return RawVerifyResult::MsgNull;
            }
            if msg_len != MESSAGE_LEN {
                return RawVerifyResult::MsgLen;
            }
            if sig_len == 0 {
                return RawVerifyResult::SigLen;
            }
            if sig.is_null() {
                return RawVerifyResult::SigNull;
            }
            if sig_len != SIG_SIZE {
                return RawVerifyResult::SigLen;
            }
            // SAFETY: the checks above found each pointer non-null with exactly the array's length,
            // and the `# Safety` contract of this function makes those bytes readable and unchanged
            // for the call; `[u8; N]` has alignment 1, so any non-null pointer is aligned for it.
            let pk_arr = unsafe { &*pk.cast::<[u8; PUB_KEY_SIZE]>() };
            // SAFETY: as for `pk_arr`, with `msg_len == MESSAGE_LEN`.
            let msg_arr = unsafe { &*msg.cast::<[u8; MESSAGE_LEN]>() };
            // SAFETY: as for `pk_arr`, with `sig_len == SIG_SIZE`.
            let sig_arr = unsafe { &*sig.cast::<[u8; SIG_SIZE]>() };
            if verify_bytes(pk_arr, msg_arr, sig_arr, leaf_index) {
                RawVerifyResult::Valid
            } else {
                RawVerifyResult::InvalidSignature
            }
        }
    }
}
