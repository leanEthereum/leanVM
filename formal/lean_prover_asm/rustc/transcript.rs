//! The prover's Fiat-Shamir state on caller memory: `crates/fiat_shamir_prover/src/state.rs`, compiled as it stands at
//! a scalar's three limbs, with `keccak256::keccak_f` and `formal/lean_sig_asm/rustc/mem.rs` in one LTO module.
//!
//! - `transcript_new(fs, iv, public_input)`: `FiatShamirState::new`.
//! - `transcript_observe(fs, x)`: `FiatShamirState::observe`.
//! - `transcript_sample(fs, out)`: `FiatShamirState::sample`.
//! - `transcript_absorb_nonce(fs, nonce)`: `FiatShamirState::absorb_nonce`, the step that ends a grind.

#![no_std]
#![no_builtins]

#[path = "../../lean_sig_asm/rustc/mem.rs"]
mod mem;
#[path = "../../../crates/fiat_shamir_prover/src/state.rs"]
mod state;

/// The state the entry points take: `size_of::<State>()` bytes, in the layout the pinned compiler gives it.
pub type State = state::FiatShamirState<[u64; 3]>;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    // SAFETY: trapping does not access memory or return.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("ud2", options(noreturn, nomem, nostack));
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("udf #0", options(noreturn, nomem, nostack));
    }
}

/// Permutes the 25 lanes at `a` by Keccak-f\[1600\]. With this second caller rustc keeps `keccak256::keccak_f` a
/// function of its own, the one `formal/lean_sig_asm` proves, which the other entry points call.
///
/// # Safety
/// `a` is non-null, aligned and writable over 25 words, does not wrap the address space, and is apart from the
/// callee's stack.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn transcript_keccak_f(a: *mut [u64; 25]) {
    // SAFETY: the caller supplies `a` holding 25 lanes, exclusively.
    keccak256::keccak_f(unsafe { &mut *a })
}

/// Seeds the state at `fs` from the words of `iv` and `public_input`.
///
/// # Safety
/// `fs` is non-null, aligned and writable over a `State`. `iv` and `public_input` are non-null, aligned and readable
/// over four words each, and either may overlap `fs`: both are read before `fs` is written. The three do not wrap the
/// address space, and `fs` is apart from the callee's stack.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn transcript_new(fs: *mut State, iv: *const [u64; 4], public_input: *const [u64; 4]) {
    // SAFETY: the caller supplies `iv` and `public_input` readable and `fs` writable, and both are read first.
    unsafe { fs.write(State::new(*iv, *public_input)) }
}

/// Absorbs the scalar whose limbs are at `x`. Traps if a grind's challenge waits.
///
/// # Safety
/// `fs` is non-null, aligned and holds a `State` that an entry point of this file wrote. `x` is non-null, aligned and
/// readable over three words. Neither wraps the address space, and `fs` is apart from `x` and from the callee's stack.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn transcript_observe(fs: *mut State, x: *const [u64; 3]) {
    // SAFETY: the caller supplies `fs` holding a `State`, exclusively, and `x` readable.
    unsafe { (*fs).observe(*x) }
}

/// Draws a challenge and writes its limbs at `out`.
///
/// # Safety
/// `fs` is non-null, aligned and holds a `State` that an entry point of this file wrote. `out` is non-null, aligned
/// and writable over three words. Neither wraps the address space, and the two are apart from each other and from the
/// callee's stack.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn transcript_sample(fs: *mut State, out: *mut [u64; 3]) {
    // SAFETY: the caller supplies `fs` holding a `State`, exclusively, and `out` writable and apart from it.
    unsafe { out.write((*fs).sample()) }
}

/// Binds the grinding nonce `nonce` and keeps the challenge its permutation draws. Traps if a grind's challenge waits.
///
/// # Safety
/// `fs` is non-null, aligned and holds a `State` that an entry point of this file wrote. It does not wrap the address
/// space and is apart from the callee's stack.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn transcript_absorb_nonce(fs: *mut State, nonce: u64) {
    // SAFETY: the caller supplies `fs` holding a `State`, exclusively.
    unsafe { (*fs).absorb_nonce(nonce) }
}
