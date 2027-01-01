//! leanVM's verifier, proof bytes to verdict, for rustc to compile to x86-64 and AArch64 assembly:
//! `no_std`, no allocation, no dependency. `leanvm_verify(ctx)` returns `1` exactly when
//! `crates/verifier`'s `verify_execution` accepts the proof, else `0`. Like it, it takes the program
//! prepared once ([`prepare`], `crates/verifier`'s `Bytecode::new`).
//!
//! Each module mirrors a module of the model (`NativeVm/Model/*.lean`), function for function, with
//! its names, order and constants; an `Array` of the model is a fixed-capacity buffer in the
//! caller's working area or on the stack, and a step past a capacity rejects. The model's `none` is
//! `None`.
//!
//! The assembly is proved function by function (`NativeRustcVm{Arm,X64}`), so every function says
//! whether it stays one: `#[inline(never)]` on each but the few-instruction helpers, which are
//! `#[inline(always)]` (in particular `kmul` and `EW::mul` are one copy each of the carry-less
//! arithmetic). Every struct is `#[repr(C)]`, so that its fields' offsets are its declaration's.

#![no_std]
#![no_builtins]

#[cfg(not(target_os = "none"))]
extern crate alloc;

mod buf;
mod bus;
mod data;
mod field;
mod gkr;
mod keccak;
mod keccak_gkr;
mod layout;
#[cfg(target_os = "none")]
mod mem;
mod program;
mod ring_switch;
mod stack;
mod tables;
mod transcript;
mod verify;
mod whir;

use program::Program;
use verify::{Work, verify};

#[cfg(not(target_os = "none"))]
pub use program::prepare;

/// The working area's ABI size (`VmAsm.Statement.workWords`): the size of `Work` in words, rounded up to a multiple
/// of 1000.
pub const WORK_WORDS: usize = 129000;
const _: () = assert!(size_of::<Work>() <= WORK_WORDS * size_of::<u64>());

/// The context's words the verifier reads.
const CTX_WORDS: usize = 10;

/// `leanvm_verify(ctx)`: `1` when the proof verifies, else `0`.
///
/// # Safety
///
/// `ctx` must be non-null, 8-byte aligned, and readable over its first 10 words: words `0`, `1` the
/// proof's address and byte count, `2`, `3` the prepared program's words' address and count
/// (`prepare`'s of the bytecode, which the verifier trusts), `4 .. 7` the
/// public input, `8`, `9` the working area's address and word count. Every area must be readable
/// over its count, with no address-space wrapping. The working area must also be writable and
/// initialized over its count (Rust references require initialized integer memory), and apart from
/// the proof, the program and the context. The context and areas, including empty-area pointers,
/// neither overlap nor point into the verifier's own static data or GOT entries; regions from the
/// caller's allocations or statics always satisfy this.
/// The area counts and alignments (other than `ctx` itself) are checked here.
/// Like `verifyWith` (`formal/Spec/Verifier/Lib.lean`), this entry point does not check
/// `is_valid_encoding_of_a_leanisa_program`; callers on untrusted bytecode must validate it
/// externally to match `crates/verifier::Bytecode::new`.
#[cfg_attr(target_os = "none", unsafe(no_mangle))]
// Let Rust callers emit the hosted entry without retaining a second verifier in the bindings' archive.
#[cfg_attr(not(target_os = "none"), inline)]
pub unsafe extern "C" fn leanvm_verify(ctx: *mut u64) -> u64 {
    // SAFETY: the caller's contract, the context's first words readable.
    let c: [u64; CTX_WORDS] = unsafe { core::ptr::read(ctx as *const [u64; CTX_WORDS]) };
    let [proof, l, program, n, p0, p1, p2, p3, work, work_n] = c;
    let (l, n) = (l as usize, n as usize);
    let aligned = |a: u64| a != 0 && a % 8 == 0;
    // Reject sizes outside the verifier's supported bounds.
    if l as u64 >= 1 << 32
        || n as u64 >= 1 << 32
        || (work_n as usize) < WORK_WORDS
        || !aligned(work)
        || !aligned(program)
        || (l > 0 && proof == 0)
    {
        return 0;
    }
    // SAFETY: the areas are the caller's, of the sizes checked above, the program aligned; both
    // are only read.
    let (proof, program) = unsafe {
        (
            if l > 0 {
                core::slice::from_raw_parts(proof as *const u8, l)
            } else {
                &[][..]
            },
            core::slice::from_raw_parts(program as *const u64, n),
        )
    };
    let Some(program) = Program::new(program) else { return 0 };
    // SAFETY: the working area holds `WORK_WORDS` aligned words, apart from the proof and the
    // program, every bit pattern a value of `Work`'s integer fields.
    let w = unsafe { &mut *(work as *mut Work) };
    u64::from(verify(program, &[p0, p1, p2, p3], proof, w))
}

#[cfg(target_os = "none")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    // SAFETY: aborting does not access memory or return.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("ud2", options(noreturn, nomem, nostack));
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("udf #0", options(noreturn, nomem, nostack));
    }
}
