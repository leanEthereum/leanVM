//! Internal bridge to the formally verified leanVM verifier assembly (`leanvm_verify`).
//! It builds only for 64-bit little-endian Linux `x86_64` and `aarch64`: on other targets
//! `lean-pq` does not depend on it and runs `crates/verifier`.

#[cfg(not(proved_vm_asm))]
compile_error!("proved-vm builds only for 64-bit little-endian Linux x86_64 and aarch64");

/// Whether this target links and runs the formally verified `leanvm_verify` assembly.
pub const USING_PROVED_ASM: bool = cfg!(proved_vm_asm);

/// The words of the working area `leanvm_verify` needs.
pub const WORK_WORDS: usize = native_vm::WORK_WORDS;

/// A program's prepared words, which only [`prepare`] makes: the theorems about `leanvm_verify`
/// assume them.
#[derive(Debug)]
pub struct Prepared(Vec<u64>);

/// The prepared program of a stacked bytecode, which [`verify_execution`] takes: its Fiat-Shamir IV,
/// its word count and its blocks (`formal/lean_vm_asm/rustc/vm/src/program.rs`). Prepare a program
/// once and verify many proofs of it.
#[must_use]
pub fn prepare(bytecode: &[u64]) -> Prepared {
    Prepared(native_vm::prepare(bytecode))
}

extern "C" {
    #[link_name = "__leanvm_proved_vm_verify"]
    fn leanvm_verify(ctx: *mut u64) -> u64;
}

/// Whether `proof` is a valid execution proof of the program `prepared` (from [`prepare`]) with the
/// public input `public_input`: `verifier::verify_execution` on the program's bytecode.
///
/// Runs the formally verified `leanvm_verify` assembly on a working area of [`WORK_WORDS`] words it
/// allocates.
#[must_use]
pub fn verify_execution(prepared: &Prepared, public_input: &[u8; 32], proof: &[u8]) -> bool {
    let mut work = vec![0u64; WORK_WORDS];
    let limb = |k: usize| {
        let mut bytes = [0; 8];
        bytes.copy_from_slice(&public_input[8 * k..8 * k + 8]);
        u64::from_le_bytes(bytes)
    };
    let mut ctx: [u64; 10] = [
        proof.as_ptr() as u64,
        proof.len() as u64,
        prepared.0.as_ptr() as u64,
        prepared.0.len() as u64,
        limb(0),
        limb(1),
        limb(2),
        limb(3),
        work.as_mut_ptr() as u64,
        work.len() as u64,
    ];
    // SAFETY: `ctx` is 10 aligned, readable words: the proof's and the program's addresses and
    // counts, borrowed slices readable over them that stay unchanged for the call; the public
    // input; and the working area, a `Vec` this call owns, writable and initialized over its
    // `WORK_WORDS` words. The three areas and `ctx` are distinct allocations, so none overlaps
    // another or the verifier's own data, as `leanvm_verify` requires; it checks the counts and
    // alignments itself.
    unsafe { leanvm_verify(ctx.as_mut_ptr()) == 1 }
}
