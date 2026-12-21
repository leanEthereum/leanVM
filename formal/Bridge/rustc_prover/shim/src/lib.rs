//! The `x86v3clmul` tier of the prover, behind two C entry points: what `../build.sh` compiles to the pinned assembly.
//! Each entry reads its Rust arguments through one pointer and writes its Rust result through another, so the
//! assembly holds the tier's `cpu::prove` and `cpu::execute` with the code they reach and nothing else.

use isa::Program;
use lean_vm_core::cpu::{self, ExecError, Execution, ProveError};
use primitives::field::F192;

/// The arguments of [`cpu::prove`] and, but for `log_inv_rate`, of [`cpu::execute`].
pub struct Args<'a> {
    pub program: &'a Program,
    pub witness: &'a [(String, Vec<Vec<F192>>)],
    pub public_input: [F192; 2],
    pub log_inv_rate: usize,
}

/// [`cpu::prove`] on `*args`, written to `*out`.
///
/// # Safety
/// `args` points to a valid [`Args`]; `out` is valid for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leanvm_prover_prove(
    args: *const Args<'_>,
    out: *mut Result<(Vec<u8>, isa::Stats), ProveError>,
) {
    // SAFETY: the caller's contract.
    unsafe {
        let a = &*args;
        out.write(cpu::prove(a.program, a.witness, a.public_input, a.log_inv_rate));
    }
}

/// [`cpu::execute`] on `*args`, written to `*out`.
///
/// # Safety
/// `args` points to a valid [`Args`]; `out` is valid for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leanvm_prover_execute(args: *const Args<'_>, out: *mut Result<Execution, ExecError>) {
    // SAFETY: the caller's contract.
    unsafe {
        let a = &*args;
        out.write(cpu::execute(a.program, a.witness, a.public_input));
    }
}
