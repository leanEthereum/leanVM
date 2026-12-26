module

public import ProverAsm.Runtime.LibcWitness.Common
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# `Once::call`'s blocks, run by the symbolic executor

The test of the `Once` word (region 0, at RDI) from `sOc0`, the load of the vtable's `call_mut`
word (region 0, 32 bytes above RDX) from `sOc1`, and the `retq` from `sRet`. The two stores to the word, the frame and the
call are stepped one instruction at a time (`Steps.lean`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

@[expose] public section

set_option Elab.async false

/-- The `Once` word (region 0), at RDI. -/
def sOc0 : SState := init [4] [(.rdi, .ptr 0 0)]

/-- The vtable's `call_mut` word (region 0), 32 bytes above RDX. -/
def sOc1 : SState := init [8] [(.rdx, .ptr 0 (-32))]

sym_block e_oc0 := exec oc0 sOc0
sym_block e_oc1 := exec oc1 sOc1
sym_block e_oc4 := exec oc4 sRet

end

end ProverAsm.Runtime.LibcWitness
