module

public import ProverAsm.Runtime.LibcWitness.Common
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# `Once::call`'s blocks, run by the symbolic executor

The test of the `Once` word (region 0, at RDI) from `sOc0`, the load of the vtable's `call_mut`
word (region 0, 32 bytes above RDX) from `sOc1`, the store of `0` to the word from `sOc0`, and the
`retq` from `sRet`. The tail call (`dr3`, `jmpq *%rax`) is stepped by Kraken's semantics.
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
sym_block e_oc2 := exec oc2 sOc0
sym_block e_oc4 := exec oc4 sRet

end

end ProverAsm.Runtime.LibcWitness
