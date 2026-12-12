module

public import NativeRustcVmX64.Field.Frame
public meta import NativeRustcVmX64.Field.Frame
public import NativeRustcVmX64.Code.Vm.EWSquare
public meta import NativeRustcVmX64.Code.Vm.EWSquare

/-!
# `EW::square`'s blocks, run by the symbolic executor (x86-64)

The prologue `b0` from `frameS 32` (its three pushes and its calls' slot, ending in the first
`call ksquare`), `b1` (the second `call ksquare`, limb `1`), and the epilogue `b2` from `midS 32`,
which xors the squares into RAX and multiplies limb `1`'s by `x` into RDX.
-/

namespace NativeRustcVmX64.Field.EWSquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.EWSquare

set_option Elab.async false

sym_block run_b0 := exec b0 (frameS 32)
sym_block run_b1 := exec b1 (midS 32)
sym_block run_b2 := exec b2 (midS 32)

end NativeRustcVmX64.Field.EWSquare
