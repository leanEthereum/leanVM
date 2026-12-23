module

public import NativeRustcVmX64.Field.Frame
public meta import NativeRustcVmX64.Field.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.EWSqIter
public meta import Bridge.NativeRustcVmX64.Code.Vm.EWSqIter

namespace NativeRustcVmX64.Field.EWSqIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.EWSqIter

@[expose] public section

abbrev callS : SState := init [72] [(.rsp, .ptr 0 8), (.r12, .ptr 0 8)]
abbrev copyBackS : SState := init [72, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
abbrev returnS : SState := init [72, 24, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 (frameS 64)
sym_block run_b1 := exec b1 (midS 64)
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 copyBackS
sym_block run_b4 := exec b4 returnS

end NativeRustcVmX64.Field.EWSqIter
