module

public import NativeRustcVmX64.Field.Frame
public meta import NativeRustcVmX64.Field.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare
public meta import Bridge.NativeRustcVmX64.Code.Vm.EWSquare

namespace NativeRustcVmX64.Field.EWSquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EWSquare

@[expose] public section

abbrev entryS : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rsi, .ptr 1 0)]
abbrev limbS : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
abbrev returnS : SState := init [56, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 limbS
sym_block run_b2 := exec b2 limbS
sym_block run_b3 := exec b3 returnS

end NativeRustcVmX64.Field.EWSquare
