module

public import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Field.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Clmul
public meta import Bridge.NativeRustcVmArm.Code.Vm.Clmul

namespace NativeRustcVmArm.Field.Clmul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.Clmul

set_option Elab.async false

sym_block run_b0 := exec b0 (frameS 128)

end NativeRustcVmArm.Field.Clmul
