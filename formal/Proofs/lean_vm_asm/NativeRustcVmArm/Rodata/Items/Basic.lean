module

public import NativeRustcVmArm.Rodata
public import Bridge.Elf.ElfWitness
public import Bridge.NativeRustcVmArm.Code.Vm
public import Bridge.Elf.Arm.Data
public meta import Bridge.NativeRustcVmArm.Code.Vm
public meta import NativeRustcVm.Rodata
public meta import NativeRustcVmArm.Rodata

/-!
# The data labels of the program

The read-only data `Vm.rodata` holds exactly the items' labels (`labels_rodata`); their bytes are
read by `NativeRustcArm.dataAt`.
-/

namespace NativeRustcVmArm.Rodata

open NativeRustcVm.Data

set_option Elab.async false

/-- The read-only data's labels are the items', in order. -/
public theorem labels_rodata : NativeRustc.ElfWitness.progLabels Vm.rodata = Item.all.map itemLabel := by
  native_decide

end NativeRustcVmArm.Rodata
