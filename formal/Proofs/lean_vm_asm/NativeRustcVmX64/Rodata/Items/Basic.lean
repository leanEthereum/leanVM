module

public import NativeRustcVmX64.Rodata
public import Bridge.Elf.ElfWitness
public import Bridge.NativeRustcVmX64.Code.Vm
public import Bridge.Elf.X64.Data
public meta import NativeRustcVmX64.Rodata
public meta import Bridge.NativeRustcVmX64.Code.Vm
public meta import Bridge.Elf.ElfWitness

/-!
# The data labels of the program

The read-only data `Vm.rodata` holds exactly the items' labels (`labels_rodata`); their bytes are
read by `NativeRustcX64.dataAt`.
-/

namespace NativeRustcVmX64.Rodata

open NativeRustcVm.Data

set_option Elab.async false

/-- The read-only data's labels are the items', in order. -/
public theorem labels_rodata : NativeRustc.ElfWitness.progLabels Vm.rodata = Item.all.map itemLabel := by
  native_decide

end NativeRustcVmX64.Rodata
