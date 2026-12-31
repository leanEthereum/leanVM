module

public import NativeRustcVmArm.Rodata.Items.Basic
public import NativeRustcVm.Layout.FastForms

/-!
# The bytes of the program's data items: Forms

Each item's bytes in `Vm.rodata` are `Item.bytes`, the model's values laid out as rustc lays them.
-/

namespace NativeRustcVmArm.Rodata

open NativeRustcVm.Data
open NativeRustcArm (dataAt)

set_option Elab.async false

public theorem data_forms :
    dataAt (itemLabel .forms) Vm.rodata = some (Item.bytes .forms) := by
  decide +kernel

public theorem data_terms :
    dataAt (itemLabel .terms) Vm.rodata = some (Item.bytes .terms) := by
  rw [show Item.bytes .terms = termsFast.1.flatMap Term.bytes from by rw [← termsFast.2]; rfl]
  decide +kernel

end NativeRustcVmArm.Rodata
