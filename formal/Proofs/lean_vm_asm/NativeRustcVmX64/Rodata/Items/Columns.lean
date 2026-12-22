module

public import NativeRustcVmX64.Rodata.Items.Basic

/-!
# The bytes of the program's data items: Columns

Each item's bytes in `Vm.rodata` are `Item.bytes`, the model's values laid out as rustc lays them.
-/

namespace NativeRustcVmX64.Rodata

open NativeRustcVm.Data
open NativeRustcX64 (dataAt)

set_option Elab.async false

public theorem data_keccakSlot :
    dataAt (itemLabel .keccakSlot) Vm.rodata = some (Item.bytes .keccakSlot) := by
  native_decide

public theorem data_keccakVirtual :
    dataAt (itemLabel .keccakVirtual) Vm.rodata = some (Item.bytes .keccakVirtual) := by
  native_decide

public theorem data_keccakOutputWindows :
    dataAt (itemLabel .keccakOutputWindows) Vm.rodata = some (Item.bytes .keccakOutputWindows) := by
  native_decide

public theorem data_keccakInputWindows :
    dataAt (itemLabel .keccakInputWindows) Vm.rodata = some (Item.bytes .keccakInputWindows) := by
  native_decide

end NativeRustcVmX64.Rodata
