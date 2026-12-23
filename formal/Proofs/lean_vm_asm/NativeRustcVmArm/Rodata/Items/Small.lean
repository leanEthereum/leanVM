module

public import NativeRustcVmArm.Rodata.Items.Basic

/-!
# The bytes of the program's data items: Small

Each item's bytes in `Vm.rodata` are `Item.bytes`, the model's values laid out as rustc lays them.
-/

namespace NativeRustcVmArm.Rodata

open NativeRustcVm.Data
open NativeRustcArm (dataAt)

set_option Elab.async false

public theorem data_zero :
    dataAt (itemLabel .zero) Vm.rodata = some (Item.bytes .zero) := by
  native_decide

public theorem data_yInv :
    dataAt (itemLabel .yInv) Vm.rodata = some (Item.bytes .yInv) := by
  native_decide

public theorem data_rmfeEmbed :
    dataAt (itemLabel .rmfeEmbed) Vm.rodata = some (Item.bytes .rmfeEmbed) := by
  native_decide

public theorem data_rmfeProject :
    dataAt (itemLabel .rmfeProject) Vm.rodata = some (Item.bytes .rmfeProject) := by
  native_decide

public theorem data_keccakRC :
    dataAt (itemLabel .keccakRC) Vm.rodata = some (Item.bytes .keccakRC) := by
  native_decide

public theorem data_keccakRho :
    dataAt (itemLabel .keccakRho) Vm.rodata = some (Item.bytes .keccakRho) := by
  native_decide

public theorem data_one :
    dataAt (itemLabel .one) Vm.rodata = some (Item.bytes .one) := by
  native_decide

public theorem data_perChallenge :
    dataAt (itemLabel .perChallenge) Vm.rodata = some (Item.bytes .perChallenge) := by
  native_decide

public theorem data_queryTable :
    dataAt (itemLabel .queryTable) Vm.rodata = some (Item.bytes .queryTable) := by
  native_decide

public theorem data_queryLevels :
    dataAt (itemLabel .queryLevels) Vm.rodata = some (Item.bytes .queryLevels) := by
  native_decide

end NativeRustcVmArm.Rodata
