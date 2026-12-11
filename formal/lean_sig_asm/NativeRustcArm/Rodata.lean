module

public import NativeRustcArm.Spec.Keccak
public import NativeRustcArm.Code.Sphincs
public import NativeRustcArm.SphincsVerify.Basic

/-!
# The read-only data in rustc's programs

`Common.rc_data`: the table rustc's assembly holds at `NativeRustcArm.roundConstantsLabel`, in the shared
functions' program (`Common.rodata`), is Keccak's round constants (`rcBytes`). So `rcTable`, that table, is
`rcBytes` (`rcTable_eq`), and a loader that puts it at its label meets `RcAt` (`RcAt.of_table`).
`Sphincs.lh_data`: the table at `NativeRustcArm.layerHeightsLabel` in the leanSPHINCS program's data
(`Sphincs.rodata`) is `LAYER_HEIGHTS`' `lhBytes` (`Sphincs.lhTable_eq`).
-/

namespace NativeRustcArm

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- The round constants in rustc's data are Keccak's. -/
public theorem Common.rc_data : dataAt NativeRustcArm.roundConstantsLabel NativeRustcArm.Common.rodata = some rcBytes := by
  decide +kernel

public theorem rcTable_eq : rcTable = rcBytes := tableAt_of_dataAt Common.rc_data

/-- A loader that put rustc's round-constants table at its label, apart from the stack, meets `RcAt`. -/
public theorem RcAt.of_table [Labels] {m : MachineData} {n : Nat} (hb : BytesAt m.dmem rcAddr rcTable)
    (hw : NoWrap rcAddr rcTable.length) (ha : Apart rcAddr rcTable.length (stackBelow m n) n) :
    RcAt m n := by
  have hlen : rcTable.length = 192 := by rw [rcTable_eq]; decide +kernel
  rw [hlen] at hw ha
  exact ⟨rcTable_eq ▸ hb, hw, ha⟩

/-- The layer heights in rustc's leanSPHINCS data are `LAYER_HEIGHTS`. -/
public theorem Sphincs.lh_data :
    dataAt NativeRustcArm.layerHeightsLabel Sphincs.rodata = some SphincsVerifyProof.lhBytes := by
  decide +kernel

public theorem Sphincs.lhTable_eq :
    tableAt NativeRustcArm.layerHeightsLabel Sphincs.rodata = SphincsVerifyProof.lhBytes :=
  tableAt_of_dataAt Sphincs.lh_data

end NativeRustcArm
