module

public import NativeRustcArm.Rodata.Names

public import Elf.Arm.Data
public import NativeRustcArm.Code.Xmss
public import NativeRustcArm.Spec.Keccak

/-!
# The round constants in rustc's data

`Common.rc_data`: the table rustc's assembly holds at `NativeRustcArm.roundConstantsLabel`, in the shared
functions' program (`Common.rodata`), is Keccak's round constants (`rcBytes`). So `rcTable`, that table, is
`rcBytes` (`rcTable_eq`), and a loader that puts it at its label meets `RcAt` (`RcAt.of_table`).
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

/-- The round constants in the leanXMSS program's data are Keccak's. -/
public theorem Xmss.rc_data : dataAt NativeRustcArm.roundConstantsLabel Xmss.rodata = some rcBytes := by
  decide +kernel

end NativeRustcArm
