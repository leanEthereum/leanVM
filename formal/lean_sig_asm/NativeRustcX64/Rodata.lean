module

public import NativeRustcX64.Spec.Keccak
public import NativeRustcX64.Code.Sphincs
public import NativeRustcX64.SphincsVerify.Basic

/-!
# The read-only data in rustc's programs

`Common.rc_data`: the table rustc's assembly holds at `NativeRustcX64.roundConstantsLabel`, in the shared
functions' program (`Common.rodata`), is Keccak's round constants (`rcBytes`). So `rcTable`, that table, is
`rcBytes` (`rcTable_eq`), and a loader that puts it at its label meets `RcAt` (`RcAt.of_table`).
`Sphincs.lh_data`: the table at `NativeRustcX64.layerHeightsLabel` in the leanSPHINCS program's data
(`Sphincs.rodata`) is `LAYER_HEIGHTS`' `lhBytes` (`Sphincs.lhTable_eq`).
The separate `GotAt` loader hypothesis supplies the reached symbols' addresses in ordinary-memory GOT
slots, pairwise `Apart` and `Apart` from the stack and the protected areas; these dynamically relocated
slots are not part of the static data above.
-/

namespace NativeRustcX64

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- The round constants in rustc's data are Keccak's. -/
public theorem Common.rc_data : dataAt NativeRustcX64.roundConstantsLabel NativeRustcX64.Common.rodata = some rcBytes := by
  decide +kernel

public theorem rcTable_eq : rcTable = rcBytes := tableAt_of_dataAt Common.rc_data

/-- A loader that put rustc's round-constants table at its label, apart from the stack, meets `RcAt`. -/
public theorem RcAt.of_table [Labels] {m : MachineData} {n : Nat} (hb : BytesAt m.dmem rcAddr rcTable)
    (hw : NoWrap rcAddr rcTable.length) (ha : Apart rcAddr rcTable.length (stackBelow m n) (n + 8)) :
    RcAt m n := by
  have hlen : rcTable.length = 192 := by rw [rcTable_eq]; decide +kernel
  rw [hlen] at hw ha
  exact ⟨rcTable_eq ▸ hb, hw, ha⟩

/-- The layer heights in rustc's leanSPHINCS data are `LAYER_HEIGHTS`. -/
public theorem Sphincs.lh_data :
    dataAt NativeRustcX64.layerHeightsLabel Sphincs.rodata = some SphincsVerifyProof.lhBytes := by
  decide +kernel

public theorem Sphincs.lhTable_eq :
    tableAt NativeRustcX64.layerHeightsLabel Sphincs.rodata = SphincsVerifyProof.lhBytes :=
  tableAt_of_dataAt Sphincs.lh_data

end NativeRustcX64
