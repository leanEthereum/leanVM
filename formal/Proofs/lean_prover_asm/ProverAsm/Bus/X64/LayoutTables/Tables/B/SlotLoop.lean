module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Slot0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Slot1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Slot2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Slot3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.ResS
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Msg0
import ProverAsm.Heavy

/-!
# `tables`' phase B: the value slot cells' loop

`slotLoop`: the four value slot cells, from the loop's head `slotH 0` to the output loop's head `kH 0`, through
`three`'s `malloc(32)` (`vM_step`, `vB_step`); KECCAK's `Flushes` `flOut 0 = flSlot 4`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The value slot cells' loop**, from `slotH 0` to `kH 0`: KECCAK's `Flushes` `flOut 0`, `three` filled. -/
theorem slotLoop (hp : Placed code k) {Sv Sr Sf Sp Sm Sd : Nat} (hvc : ValueColumnSpec Sv) (hSv : Sv + 2064 ≤ S)
    (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (slotH 0) (GFacts rt σ0 m0 12 (rBM 13) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (kH 0) (FS rt σ0 m0 (rBK 0) [] [(120, 32)] (fun _ => True) 12) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (slot0_step hp hvc hSv hmal hSr hfree hSf hprod hSp hmem hSm hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (slot1_step hp hvc hSv hmal hSr hfree hSf hprod hSp hmem hSm hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (slot2_step hp hvc hSv hmal hSr hfree hSf hprod hSp hmem hSm hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (slot3_step hp hvc hSv hmal hSr hfree hSf hprod hSp hmem hSm hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (vM_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact (vB_step hp hpre hS hA).mono fun _ h => .inr h

end

end

#guard_axioms slotLoop

end ProverAsm.Bus.X64.LayoutTables.Tables
