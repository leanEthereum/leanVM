module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell4
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell5
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell6
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell7
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell8
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell9
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell10
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell11
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cell12
import ProverAsm.Heavy

/-!
# `tables`' phase B: the message cells' loop

`msgLoop`: the thirteen message and capacity cells, from the loop's head `mH 0` to the value slot cells' loop
head `slotH 0`; KECCAK's `Flushes` `flMsg 13`.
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

/-- **The message cells' loop**, from `mH 0` to `slotH 0`: KECCAK's `Flushes` `flMsg 13`. -/
theorem msgLoop (hp : Placed code k) {Sl Sr Sp Sm Sd : Nat} (hlimb : KeccakLimbSpec rt Sl)
    (hSl : keccakLimbStack Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (mH 0) (GFacts rt σ0 m0 12 (rBM 0) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (slotH 0) (GFacts rt σ0 m0 12 (rBM 13) []) g' st') st := by
  refine Eventually.bind (msg0_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg1_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg2_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg3_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg4_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg5_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg6_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg7_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg8_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg9_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg10_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (msg11_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact msg12_step hp hlimb hSl hmal hSr hprod hSp hmem hSm hdrop hSd hpre hA

end

end

#guard_axioms msgLoop

end ProverAsm.Bus.X64.LayoutTables.Tables
