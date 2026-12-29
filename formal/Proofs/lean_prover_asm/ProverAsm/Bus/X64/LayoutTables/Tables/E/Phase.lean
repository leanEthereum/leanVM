module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.MemCols

/-!
# `tables`' phase E, its steps in order

`phaseE1`: from `eD` (phase D done) to `eMC`, SET's `Flushes` done (`flushesSetRs`, `flMCE_eq`): `named(SET_COLUMNS)`,
the two `cols`, `state_step(pc, fp)`, the operands and `bytecode`, `memory_cols(prod(fp, o, 0), cnt, &k)`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn Sc Sl Sd Sb Sm : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Phase E to SET's `Flushes`**, from `eD` to `eMC`: SET's columns, its `Flushes` done. -/
theorem phaseE1 (hp : Placed code k) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S) (hc5 : ColsSpec 5 Sc)
    (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hcol : ColSpec rt Sl)
    (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hbc : BytecodeSpec rt Sb)
    (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm) (hSm : memoryColsStack Sm 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD (GFacts rt σ0 m0 0 rE0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eMC (GFacts rt σ0 m0 8 rMCE []) g' st')
      st := by
  refine Eventually.bind (eD_step hp hnamed hSn hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eN_step hp hc5 hSc hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eC5_step hp hc3 hSc hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eC3_step hp hcol hSl hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eC1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM2_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB2_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eSD_step hp hsd hSd hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eS_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM3_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM4_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB4_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM5_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB5_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eD1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM6_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB6_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM7_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB7_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eD2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM8_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB8_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM9_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB9_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eD3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM10_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB10_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM11_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB11_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eD4_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM12_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB12_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eV_step hp hbc hSb hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eBC_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM13_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB13_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eM14_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eB14_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact eD5_step hp hmc hSm hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
