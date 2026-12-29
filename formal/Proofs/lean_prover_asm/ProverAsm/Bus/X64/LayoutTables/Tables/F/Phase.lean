module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Table

/-!
# `tables`' phase F, its steps in order

`phaseF1` to `phaseF3`: from `fE` (phase E done) to `fDr`, DEREF's `Flushes` done (`flushesDerefRs`, `flUM2_eq`) and
the stores dropped; `phaseF`: with DEREF's `Table` (`phaseFT`), from `fE` to G's entry `gF`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn Sc Sp Sa Sl Sd Sb Sm Sy Sf : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Phase F to the first store**, from `fE` to `fT2`: `named(DEREF_COLUMNS)`, the two `cols`, `store[0]`'s three
forms and their sum. -/
theorem phaseF1 (hp : Placed code k) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S) (hc4 : ColsSpec 4 Sc)
    (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fE (GFacts rt σ0 m0 0 rF0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fT2 (GFacts rt σ0 m0 7 rT2 []) g' st')
      st := by
  refine Eventually.bind (fE_step hp hnamed hSn hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fN_step hp hc4 hSc hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fC4_step hp hc3 hSc hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fC3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM2_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB2_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fD1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM3_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM4_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB4_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fD2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM5_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM6_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB6_step hp hprod hSp hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fP_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM7_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB7_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM8_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB8_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fS1_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fS2_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fS3_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact fT1_step hp hadd hSa hpre hA

/-- **Phase F's other stores and `state_derived`**, from `fT2` to `fS`: `store[1]`, `store[2]`, the next `pc` and
`fp`, DEREF's `Flushes`' first row. -/
theorem phaseF2 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hadd : FormAddSpec rt Sa)
    (hSa : formAddStack Sa + 2064 ≤ S) (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd)
    (hSd : Sd + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fT2 (GFacts rt σ0 m0 7 rT2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fS (GFacts rt σ0 m0 7 rFS []) g' st')
      st := by
  refine Eventually.bind (s1E_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1M1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1B1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1M2_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1B2_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1D1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1M3_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1B3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1M4_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1B4_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1D2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1M5_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1B5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s1M6_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1B6_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1A1_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s1A2_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2E_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2M1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2B1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2M2_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2B2_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2D1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2M3_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2B3_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2M4_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2B4_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2D2_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2M5_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2B5_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (s2M6_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2B6_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2A1_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (s2A2_step hp hadd hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fA3_step hp hcol hSl hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fC1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM9_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB9_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM10_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB10_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact fSD_step hp hsd hSd hpre hA

/-- **Phase F's `bytecode`, `memory` and `memory_cols`**, from `fS` to `fDr`: DEREF's `Flushes` done
(`flushesDerefRs`), the stores dropped. -/
theorem phaseF3 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hbc : BytecodeSpec rt Sb)
    (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm) (hSm : memoryColsStack Sm 0 + 2064 ≤ S)
    (hmem : MemorySpec rt Sy) (hSy : memoryStack Sy 0 + 2064 ≤ S) (hdrop : DropFormsSpec rt Sf) (hSf : Sf + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fS (GFacts rt σ0 m0 7 rFS []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fDr (GFacts rt σ0 m0 7 rDr []) g' st')
      st := by
  refine Eventually.bind (fS_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM11_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB11_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u1M_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u1B_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u1Mk_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u1Bk_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u2D_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u2M_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u2B_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u2Mk_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u2Bk_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u3D_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u3M_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u3B_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u3Mk_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u3Bk_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u4D_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u4M_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u4B_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u4Mk_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u4Bk_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u5D_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u5M_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u5B_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (u5Mk_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (u5Bk_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fV_step hp hbc hSb hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fBC_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM12_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB12_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM13_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB13_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fD12_step hp hmc hSm hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fMC1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM14_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB14_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM15_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB15_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fD15_step hp hmem hSy hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fMM_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM16_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB16_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fM17_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fB17_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fD17_step hp hmc hSm hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact fMC2_step hp hdrop hSf hpre hA

/-- **Phase F**, from `fE` (SET's `Table` done) to G's entry `gF`: DEREF's `Flushes`, then its `Table` at the frame's
88. -/
theorem phaseF (hp : Placed code k) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S) (hc4 : ColsSpec 4 Sc)
    (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm)
    (hSm : memoryColsStack Sm 0 + 2064 ≤ S) (hmem : MemorySpec rt Sy) (hSy : memoryStack Sy 0 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sf) (hSf : Sf + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fE (GFacts rt σ0 m0 0 rF0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g' st')
      st := by
  refine Eventually.bind (phaseF1 hp hnamed hSn hc4 hc3 hSc hmal hSr hprod hSp hadd hSa hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (phaseF2 hp hmal hSr hadd hSa hcol hSl hsd hSd hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (phaseF3 hp hmal hSr hbc hSb hmc hSm hmem hSy hdrop hSf hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact phaseFT hp hmal hset hSr hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
