module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.WT
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Phase

/-!
# `tables`' phase E: SET's `Table`

From `eMC` (SET's `Flushes` done) the code builds SET's `Table` at the frame's 920 (`g_tabMal`, `g_tabNz`,
`g_tabSet`, `g_tabLast`, `g_table`): its columns from 56, a padding of eight zeros, its `Flushes` (moved to 440
first), opcode `2`. The `Table`s are then F's (`tsF`) and nothing else is a record: F's entry `fE`, at F's
records `rF0`. `phaseE` runs phase E from `eD` to `fE`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- SET's records with the `Flushes` at the frame's 440. -/
abbrev rTE : GRecs := { rMCE with co := 56, fo := 440 }

/-- SET's `Table`. -/
theorem tab2 : tab 2 = ⟨2, setColumnsRs, List.replicate 8 0, flMCE⟩ := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(24 · 8)` for SET's padding**, from `eMC` to `eTM`. -/
theorem eMC_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 eMC (GFacts rt σ0 m0 8 rMCE []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eTM (TabM rt σ0 m0 8 rTE 8) g' st') st :=
  g_tabMal (r := rMCE) (co := 56) (fo := 440) hp hmal hSr hpre wETM0 rfl eMC_call eMC_cov eMC_regs.1 eMC_regs.2 rfl
    rfl rfl rfl rfl (by decide) (by decide) eMC_moves.2.2 (by decide) eMC_moves.1 eMC_moves.2.1 (by decide) (by decide)
    (by decide) hA keepG

/-- **The padding's null test**, from `eTM` to `eTB`. -/
theorem eTM_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eTM (TabM rt σ0 m0 8 rTE 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eTB (TabB rt σ0 m0 8 rTE 8) g' st') st :=
  g_tabNz hp hpre hS wETM (by simp [stopEntries]) eTM_edge eTM_within eTM_cov hA

/-- **`memset` of the padding's first seven elements**, from `eTB` to `eTS`. -/
theorem eTB_step (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 eTB (TabB rt σ0 m0 8 rTE 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eTS (TabS rt σ0 m0 8 rTE 8) g' st') st :=
  g_tabSet hp hset hSr hpre wETB rfl eTB_call eTB_cov eTB_regs (by decide) (by decide)
    (all_of_eq eTB_writes (by decide)) (by decide) hA

/-- **The padding's last element**, from `eTS` to `eTL`. -/
theorem eTS_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eTS (TabS rt σ0 m0 8 rTE 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eTL
        (TabL rt σ0 m0 8 rTE 8 55 (24 * 8 - 24)) g' st') st :=
  g_tabLast hp hpre hS wETS eTS_edge eTS_within eTS_cov (by decide) (by decide) hA

/-- **SET's `Table`** at the frame's 920, from `eTL` to F's entry `fE`. -/
theorem eTL_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eTL (TabL rt σ0 m0 8 rTE 8 55 (24 * 8 - 24)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fE (GFacts rt σ0 m0 0 rF0 []) g' st') st :=
  g_table (i := 2) (op := 2) (ot := 920) hp hpre hS wETL eTL_edge eTL_within eTL_cov rfl rfl rfl rfl rfl (by decide)
    (by decide) tab2 (by decide) (by decide) (by decide) (by decide) (by decide) eTL_words.2.2.2.2
    eTL_words.1 eTL_words.2.1 eTL_words.2.2.1 eTL_words.2.2.2.1 (by decide) rfl rfl rfl rfl hA

/-- **SET's `Table`**, from `eMC` to `fE`. -/
theorem phaseE2 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eMC (GFacts rt σ0 m0 8 rMCE []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fE (GFacts rt σ0 m0 0 rF0 []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (eMC_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eTM_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (eTB_step hp hset hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (eTS_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (eTL_step hp hpre hS hA) fun _ h => .inr h

/-- **Phase E**, from `eD` (phase D done) to F's entry `fE`: SET's `Table` at the frame's 920. -/
theorem phaseE (hp : Placed code k) {Sn Sc Sl Sd Sb Sm : Nat} (hnamed : NamedSpec rt Sn)
    (hSn : namedStack Sn + 2064 ≤ S) (hc5 : ColsSpec 5 Sc) (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S)
    (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) (hcol : ColSpec rt Sl)
    (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S) (hbc : BytecodeSpec rt Sb)
    (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm) (hSm : memoryColsStack Sm 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD (GFacts rt σ0 m0 0 rE0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fE (GFacts rt σ0 m0 0 rF0 []) g' st')
      st := by
  refine Eventually.bind (phaseE1 hp hnamed hSn hc5 hc3 hSc hmal hSr hcol hSl hsd hSd hbc hSb hmc hSm hpre
    (by omega) hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact phaseE2 hp hmal hset hSr hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
