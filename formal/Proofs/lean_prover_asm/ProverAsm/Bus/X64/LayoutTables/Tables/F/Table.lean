module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WX
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Mem2

/-!
# `tables`' phase F: DEREF's `Table`

From `fDr` (the stores dropped, DEREF's `Flushes` at the frame's 200) the code builds DEREF's `Table` at the frame's
88 (`g_tabMal`, `g_tabNz`, `g_tabSet`, `g_tabLast`, `g_table`): its columns (moved from 848 to 408 first), a padding
of fifteen zeros, its `Flushes`, opcode `3`. The `Table`s are then G's (`tsG`) and nothing else is a record: G's
entry `gF`, at G's records. `phaseFT` runs it from `fDr` to `gF`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- DEREF's records with the columns at the frame's 408. -/
abbrev rTF : GRecs := { rDr with co := 408, fo := 200 }

/-- DEREF's `Table`. -/
theorem tab3 : tab 3 = ⟨3, derefColumnsRs, List.replicate 15 0, flUM2⟩ := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(24 · 15)` for DEREF's padding**, from `fDr` to `fTM`. -/
theorem fDr_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fDr (GFacts rt σ0 m0 7 rDr []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fTM (TabM rt σ0 m0 7 rTF 15) g' st') st :=
  g_tabMal (r := rDr) (co := 408) (fo := 200) hp hmal hSr hpre wFTM0 rfl fDr_call fDr_cov fDr_regs.1 fDr_regs.2 rfl
    rfl rfl rfl rfl (by decide) (by decide) fDr_moves.2.2 (by decide) fDr_moves.1 fDr_moves.2.1 (by decide) (by decide)
    (by decide) hA keepG

/-- **The padding's null test**, from `fTM` to `fTB`. -/
theorem fTM_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fTM (TabM rt σ0 m0 7 rTF 15) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fTB (TabB rt σ0 m0 7 rTF 15) g' st') st :=
  g_tabNz hp hpre hS wFTM (by simp [stopEntries]) fTM_edge fTM_within fTM_cov hA

/-- **`memset` of the padding's first fourteen elements**, from `fTB` to `fTS`. -/
theorem fTB_step (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fTB (TabB rt σ0 m0 7 rTF 15) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fTS (TabS rt σ0 m0 7 rTF 15) g' st') st :=
  g_tabSet hp hset hSr hpre wFTB rfl fTB_call fTB_cov fTB_regs (by decide) (by decide)
    (all_of_eq fTB_writes (by decide)) (by decide) hA

/-- **The padding's last element**, from `fTS` to `fTL`. -/
theorem fTS_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fTS (TabS rt σ0 m0 7 rTF 15) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fTL
        (TabL rt σ0 m0 7 rTF 15 55 (24 * 15 - 24)) g' st') st :=
  g_tabLast hp hpre hS wFTS fTS_edge fTS_within fTS_cov (by decide) (by decide) hA

/-- **DEREF's `Table`** at the frame's 88, from `fTL` to G's entry `gF`. -/
theorem fTL_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fTL (TabL rt σ0 m0 7 rTF 15 55 (24 * 15 - 24)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g' st') st :=
  g_table (i := 3) (op := 3) (ot := 88) hp hpre hS wFTL fTL_edge fTL_within fTL_cov rfl rfl rfl rfl rfl
    (by decide) (by decide) tab3 (by decide) (by decide) (by decide) (by decide) (by decide) fTL_words.2.2.2.2
    fTL_words.1 fTL_words.2.1 fTL_words.2.2.1 fTL_words.2.2.2.1 (by decide) rfl rfl rfl rfl hA

/-- **DEREF's `Table`**, from `fDr` to `gF`. -/
theorem phaseFT (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fDr (GFacts rt σ0 m0 7 rDr []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gF (GFacts rt σ0 m0 0 {} []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (fDr_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fTM_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (fTB_step hp hset hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (fTS_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (fTL_step hp hpre hS hA) fun _ h => .inr h

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
