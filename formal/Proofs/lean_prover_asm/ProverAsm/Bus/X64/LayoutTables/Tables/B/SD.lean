module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Col
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.W2
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Store
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.SD

/-!
# `tables`' phase B: `col(fp, 0)` and `state_derived`

From `bC`, `col(fp, 0)` is built inline at the frame's 408 (`bC_step` to `bB2_step`, `F/Store`'s lemmas over B's
label regions); `state_derived` gives KECCAK's `Flushes` its first row, `stateStep pc fp`, the two forms moved into
it (`bSD_step`, `g_stateDerived`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- B's records at `bS`: the `Flushes` its first row. -/
abbrev rBSt : GRecs := { rBS with fl := some (({} : FlushesRs).stateStep 0 1) }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(8)`**, from `bC` to `bM1`: `col(fp, 0)`'s key's buffer null or a new block. -/
theorem bC_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bC (GFacts rt σ0 m0 12 { rBL with fs := [(1416, col 0 1)] } []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bM1
      (FM rt σ0 m0 rBL [(1416, col 0 1)] [] 48 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBL) (fs := [(1416, col 0 1)]) hp hmal hSr hpre wBC rfl (by decide +kernel) (by decide +kernel) rfl
    rfl rfl (by decide +kernel) id (by decide) (all_of_eq bC_writes rfl) (all_of_eq (movedOk2_of bC_moved) rfl)
    (by decide) bC_call (by decide) bC_regs.1 bC_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True)
    (hA.reP ⟨hA.p, trivial⟩) keepG (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl
    (by decide +kernel)

/-- **The key's buffer**, from `bM1` to `bB1`. -/
theorem bM1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 bM1 (FM rt σ0 m0 rBL [(1416, col 0 1)] [] 48 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bB1
      (FS rt σ0 m0 rBL [(1416, col 0 1)] [(48, 8)] (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wBM1 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) bM1_edge bM1_within hA rfl
    (by decide +kernel)

/-- **The key `[fp]` and `malloc(544)`**, from `bB1` to `bM2`. -/
theorem bB1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bB1 (FS rt σ0 m0 rBL [(1416, col 0 1)] [(48, 8)] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bM2
      (FM rt σ0 m0 rBL [(1416, col 0 1)] [(48, 8)] 49 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBL) (fs := [(1416, col 0 1)]) hp hmal hSr hpre wBB1 rfl (by decide +kernel) (by decide +kernel)
    rfl rfl rfl (by decide +kernel) id (by decide) (all_of_eq bB1_writes rfl) (all_of_eq (movedOk2_of bB1_moved) rfl)
    (by decide) bB1_call (by decide +kernel) bB1_regs.1 bB1_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **The leaf**, from `bM2` to `bB2`. -/
theorem bM2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 bM2 (FM rt σ0 m0 rBL [(1416, col 0 1)] [(48, 8)] 49 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bB2
      (FS rt σ0 m0 rBL [(1416, col 0 1)] [(48, 8), (49, 544)] (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wBM2 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) bM2_edge bM2_within hA rfl
    (by decide +kernel)

/-- **`col(fp, 0)` a record**, from `bB2` to `bSD`, at the frame's 408. -/
theorem bB2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 bB2 (FS rt σ0 m0 rBL [(1416, col 0 1)] [(48, 8), (49, 544)] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bSD
      (FS rt σ0 m0 rBL [(1416, col 0 1), (408, col 1 0)] [] (fun _ => True) 12) g' st') st :=
  f_recL (n := 1) (bl0 := []) (r0 := rBL) (fs := [(1416, col 0 1)]) (ns := [1]) hp hpre hS wBB2 (by decide +kernel)
    (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) bB2_edge bB2_within (by decide +kernel)
    (all_of_eq bB2_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    bB2_inline bB2_len (col_term 1) hA (fun hP _ => by
      show [(g (31 + 1)).toNat] = [1]
      rw [gB_col (i := 1) hP (by decide) (by decide)]
      rfl) rfl (by decide +kernel)

/-- **`state_derived(pc, fp, col(pc, 1), col(fp, 0))`**, from `bSD` to `bS`: the `Flushes` its first row, the two
forms moved into it. -/
theorem bSD_step (hp : Placed code k) (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bSD (FS rt σ0 m0 rBL [(1416, col 0 1), (408, col 1 0)] [] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bS (GFacts rt σ0 m0 12 rBSt []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsB) (jt := jt) wBSD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := bSD_regs
  have hA0 : Std0 bSD = true := by decide +kernel
  have hw := callOk2_within bSD_call
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 12 { rBL with fs := [(1416, col 0 1), (408, col 1 0)] } []) hA.p.1
  have hrod := rod_leaf hpre hS hA hA0 (by decide +kernel) hm hw (by decide +kernel)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq bSD_writes rfl) (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    exact gB_col (i := 0) hA.p.1.1.2.1 (by decide) (by decide)
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    exact gB_col (i := 1) hA.p.1.1.2.1 (by decide) (by decide)
  exact g_stateDerived (r0 := rBS) (fs0 := []) hsd hSr hpre hA0 (by decide +kernel) cutG_take10 (by decide +kernel)
    rfl rfl (by decide +kernel) rfl rfl hA hm hpc hF (fun s _ => cutG_born (fun h => absurd h (by decide))
      (by simp [blksAt])) hrod (by decide) (by decide) bSD_call (by decide +kernel) hr1 hr2 hr5 hr6 hrsi hrdx
    (by decide) (by decide) (by exact fun _ _ _ => rfl) (by decide) rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
