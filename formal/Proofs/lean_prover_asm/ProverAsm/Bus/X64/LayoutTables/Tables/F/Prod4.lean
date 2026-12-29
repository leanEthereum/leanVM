module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Prod3
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W6

/-!
# `tables`' phase F: `prod(f_fp, fp, 0)`, inline

From `fP`, `prod(f_fp, fp, 0)`, the second of `store[1]`'s forms: its key's buffer and its leaf (`fP_step` to
`fM8_step`). Its key `[fp, f_fp]` is `[1, 6]`, both constant columns.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(16)`**, from `fP` to `fM7`: `prod(f_fp, fp, 0)`'s key's buffer null or a new block. -/
theorem fP_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fP (GFacts rt σ0 m0 7 rFP []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fM7 (GMal rt σ0 m0 7 rFP [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFP ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fP_regs
  have hA0 : Std0 fP = true := by decide
  have hun : (rFP.recs.all fun q => untouched wFP.S0 0 q.1 q.2) = true := fP_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fP_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := fM7) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fP_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `fM7` to `fB7`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem fM7_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM7 (GMal rt σ0 m0 7 rFP [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB7 (GFacts rt σ0 m0 7 rFP [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM7 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM7) (B := fB7) (n := 7) (r := rFP) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 7 rFP [] 48 16 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM7_edge fM7_within
  rw [show gOf [] (fM7.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `fB7` to `fM8`: the key `[1, 6]` in region 10, the leaf null or a new
block. -/
theorem fB7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB7 (GFacts rt σ0 m0 7 rFP [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM8 (fun g d => GMal rt σ0 m0 7 rFP [(g 48, 16)] 49 544 g d) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fB7_regs
  have hA0 : Std0 fB7 = true := by decide
  have hun : (rFP.recs.all fun q => untouched wFB7.S0 0 q.1 q.2) = true := fB7_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fB7_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  exact Eventually.mono (g_malloc (B := fM8) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fB7_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The leaf**, from `fM8` to `fB8`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem fM8_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 fM8 (fun g d => GMal rt σ0 m0 7 rFP [(g 48, 16)] 49 544 g d) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB8
        (fun g d => GFacts rt σ0 m0 7 rFP [(g 48, 16), (g 49, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM8 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM8) (B := fB8) (n := 7) (r := rFP) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 7 rFP [(g 48, 16)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM8_edge fM8_within
  rw [show gOf [] (fM8.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
