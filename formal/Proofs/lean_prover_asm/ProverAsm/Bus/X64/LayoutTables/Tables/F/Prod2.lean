module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Prod1
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W4

/-!
# `tables`' phase F: `prod(f_fp, v3_0, 0)`, inline

From `fD2`, `prod(f_fp, v3_0, 0)`, the third of `store[0]`'s forms: its key's buffer and its leaf (`fD2_step` to
`fM6_step`). `f_fp` is the constant column `6`.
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

/-- **`malloc(16)`**, from `fD2` to `fM5`: `prod(f_fp, v3_0, 0)`'s key's buffer null or a new block. -/
theorem fD2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fD2 (GFacts rt σ0 m0 7 rFD2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fM5 (GMal rt σ0 m0 7 rFD2 [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFD2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fD2_regs
  have hA0 : Std0 fD2 = true := by decide
  have hun : (rFD2.recs.all fun q => untouched wFD2.S0 0 q.1 q.2) = true := fD2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fD2_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := fM5) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fD2_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `fM5` to `fB5`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem fM5_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM5 (GMal rt σ0 m0 7 rFD2 [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB5 (GFacts rt σ0 m0 7 rFD2 [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM5 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM5) (B := fB5) (n := 7) (r := rFD2) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 7 rFD2 [] 48 16 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM5_edge fM5_within
  rw [show gOf [] (fM5.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `fB5` to `fM6`: the key `[6, 8]` in region 10, the leaf null or a new
block. -/
theorem fB5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB5 (GFacts rt σ0 m0 7 rFD2 [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM6
        (fun g d => GMal rt σ0 m0 7 rFD2 [(g 48, 16)] 49 544 g d ∧ Key2 6 8 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h35 : g 35 = 8 := hA.p.1.2.1.2 4 (by omega)
  have hk : ∀ d2, Key2 6 8 (gC [(50, minC 35 6), (51, maxC 35 6)] [(.rax, 49)] [] (fB5.envAt k g st.data) d2) :=
    fun d2 => by
      have e35 : (fB5.envAt k g st.data).vars 35 = 8 := h35
      refine ⟨?_, ?_⟩
      · show (minC 35 6).eval (fB5.envAt k g st.data) = 6
        simp only [minC, Sym.eval, SBool.eval, e35]
        decide
      · show (maxC 35 6).eval (fB5.envAt k g st.data) = 8
        simp only [maxC, Sym.eval, SBool.eval, e35]
        decide
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fB5_regs
  have hA0 : Std0 fB5 = true := by decide
  have hun : (rFD2.recs.all fun q => untouched wFB5.S0 0 q.1 q.2) = true := fB5_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fB5_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  exact g_malloc (B := fM6) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl
    (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fB5_call (by decide) hr1 hr2
    (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 6 8) hk

/-- **The leaf**, from `fM6` to `fB6`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem fM6_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 fM6 (fun g d => GMal rt σ0 m0 7 rFD2 [(g 48, 16)] 49 544 g d ∧ Key2 6 8 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB6
        (fun g d => GFacts rt σ0 m0 7 rFD2 [(g 48, 16), (g 49, 544)] g d ∧ Key2 6 8 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM6 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM6) (B := fB6) (n := 7) (r := rFD2) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 7 rFD2 [(g 48, 16)] 49 544 g' d ∧ Key2 6 8 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM6_edge fM6_within
  rw [show gOf [] (fM6.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
