module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Col1
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W3

/-!
# `tables`' phase F: `prod(f_pc, v3_0, 0)`, inline

From `fD1`, `prod(f_pc, v3_0, 0)`, the second of `store[0]`'s forms, is built inline at the frame's 88 and becomes a
record at `fD2` (`fD1_step` to `fB4_step`). `f_pc` is the constant column `5`, `v3_0` the column `8`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- F's records at `fD2`: `col(v3_0, 0)` at the frame's 200, `prod(f_pc, v3_0, 0)` at 88. -/
abbrev rFD2 : GRecs := { rFN with fs := [(200, col 8 0), (88, prod 5 8 0)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(16)`**, from `fD1` to `fM3`: `prod(f_pc, v3_0, 0)`'s key's buffer null or a new block. -/
theorem fD1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fD1 (GFacts rt σ0 m0 7 rFD1 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fM3 (GMal rt σ0 m0 7 rFD1 [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFD1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fD1_regs
  have hA0 : Std0 fD1 = true := by decide
  have hun : (rFD1.recs.all fun q => untouched wFD1.S0 0 q.1 q.2) = true := fD1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fD1_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := fM3) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fD1_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `fM3` to `fB3`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem fM3_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM3 (GMal rt σ0 m0 7 rFD1 [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB3 (GFacts rt σ0 m0 7 rFD1 [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM3) (B := fB3) (n := 7) (r := rFD1) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 7 rFD1 [] 48 16 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM3_edge fM3_within
  rw [show gOf [] (fM3.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `fB3` to `fM4`: the key `[5, 8]` in region 10, the leaf null or a new
block. -/
theorem fB3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB3 (GFacts rt σ0 m0 7 rFD1 [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM4
        (fun g d => GMal rt σ0 m0 7 rFD1 [(g 48, 16)] 49 544 g d ∧ Key2 5 8 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h35 : g 35 = 8 := hA.p.1.2.1.2 4 (by omega)
  have hk : ∀ d2, Key2 5 8 (gC [(50, minC 35 5), (51, maxC 35 5)] [(.rax, 49)] [] (fB3.envAt k g st.data) d2) :=
    fun d2 => by
      have e35 : (fB3.envAt k g st.data).vars 35 = 8 := h35
      refine ⟨?_, ?_⟩
      · show (minC 35 5).eval (fB3.envAt k g st.data) = 5
        simp only [minC, Sym.eval, SBool.eval, e35]
        decide
      · show (maxC 35 5).eval (fB3.envAt k g st.data) = 8
        simp only [maxC, Sym.eval, SBool.eval, e35]
        decide
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fB3_regs
  have hA0 : Std0 fB3 = true := by decide
  have hun : (rFD1.recs.all fun q => untouched wFB3.S0 0 q.1 q.2) = true := fB3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fB3_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  exact g_malloc (B := fM4) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl
    (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fB3_call (by decide) hr1 hr2
    (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 5 8) hk

/-- **The leaf**, from `fM4` to `fB4`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem fM4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 fM4 (fun g d => GMal rt σ0 m0 7 rFD1 [(g 48, 16)] 49 544 g d ∧ Key2 5 8 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB4
        (fun g d => GFacts rt σ0 m0 7 rFD1 [(g 48, 16), (g 49, 544)] g d ∧ Key2 5 8 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM4) (B := fB4) (n := 7) (r := rFD1) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 7 rFD1 [(g 48, 16)] 49 544 g' d ∧ Key2 5 8 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM4_edge fM4_within
  rw [show gOf [] (fM4.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(f_pc, v3_0, 0)` a record**, from `fB4` to `fD2`: the leaf writes the form at the frame's 88, and the
edge drops regions 10 and 11, its blocks. -/
theorem fB4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 fB4 (fun g d => GFacts rt σ0 m0 7 rFD1 [(g 48, 16), (g 49, 544)] g d ∧ Key2 5 8 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fD2 (GFacts rt σ0 m0 7 rFD2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB4 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 fB4 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rFD1.recs.all fun q => untouched wFB4.S0 0 q.1 q.2) = true := fB4_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm fB4_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (fB4.regions g)[10]? = some (g 48, 16) := rfl
  have h11 : (fB4.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 88) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl fB4_inline fB4_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (fB4.envAt k g st.data)).toNat) = [5, 8] := by
    show [(g 50).toNat, (g 51).toNat] = [5, 8]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 5) (b := 8) (by decide), show prod 8 5 0 = prod 5 8 0 from rfl] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [5, 8], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 7 rFD2 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := fD2) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc fB4_edge fB4_cov hF2

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
