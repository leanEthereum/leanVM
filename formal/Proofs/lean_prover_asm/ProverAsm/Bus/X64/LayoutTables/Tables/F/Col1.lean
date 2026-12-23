module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Start
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W2
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `tables`' phase F: `col(v3_0, 0)`, inline

From `fC3`, `col(v3_0, 0)`, the first of `store[0]`'s forms, is built inline at the frame's 200 and becomes a record
at `fD1` (`fC3_step` to `fB2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- F's records from `named` on: DEREF's columns. -/
abbrev rFN : GRecs := { rF0 with named := true }

/-- F's records at `fD1`: `col(v3_0, 0)` at the frame's 200. -/
abbrev rFD1 : GRecs := { rFN with fs := [(200, col 8 0)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(8)`**, from `fC3` to `fM1`: `col(v3_0, 0)`'s key's buffer null or a new block. -/
theorem fC3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fC3 (GFacts rt σ0 m0 7 rFN []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fM1 (GMal rt σ0 m0 7 rFN [] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFC3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fC3_regs
  have hA0 : Std0 fC3 = true := by decide
  have hun : (rFN.recs.all fun q => untouched wFC3.S0 0 q.1 q.2) = true := fC3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fC3_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := fM1) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fC3_call (by decide) hr1 hr2 (le_refl _) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `fM1` to `fB1`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem fM1_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM1 (GMal rt σ0 m0 7 rFN [] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB1 (GFacts rt σ0 m0 7 rFN [(g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM1) (B := fB1) (n := 7) (r := rFN) (pad := []) (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 7 rFN [] 48 8 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM1_edge fM1_within
  rw [show gOf [] (fM1.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `fB1` to `fM2`: the key `[v3_0]` in region 10, the leaf null or a new
block. -/
theorem fB1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB1 (GFacts rt σ0 m0 7 rFN [(g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM2 (GMal rt σ0 m0 7 rFN [(g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fB1_regs
  have hA0 : Std0 fB1 = true := by decide
  have hun : (rFN.recs.all fun q => untouched wFB1.S0 0 q.1 q.2) = true := fB1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within fB1_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := fM2) (padF := fun g => [(g 48, 8)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) fB1_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The leaf**, from `fM2` to `fB2`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem fM2_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM2 (GMal rt σ0 m0 7 rFN [(g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB2
        (GFacts rt σ0 m0 7 rFN [(g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := fM2) (B := fB2) (n := 7) (r := rFN) (pad := [(g 48, 8)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 7 rFN [(g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc fM2_edge fM2_within
  rw [show gOf [] (fM2.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(v3_0, 0)` a record**, from `fB2` to `fD1`: the leaf writes the form at the frame's 200, and the edge
drops regions 10 and 11. -/
theorem fB2_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fB2 (GFacts rt σ0 m0 7 rFN [(g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fD1 (GFacts rt σ0 m0 7 rFD1 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFB2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 fB2 = true := by decide
  have hun : (rFN.recs.all fun q => untouched wFB2.S0 0 q.1 q.2) = true := fB2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm fB2_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (fB2.regions g)[10]? = some (g 48, 8 * 1) := rfl
  have h11 : (fB2.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 200) (by omega) (rk := 10) (rl := 11) (n := 1) h10 h11 (by decide)
    h48 h48a (ks := [.var 35]) rfl fB2_inline fB2_len
  have hks : ([Sym.var 35].map fun s => (s.eval (fB2.envAt k g st.data)).toNat) = [8] := by
    show [(g 35).toNat] = [8]
    rw [show g 35 = 8 from hA.p.1.2.1.2 4 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [8], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 7 rFD1 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := fD1) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc fB2_edge fB2_cov hF2

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
