module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Prod2
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W4

/-!
# `tables`' phase G: `prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)`

From `gA3`, `col(fp, 0)` is built inline at the frame's 408 and becomes a record at `gD3` (`gA3_step` to
`gB8_step`), and `<Form as Add>::add` adds it to the sum at the frame's 24, writing `state_derived`'s next `fp` at
the frame's 200 (`gD3_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `prod(b, v_fp, 0) + prod(b, fp, 0)`. -/
abbrev nextFp2 : FormRs := (prod 13 7 0).add (prod 13 1 0)

/-- G's records at `gD3`: the next `pc`, the sum at the frame's 24, `col(fp, 0)` at 408. -/
abbrev rD3 : GRecs := { rJ with fs := [(56, nextPc), (24, nextFp2), (408, col 1 0)] }

/-- G's records at `gA4`: the next `pc` at the frame's 56, the next `fp`,
`prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)`, at 200. -/
abbrev rA4 : GRecs := { rJ with fs := [(56, nextPc), (200, nextFp2.add (col 1 0))] }

/-- A one-column form as an inline leaf holds it: the key `[a]`, the value `E::ONE`, is `col(a, 0)`. -/
theorem col_term (a : Nat) : FormRs.term [a] (eNew 1 0 0) = col a 0 := by
  show _ = FormRs.term [a] (gpowRs 0)
  rw [← Term.one_eq_gpow0]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## `col(fp, 0)`, inline -/

/-- **`malloc(8)`**, from `gA3` to `gM7`: `col(fp, 0)`'s key's buffer null or a new block. -/
theorem gA3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gA3 (GFacts rt σ0 m0 14 rA3 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gM7 (GMal rt σ0 m0 14 rA3 [] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGA3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gA3_regs
  have hA0 : Std0 gA3 = true := by decide
  have hun : (rA3.recs.all fun q => untouched wGA3.S0 0 q.1 q.2) = true := gA3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gA3_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := gM7) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gA3_call (by decide) hr1 hr2 (le_refl _) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `gM7` to `gB7`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM7_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM7 (GMal rt σ0 m0 14 rA3 [] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB7 (GFacts rt σ0 m0 14 rA3 [(g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM7 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM7) (B := gB7) (n := 14) (r := rA3) (pad := []) (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 14 rA3 [] 48 8 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM7_edge gM7_within
  rw [show gOf [] (gM7.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `gB7` to `gM8`: the key `[fp]` in region 10, the leaf null or a new
block. -/
theorem gB7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB7 (GFacts rt σ0 m0 14 rA3 [(g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM8 (GMal rt σ0 m0 14 rA3 [(g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB7_regs
  have hA0 : Std0 gB7 = true := by decide
  have hun : (rA3.recs.all fun q => untouched wGB7.S0 0 q.1 q.2) = true := gB7_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB7_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM8) (padF := fun g => [(g 48, 8)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB7_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The leaf**, from `gM8` to `gB8`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM8_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM8 (GMal rt σ0 m0 14 rA3 [(g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB8
        (GFacts rt σ0 m0 14 rA3 [(g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM8 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM8) (B := gB8) (n := 14) (r := rA3) (pad := [(g 48, 8)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rA3 [(g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM8_edge gM8_within
  rw [show gOf [] (gM8.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(fp, 0)` a record**, from `gB8` to `gD3`: the leaf writes the form at the frame's 408, and the edge drops
regions 10 and 11. -/
theorem gB8_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB8 (GFacts rt σ0 m0 14 rA3 [(g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gD3 (GFacts rt σ0 m0 14 rD3 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB8 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB8 = true := by decide
  have hun : (rA3.recs.all fun q => untouched wGB8.S0 0 q.1 q.2) = true := gB8_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB8_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB8.regions g)[10]? = some (g 48, 8 * 1) := rfl
  have h11 : (gB8.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 10) (rl := 11) (n := 1) h10 h11 (by decide)
    h48 h48a (ks := [.var 32]) rfl gB8_inline gB8_len
  have hks : ([Sym.var 32].map fun s => (s.eval (gB8.envAt k g st.data)).toNat) = [1] := by
    show [(g 32).toNat] = [1]
    rw [show g 32 = 1 from hA.p.1.2.1.2 1 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [1], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD3 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD3) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB8_edge gB8_cov hF2

/-! ## `prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)` -/

/-- **`prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)`**, from `gD3` to `gA4`: the sum at the frame's 200. -/
theorem gD3_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD3 (GFacts rt σ0 m0 14 rD3 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA4
      (GFacts rt σ0 m0 14 rA4 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gD3_regs
  have hA0 : Std0 gD3 = true := by decide
  have hw := callOk2_within gD3_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD3.recs.all fun q => untouched wGD3.S0 0 q.1 q.2) = true := gD3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  exact g_formAdd (rk := { rJ with fs := [(56, nextPc)] }) hadd hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl
    rfl rfl (by decide) (FormRs.add_sorted (prod_sorted _ _ _) _) hA hm hpc hF
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) gD3_call (by decide) hr1 hr2
    hr3 hr4 (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
