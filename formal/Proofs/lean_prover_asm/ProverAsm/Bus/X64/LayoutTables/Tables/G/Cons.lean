module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.MemCols
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W7

/-!
# `tables`' phase G: `constraints`' two forms

From `gMC3`, `constraints`' buffer from `malloc(48)` (region 10 until the vector is a record, the block the code is
filling), then `col(b, 0)` and `prod(cond, w, 0)` built inline and made records at the frame's 200 and 408
(`gMC3_step` to `gB28_step`), their sum at the frame's 56 (`gD12_step`, `g_formAdd` keeping region 10), then
`prod(cond, b, 0)` and `col(cond, 0)` the same way (`gA5_step` to `gB32_step`) and their sum at the frame's 24
(`gD14_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `constraints`' two forms: `col(b, 0) + prod(cond, w, 0)` and `prod(cond, b, 0) + col(cond, 0)`. -/
abbrev cs1 : FormRs := (col 13 0).add (prod 5 12 0)
abbrev cs2 : FormRs := (prod 5 13 0).add (col 5 0)

/-- The offsets of `constraints`' forms of height `0`: the sums' (56, 24) and their `self`'s (200). -/
abbrev hzC : List Nat := [200, 56, 24]

/-- G's records while `constraints`' forms are built: the one-term forms at the frame's 200 and 408, the sums at 56
and 24. -/
abbrev rD11 : GRecs := { rMC3 with fs := [(200, col 13 0)], hz := hzC }
abbrev rD12 : GRecs := { rMC3 with fs := [(200, col 13 0), (408, prod 5 12 0)], hz := hzC }
abbrev rA5 : GRecs := { rMC3 with fs := [(56, cs1)], hz := hzC }
abbrev rD13 : GRecs := { rMC3 with fs := [(56, cs1), (200, prod 5 13 0)], hz := hzC }
abbrev rD14 : GRecs := { rMC3 with fs := [(56, cs1), (200, prod 5 13 0), (408, col 5 0)], hz := hzC }
abbrev rA6 : GRecs := { rMC3 with fs := [(56, cs1), (24, cs2)], hz := hzC }

/-- G's records at `gV2`: the two forms a `Vec<Form>` at the frame's 848. -/
abbrev rV2 : GRecs := { rMC3 with vs := [(848, [cs1, cs2])], hz := [848] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The buffer -/

/-- **`malloc(48)`**, from `gMC3` to `gM24`: `constraints`' buffer null or a new block. -/
theorem gMC3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gMC3 (GFacts rt σ0 m0 14 rMC3 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM24 (GMal rt σ0 m0 14 rMC3 [] 52 48) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGMC3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gMC3_regs
  have hA0 : Std0 gMC3 = true := by decide
  have hun : (rMC3.recs.all fun q => untouched wGMC3.S0 0 q.1 q.2) = true := gMC3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gMC3_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM24) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gMC3_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM24` to `gB24`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM24_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM24 (GMal rt σ0 m0 14 rMC3 [] 52 48) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB24
        (GFacts rt σ0 m0 14 rMC3 [(g' 52, 48)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM24 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM24) (B := gB24) (n := 14) (r := rMC3) (pad := [])
      (j := 52) (sz := 48) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC3 [] 52 48 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM24_edge gM24_within
  rw [show gOf [] (gM24.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-! ## `col(b, 0)`, inline -/

/-- **`malloc(8)`**, from `gB24` to `gM25`: `col(b, 0)`'s key's buffer null or a new block. -/
theorem gB24_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB24 (GFacts rt σ0 m0 14 rMC3 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM25 (GMal rt σ0 m0 14 rMC3 [(g' 52, 48)] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB24 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB24_regs
  have hA0 : Std0 gB24 = true := by decide
  have hun : (rMC3.recs.all fun q => untouched wGB24.S0 0 q.1 q.2) = true := gB24_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB24_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM25) (padF := fun g => [(g 52, 48)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB24_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM25` to `gB25`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM25_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM25 (GMal rt σ0 m0 14 rMC3 [(g 52, 48)] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB25
        (GFacts rt σ0 m0 14 rMC3 [(g' 52, 48), (g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM25 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM25) (B := gB25) (n := 14) (r := rMC3) (pad := [(g 52, 48)])
      (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC3 [(g 52, 48)] 48 8 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM25_edge gM25_within
  rw [show gOf [] (gM25.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB25` to `gM26`: the leaf null or a new block. -/
theorem gB25_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB25 (GFacts rt σ0 m0 14 rMC3 [(g 52, 48), (g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM26 (GMal rt σ0 m0 14 rMC3 [(g' 52, 48), (g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB25 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB25_regs
  have hA0 : Std0 gB25 = true := by decide
  have hun : (rMC3.recs.all fun q => untouched wGB25.S0 0 q.1 q.2) = true := gB25_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB25_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM26) (padF := fun g => [(g 52, 48), (g 48, 8)]) hmal hSr hpre hA0 (by
      decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB25_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM26` to `gB26`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM26_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM26 (GMal rt σ0 m0 14 rMC3 [(g 52, 48), (g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB26
        (GFacts rt σ0 m0 14 rMC3 [(g' 52, 48), (g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM26 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM26) (B := gB26) (n := 14) (r := rMC3) (pad := [(g 52, 48), (g 48, 8)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rMC3 [(g 52, 48), (g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM26_edge gM26_within
  rw [show gOf [] (gM26.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(b, 0)` a record**, from `gB26` to `gD11`: the leaf writes the form at the frame's 200, and the edge drops
regions 11 and 12. -/
theorem gB26_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB26 (GFacts rt σ0 m0 14 rMC3 [(g 52, 48), (g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD11 (GFacts rt σ0 m0 14 rD11 [(g' 52, 48)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB26 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB26 = true := by decide
  have hun : (rMC3.recs.all fun q => untouched wGB26.S0 0 q.1 q.2) = true := gB26_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB26_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB26.regions g)[11]? = some (g 48, 8 * 1) := rfl
  have h12 : (gB26.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 200) (by omega) (rk := 11) (rl := 12) (n := 1) h11 h12 (by decide)
    h48 h48a (ks := [.var 39]) rfl gB26_inline gB26_len
  have hks : ([Sym.var 39].map fun s => (s.eval (gB26.envAt k g st.data)).toNat) = [13] := by
    show [(g 39).toNat] = [13]
    rw [show g 39 = 13 from hA.p.1.2.1.2 8 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [13], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD11 [(g 52, 48)] g st1.data :=
    GFacts.addForm (hF.setHz (hz := hzC) (by decide)) (by
      rw [hfb]
      exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
      fun _ => height_has hA hm hb0 (by omega) (List.all_eq_true.mp gB26_inline _ (by simp [formW]))
  exact g_drop (B := gD11) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB26_edge gB26_cov hF2

/-! ## `prod(cond, w, 0)`, inline -/

/-- **`malloc(16)`**, from `gD11` to `gM27`: `prod(cond, w, 0)`'s key's buffer null or a new block. -/
theorem gD11_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD11 (GFacts rt σ0 m0 14 rD11 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM27 (GMal rt σ0 m0 14 rD11 [(g' 52, 48)] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD11_regs
  have hA0 : Std0 gD11 = true := by decide
  have hun : (rD11.recs.all fun q => untouched wGD11.S0 0 q.1 q.2) = true := gD11_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD11_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM27) (padF := fun g => [(g 52, 48)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD11_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM27` to `gB27`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM27_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM27 (GMal rt σ0 m0 14 rD11 [(g 52, 48)] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB27
        (GFacts rt σ0 m0 14 rD11 [(g' 52, 48), (g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM27 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM27) (B := gB27) (n := 14) (r := rD11) (pad := [(g 52, 48)])
      (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rD11 [(g 52, 48)] 48 16 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM27_edge gM27_within
  rw [show gOf [] (gM27.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB27` to `gM28`: the key `[cond, w]` in region 11 (ghosts 50, 51), the leaf null
or a new block. -/
theorem gB27_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB27 (GFacts rt σ0 m0 14 rD11 [(g 52, 48), (g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM28 (fun g d => GMal rt σ0 m0 14 rD11 [(g 52, 48), (g 48, 16)] 49 544 g d ∧
          Key2 5 12 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h44 : g 44 = 12 := hA.p.1.2.1.2 13 (by omega)
  have h36 : g 36 = 5 := hA.p.1.2.1.2 5 (by omega)
  have hk : ∀ d2, Key2 5 12
      (gC [(50, minV 44 36), (51, maxV' 44 36)] [(.rax, 49)] [] (gB27.envAt k g st.data) d2) :=
    fun d2 => by
      have e44 : (gB27.envAt k g st.data).vars 44 = 12 := h44
      have e36 : (gB27.envAt k g st.data).vars 36 = 5 := h36
      refine ⟨?_, ?_⟩
      · show (minV 44 36).eval (gB27.envAt k g st.data) = 5
        simp only [minV, Sym.eval, SBool.eval, e44, e36]
        decide
      · show (maxV' 44 36).eval (gB27.envAt k g st.data) = 12
        simp only [maxV', Sym.eval, SBool.eval, e44, e36]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB27 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB27_regs
  have hA0 : Std0 gB27 = true := by decide
  have hun : (rD11.recs.all fun q => untouched wGB27.S0 0 q.1 q.2) = true := gB27_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB27_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM28) (padF := fun g => [(g 52, 48), (g 48, 16)]) hmal hSr hpre hA0 (by
      decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB27_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 5 12) hk) fun _ h => h

/-- **The block**, from `gM28` to `gB28`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM28_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM28 (fun g d => GMal rt σ0 m0 14 rD11 [(g 52, 48), (g 48, 16)] 49 544 g d
        ∧ Key2 5 12 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB28
        (fun g d => GFacts rt σ0 m0 14 rD11 [(g 52, 48), (g 48, 16), (g 49, 544)] g d ∧ Key2 5 12 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM28 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM28) (B := gB28) (n := 14) (r := rD11) (pad := [(g 52, 48), (g 48, 16)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rD11 [(g 52, 48), (g 48, 16)] 49 544 g' d ∧ Key2 5 12 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM28_edge gM28_within
  rw [show gOf [] (gM28.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(cond, w, 0)` a record**, from `gB28` to `gD12`: the leaf writes the form at the frame's 408, and the
edge drops regions 11 and 12. -/
theorem gB28_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB28 (fun g d => GFacts rt σ0 m0 14 rD11 [(g 52, 48), (g 48, 16), (g 49, 544)] g d ∧ Key2 5 12
        g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD12 (GFacts rt σ0 m0 14 rD12 [(g' 52, 48)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB28 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB28 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rD11.recs.all fun q => untouched wGB28.S0 0 q.1 q.2) = true := gB28_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB28_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB28.regions g)[11]? = some (g 48, 16) := rfl
  have h12 : (gB28.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 11) (rl := 12) (n := 2) h11 h12 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB28_inline gB28_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB28.envAt k g st.data)).toNat) = [5, 12] := by
    show [(g 50).toNat, (g 51).toNat] = [5, 12]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 5) (b := 12) (by decide), show prod 12 5 0 = prod 5 12 0 from rfl] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [5, 12], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD12 [(g 52, 48)] g st1.data := GFacts.addForm hF (by
    rw [hfb]
    exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
  exact g_drop (B := gD12) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB28_edge gB28_cov hF2

/-! ## `col(b, 0) + prod(cond, w, 0)` -/

/-- **`col(b, 0) + prod(cond, w, 0)`**, from `gD12` to `gA5`: the sum at the frame's 56, the buffer kept. -/
theorem gD12_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD12 (GFacts rt σ0 m0 14 rD12 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA5
      (GFacts rt σ0 m0 14 rA5 [(g' 52, 48)]) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gD12_regs
  have hA0 : Std0 gD12 = true := by decide
  have hw := callOk2_within gD12_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD12.recs.all fun q => untouched wGD12.S0 0 q.1 q.2) = true := gD12_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => cutG_lim hA (by decide) h) hun (by decide)
  exact g_formAdd (rk := { rMC3 with hz := hzC }) (padF := fun g => [(g 52, 48)]) hadd hSr hpre hA0 (by decide) rfl
    (by decide) rfl rfl rfl rfl (by decide) (col_sorted _ _) hA hm hpc hF
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) gD12_call (by decide) hr1 hr2 hr3
    hr4 (by decide) (by decide) fun _ => ⟨.inl (by decide), le_trans (FormRs.add_length_le _ _) (by decide)⟩

/-! ## `prod(cond, b, 0)`, inline -/

/-- **`malloc(16)`**, from `gA5` to `gM29`: `prod(cond, b, 0)`'s key's buffer null or a new block. -/
theorem gA5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gA5 (GFacts rt σ0 m0 14 rA5 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM29 (GMal rt σ0 m0 14 rA5 [(g' 52, 48)] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGA5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gA5_regs
  have hA0 : Std0 gA5 = true := by decide
  have hun : (rA5.recs.all fun q => untouched wGA5.S0 0 q.1 q.2) = true := gA5_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gA5_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM29) (padF := fun g => [(g 52, 48)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gA5_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM29` to `gB29`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM29_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM29 (GMal rt σ0 m0 14 rA5 [(g 52, 48)] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB29
        (GFacts rt σ0 m0 14 rA5 [(g' 52, 48), (g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM29 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM29) (B := gB29) (n := 14) (r := rA5) (pad := [(g 52, 48)])
      (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rA5 [(g 52, 48)] 48 16 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM29_edge gM29_within
  rw [show gOf [] (gM29.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB29` to `gM30`: the key `[cond, b]` in region 11 (ghosts 50, 51), the leaf null
or a new block. -/
theorem gB29_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB29 (GFacts rt σ0 m0 14 rA5 [(g 52, 48), (g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM30 (fun g d => GMal rt σ0 m0 14 rA5 [(g 52, 48), (g 48, 16)] 49 544 g d ∧ Key2
          5 13 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h39 : g 39 = 13 := hA.p.1.2.1.2 8 (by omega)
  have h36 : g 36 = 5 := hA.p.1.2.1.2 5 (by omega)
  have hk : ∀ d2, Key2 5 13
      (gC [(50, minV 39 36), (51, maxV' 39 36)] [(.rax, 49)] [] (gB29.envAt k g st.data) d2) :=
    fun d2 => by
      have e39 : (gB29.envAt k g st.data).vars 39 = 13 := h39
      have e36 : (gB29.envAt k g st.data).vars 36 = 5 := h36
      refine ⟨?_, ?_⟩
      · show (minV 39 36).eval (gB29.envAt k g st.data) = 5
        simp only [minV, Sym.eval, SBool.eval, e39, e36]
        decide
      · show (maxV' 39 36).eval (gB29.envAt k g st.data) = 13
        simp only [maxV', Sym.eval, SBool.eval, e39, e36]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB29 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB29_regs
  have hA0 : Std0 gB29 = true := by decide
  have hun : (rA5.recs.all fun q => untouched wGB29.S0 0 q.1 q.2) = true := gB29_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB29_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM30) (padF := fun g => [(g 52, 48), (g 48, 16)]) hmal hSr hpre hA0 (by
      decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB29_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 5 13) hk) fun _ h => h

/-- **The block**, from `gM30` to `gB30`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM30_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM30 (fun g d => GMal rt σ0 m0 14 rA5 [(g 52, 48), (g 48, 16)] 49 544 g d
        ∧ Key2 5 13 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB30
        (fun g d => GFacts rt σ0 m0 14 rA5 [(g 52, 48), (g 48, 16), (g 49, 544)] g d ∧ Key2 5 13 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM30 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM30) (B := gB30) (n := 14) (r := rA5) (pad := [(g 52, 48), (g 48, 16)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rA5 [(g 52, 48), (g 48, 16)] 49 544 g' d ∧ Key2 5 13 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM30_edge gM30_within
  rw [show gOf [] (gM30.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(cond, b, 0)` a record**, from `gB30` to `gD13`: the leaf writes the form at the frame's 200, and the
edge drops regions 11 and 12. -/
theorem gB30_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB30 (fun g d => GFacts rt σ0 m0 14 rA5 [(g 52, 48), (g 48, 16), (g 49, 544)] g d ∧ Key2 5 13
        g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD13 (GFacts rt σ0 m0 14 rD13 [(g' 52, 48)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB30 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB30 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rA5.recs.all fun q => untouched wGB30.S0 0 q.1 q.2) = true := gB30_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB30_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB30.regions g)[11]? = some (g 48, 16) := rfl
  have h12 : (gB30.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 200) (by omega) (rk := 11) (rl := 12) (n := 2) h11 h12 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB30_inline gB30_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB30.envAt k g st.data)).toNat) = [5, 13] := by
    show [(g 50).toNat, (g 51).toNat] = [5, 13]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 5) (b := 13) (by decide), show prod 13 5 0 = prod 5 13 0 from rfl] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [5, 13], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD13 [(g 52, 48)] g st1.data := GFacts.addForm hF (by
    rw [hfb]
    exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
    fun _ => height_has hA hm hb0 (by omega) (List.all_eq_true.mp gB30_inline _ (by simp [formW]))
  exact g_drop (B := gD13) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB30_edge gB30_cov hF2

/-! ## `col(cond, 0)`, inline -/

/-- **`malloc(8)`**, from `gD13` to `gM31`: `col(cond, 0)`'s key's buffer null or a new block. -/
theorem gD13_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD13 (GFacts rt σ0 m0 14 rD13 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM31 (GMal rt σ0 m0 14 rD13 [(g' 52, 48)] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD13_regs
  have hA0 : Std0 gD13 = true := by decide
  have hun : (rD13.recs.all fun q => untouched wGD13.S0 0 q.1 q.2) = true := gD13_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD13_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM31) (padF := fun g => [(g 52, 48)]) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD13_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM31` to `gB31`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM31_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM31 (GMal rt σ0 m0 14 rD13 [(g 52, 48)] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB31
        (GFacts rt σ0 m0 14 rD13 [(g' 52, 48), (g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM31 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM31) (B := gB31) (n := 14) (r := rD13) (pad := [(g 52, 48)])
      (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rD13 [(g 52, 48)] 48 8 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM31_edge gM31_within
  rw [show gOf [] (gM31.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB31` to `gM32`: the leaf null or a new block. -/
theorem gB31_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB31 (GFacts rt σ0 m0 14 rD13 [(g 52, 48), (g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM32 (GMal rt σ0 m0 14 rD13 [(g' 52, 48), (g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB31 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB31_regs
  have hA0 : Std0 gB31 = true := by decide
  have hun : (rD13.recs.all fun q => untouched wGB31.S0 0 q.1 q.2) = true := gB31_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB31_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM32) (padF := fun g => [(g 52, 48), (g 48, 8)]) hmal hSr hpre hA0 (by
      decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB31_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM32` to `gB32`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM32_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM32 (GMal rt σ0 m0 14 rD13 [(g 52, 48), (g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB32
        (GFacts rt σ0 m0 14 rD13 [(g' 52, 48), (g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM32 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM32) (B := gB32) (n := 14) (r := rD13) (pad := [(g 52, 48), (g 48, 8)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rD13 [(g 52, 48), (g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM32_edge gM32_within
  rw [show gOf [] (gM32.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(cond, 0)` a record**, from `gB32` to `gD14`: the leaf writes the form at the frame's 408, and the edge
drops regions 11 and 12. -/
theorem gB32_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB32 (GFacts rt σ0 m0 14 rD13 [(g 52, 48), (g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD14 (GFacts rt σ0 m0 14 rD14 [(g' 52, 48)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB32 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB32 = true := by decide
  have hun : (rD13.recs.all fun q => untouched wGB32.S0 0 q.1 q.2) = true := gB32_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB32_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB32.regions g)[11]? = some (g 48, 8 * 1) := rfl
  have h12 : (gB32.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 11) (rl := 12) (n := 1) h11 h12 (by decide)
    h48 h48a (ks := [.var 36]) rfl gB32_inline gB32_len
  have hks : ([Sym.var 36].map fun s => (s.eval (gB32.envAt k g st.data)).toNat) = [5] := by
    show [(g 36).toNat] = [5]
    rw [show g 36 = 5 from hA.p.1.2.1.2 5 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [5], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD14 [(g 52, 48)] g st1.data := GFacts.addForm hF (by
    rw [hfb]
    exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
  exact g_drop (B := gD14) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB32_edge gB32_cov hF2

/-! ## `prod(cond, b, 0) + col(cond, 0)` -/

/-- **`prod(cond, b, 0) + col(cond, 0)`**, from `gD14` to `gA6`: the sum at the frame's 24, the buffer kept. -/
theorem gD14_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD14 (GFacts rt σ0 m0 14 rD14 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA6
      (GFacts rt σ0 m0 14 rA6 [(g' 52, 48)]) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD14 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gD14_regs
  have hA0 : Std0 gD14 = true := by decide
  have hw := callOk2_within gD14_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD14.recs.all fun q => untouched wGD14.S0 0 q.1 q.2) = true := gD14_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => cutG_lim hA (by decide) h) hun (by decide)
  exact g_formAdd (rk := { rMC3 with fs := [(56, cs1)], hz := hzC }) (padF := fun g => [(g 52, 48)]) hadd hSr hpre
    hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) (prod_sorted _ _ _) hA hm hpc hF
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) gD14_call (by decide) hr1 hr2 hr3
    hr4 (by decide) (by decide) fun _ => ⟨.inl (by decide), le_trans (FormRs.add_length_le _ _) (by decide)⟩

/-! ## The two forms' vector -/

/-- **The vector a record**, from `gA6` to `gV2`: the two sums copied into the buffer, the header at the frame's 848;
the edge drops region 10. -/
theorem gA6_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gA6 (GFacts rt σ0 m0 14 rA6 [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gV2 (GFacts rt σ0 m0 14 rV2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGA6 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gA6 = true := by decide
  have hun : (rA6.recs.all fun q => untouched wGA6.S0 0 q.1 q.2) = true := gA6_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gA6_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gA6.regions g)[10]? = some (g 52, 48) := rfl
  obtain ⟨h52, h52a⟩ := hA.p.2 (g 52, 48) (by simp)
  have hw := List.all_eq_true.mp gA6_words
  -- the header
  have hhd : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈
      [(⟨0, 848, 8, .lit 2⟩ : Write), ⟨0, 856, 8, .ptr 10 0⟩, ⟨0, 864, 8, .lit 2⟩] → o + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval (gA6.envAt k g st.data)).toNat :=
    fun o v hmem ho => usize_has hA hm (hw _ hmem) hb0 ho
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 848) 2 := hhd 848 (.lit 2) (by simp) (by omega)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 864) 2 := hhd 864 (.lit 2) (by simp) (by omega)
  have e8 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 856) (g 52).toNat := by
    have := hhd 856 (.ptr 10 0) (by simp) (by omega)
    rwa [show (Sym.ptr 10 0).eval (gA6.envAt k g st.data) = g 52 by
      show (gA6.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h10]
      exact BitVec.add_zero _] at this
  -- the two forms copied
  have hcopy : ∀ i, i < 2 → Same st1.data.dmem st1.data.dmem (off (fr0 m0) (csO.getD i 0)) (off (g 52) (24 * i))
      24 := by
    intro i hi
    have hcp := List.all_eq_true.mp gA6_copies i (List.mem_range.mpr hi)
    have ho : csO.getD i 0 + 24 ≤ 2064 := by interval_cases i <;> decide
    have hrec : untouched wGA6.S0 0 (csO.getD i 0) 24 = true :=
      List.all_eq_true.mp gA6_writes (csO.getD i 0, 24) (by interval_cases i <;> decide)
    have hmap : Mapped (gA6.envAt k g st.data).mem0
        ((gA6.envAt k g st.data).base 0 + BitVec.ofNat 64 (csO.getD i 0)) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hut := untouched_same hm hb0 (by omega) hrec
    have hs := copy_same hm h10 (od := 24 * i) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact Same.of_two hs hut
  have hF2 : GFacts rt σ0 m0 14 rV2 [] g st1.data := GFacts.regroup hF (fun _ h => nomatch h) fun s hat => by
    obtain ⟨⟨ht, hvl, -⟩, hcol, hfl, hl, hfs⟩ := hat
    have hv0 : s.vecs = [] := List.length_eq_zero_iff.mp hvl
    obtain ⟨t0, t1, hst⟩ : ∃ t0 t1, s.forms = [t0, t1] := by
      have hl' : s.forms.length = 2 := hl
      generalize s.forms = l at hl' ⊢
      rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨_, _⟩⟩⟩ <;> first | exact ⟨_, _, rfl⟩ | simp at hl'
    have f0 := hfs 0 (by decide) (by rw [hl]; decide)
    have f1 := hfs 1 (by decide) (by rw [hl]; decide)
    have c0 := FormAt.move f0.1 (hcopy 0 (by decide)) fun _ _ => rfl
    have c1 := FormAt.move f1.1 (hcopy 1 (by decide)) fun _ _ => rfl
    have z0 := HeightsAt.move_one (f0.2 (by decide)) (hcopy 0 (by decide))
    have z1 := HeightsAt.move_one (f1.2 (by decide)) (hcopy 1 (by decide))
    simp only [hst, List.getElem_cons_zero, List.getElem_cons_succ] at c0 c1
    refine ⟨{ s with forms := [], vecs := [⟨⟨2, g 52⟩, [t0, t1]⟩] },
      ⟨⟨ht, rfl, fun i h _ => ?_⟩, hcol, hfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · obtain rfl : i = 0 := by simpa using h
      refine ⟨⟨Term.vecHdrAt_words (o := 848) (b := ⟨2, g 52⟩) e0 e8 e16 (le_refl _)
        (by show (2 : Nat) < 2 ^ 63; decide) h52 h52a, rfl, fun j hj _ => ?_⟩, fun _ => HeightsAt.of_ones fun j hj => ?_⟩
      · have hj2 : j < 2 := hj
        interval_cases j
        · exact c0
        · exact c1
      · have hj2 : j < 2 := hj
        interval_cases j
        · exact z0
        · exact z1
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, FormsShape.blocks, Buf.block, hv0, hst, List.count_append, List.count_cons]
      omega
  exact g_drop (B := gV2) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gA6_edge gA6_cov hF2

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
