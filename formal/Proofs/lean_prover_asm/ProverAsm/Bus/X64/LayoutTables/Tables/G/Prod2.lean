module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W3

/-!
# `tables`' phase G: `prod(b, v_fp, 0) + prod(b, fp, 0)`

From `gA2`, `prod(b, v_fp, 0)` is built inline at the frame's 200 and becomes a record at `gD1` (`gA2_step` to
`gB4_step`), `prod(b, fp, 0)` likewise at the frame's 408 by `gD2` (`gD1_step` to `gB6_step`), and
`<Form as Add>::add` writes their sum at the frame's 24 (`gD2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `state_derived`'s next `pc`: `prod(b, v_pc, 0) + prod(b, pc, 1) + col(pc, 1)`. -/
abbrev nextPc : FormRs := nextPc2.add (col 0 1)

/-- G's records at `gD1`: the next `pc`, `prod(b, v_fp, 0)` at the frame's 200. -/
abbrev rD1 : GRecs := { rJ with fs := [(56, nextPc), (200, prod 13 7 0)] }

/-- G's records at `gD2`: the above, `prod(b, fp, 0)` at the frame's 408. -/
abbrev rD2 : GRecs := { rJ with fs := [(56, nextPc), (200, prod 13 7 0), (408, prod 13 1 0)] }

/-- G's records at `gA3`: the next `pc`, `prod(b, v_fp, 0) + prod(b, fp, 0)` at the frame's 24. -/
abbrev rA3 : GRecs := { rJ with fs := [(56, nextPc), (24, (prod 13 7 0).add (prod 13 1 0))] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## `prod(b, v_fp, 0)`, inline -/

/-- **`malloc(16)`**, from `gA2` to `gM3`: `prod(b, v_fp, 0)`'s key's buffer null or a new block. -/
theorem gA2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gA2 (GFacts rt σ0 m0 14 rA2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gM3 (GMal rt σ0 m0 14 rA2 [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGA2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gA2_regs
  have hA0 : Std0 gA2 = true := by decide
  have hun : (rA2.recs.all fun q => untouched wGA2.S0 0 q.1 q.2) = true := gA2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gA2_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := gM3) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gA2_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `gM3` to `gB3`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM3_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM3 (GMal rt σ0 m0 14 rA2 [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB3 (GFacts rt σ0 m0 14 rA2 [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM3) (B := gB3) (n := 14) (r := rA2) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 14 rA2 [] 48 16 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM3_edge gM3_within
  rw [show gOf [] (gM3.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `gB3` to `gM4`: the key `[min(b, v_fp), max(b, v_fp)] = [7, 13]` in region 10
(ghosts 50, 51), the leaf null or a new block. -/
theorem gB3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB3 (GFacts rt σ0 m0 14 rA2 [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM4
        (fun g d => GMal rt σ0 m0 14 rA2 [(g 48, 16)] 49 544 g d ∧ Key2 7 13 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h38 : g 38 = 7 := hA.p.1.2.1.2 7 (by omega)
  have h39 : g 39 = 13 := hA.p.1.2.1.2 8 (by omega)
  have hk : ∀ d2, Key2 7 13 (gC [(50, minV 38 39), (51, maxV 38 39)] [(.rax, 49)] [] (gB3.envAt k g st.data) d2) :=
    fun d2 => by
      have e38 : (gB3.envAt k g st.data).vars 38 = 7 := h38
      have e39 : (gB3.envAt k g st.data).vars 39 = 13 := h39
      refine ⟨?_, ?_⟩
      · show (minV 38 39).eval (gB3.envAt k g st.data) = 7
        simp only [minV, Sym.eval, SBool.eval, e38, e39]
        decide
      · show (maxV 38 39).eval (gB3.envAt k g st.data) = 13
        simp only [maxV, Sym.eval, SBool.eval, e38, e39]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB3_regs
  have hA0 : Std0 gB3 = true := by decide
  have hun : (rA2.recs.all fun q => untouched wGB3.S0 0 q.1 q.2) = true := gB3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB3_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  exact g_malloc (B := gM4) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl
    (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB3_call (by decide) hr1 hr2
    (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 7 13) hk

/-- **The leaf**, from `gM4` to `gB4`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gM4 (fun g d => GMal rt σ0 m0 14 rA2 [(g 48, 16)] 49 544 g d ∧ Key2 7 13 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB4
        (fun g d => GFacts rt σ0 m0 14 rA2 [(g 48, 16), (g 49, 544)] g d ∧ Key2 7 13 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM4) (B := gB4) (n := 14) (r := rA2) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rA2 [(g 48, 16)] 49 544 g' d ∧ Key2 7 13 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM4_edge gM4_within
  rw [show gOf [] (gM4.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(b, v_fp, 0)` a record**, from `gB4` to `gD1`: the leaf writes the form at the frame's 200, and the edge
drops regions 10 and 11, its blocks. -/
theorem gB4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB4 (fun g d => GFacts rt σ0 m0 14 rA2 [(g 48, 16), (g 49, 544)] g d ∧ Key2 7 13 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gD1 (GFacts rt σ0 m0 14 rD1 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB4 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB4 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rA2.recs.all fun q => untouched wGB4.S0 0 q.1 q.2) = true := gB4_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB4_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB4.regions g)[10]? = some (g 48, 16) := rfl
  have h11 : (gB4.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 200) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB4_inline gB4_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB4.envAt k g st.data)).toNat) = [7, 13] := by
    show [(g 50).toNat, (g 51).toNat] = [7, 13]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 7) (b := 13) (by decide)] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [7, 13], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD1 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD1) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB4_edge gB4_cov hF2

/-! ## `prod(b, fp, 0)`, inline -/

/-- **`malloc(16)`**, from `gD1` to `gM5`: `prod(b, fp, 0)`'s key's buffer null or a new block. -/
theorem gD1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gD1 (GFacts rt σ0 m0 14 rD1 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gM5 (GMal rt σ0 m0 14 rD1 [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD1_regs
  have hA0 : Std0 gD1 = true := by decide
  have hun : (rD1.recs.all fun q => untouched wGD1.S0 0 q.1 q.2) = true := gD1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD1_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := gM5) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD1_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The key's buffer**, from `gM5` to `gB5`. -/
theorem gM5_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM5 (GMal rt σ0 m0 14 rD1 [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB5 (GFacts rt σ0 m0 14 rD1 [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM5 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM5) (B := gB5) (n := 14) (r := rD1) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 14 rD1 [] 48 16 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM5_edge gM5_within
  rw [show gOf [] (gM5.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The key and `malloc(544)`**, from `gB5` to `gM6`: the key `[min(b, fp), max(b, fp)] = [1, 13]`. -/
theorem gB5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB5 (GFacts rt σ0 m0 14 rD1 [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM6
        (fun g d => GMal rt σ0 m0 14 rD1 [(g 48, 16)] 49 544 g d ∧ Key2 1 13 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h32 : g 32 = 1 := hA.p.1.2.1.2 1 (by omega)
  have h39 : g 39 = 13 := hA.p.1.2.1.2 8 (by omega)
  have hk : ∀ d2, Key2 1 13 (gC [(50, minV 32 39), (51, maxV 32 39)] [(.rax, 49)] [] (gB5.envAt k g st.data) d2) :=
    fun d2 => by
      have e32 : (gB5.envAt k g st.data).vars 32 = 1 := h32
      have e39 : (gB5.envAt k g st.data).vars 39 = 13 := h39
      refine ⟨?_, ?_⟩
      · show (minV 32 39).eval (gB5.envAt k g st.data) = 1
        simp only [minV, Sym.eval, SBool.eval, e32, e39]
        decide
      · show (maxV 32 39).eval (gB5.envAt k g st.data) = 13
        simp only [maxV, Sym.eval, SBool.eval, e32, e39]
        decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB5_regs
  have hA0 : Std0 gB5 = true := by decide
  have hun : (rD1.recs.all fun q => untouched wGB5.S0 0 q.1 q.2) = true := gB5_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB5_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  exact g_malloc (B := gM6) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl
    (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB5_call (by decide) hr1 hr2
    (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 1 13) hk

/-- **The leaf**, from `gM6` to `gB6`. -/
theorem gM6_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gM6 (fun g d => GMal rt σ0 m0 14 rD1 [(g 48, 16)] 49 544 g d ∧ Key2 1 13 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB6
        (fun g d => GFacts rt σ0 m0 14 rD1 [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 13 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM6 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM6) (B := gB6) (n := 14) (r := rD1) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rD1 [(g 48, 16)] 49 544 g' d ∧ Key2 1 13 g') hA.p) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM6_edge gM6_within
  rw [show gOf [] (gM6.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p

/-- **`prod(b, fp, 0)` a record**, from `gB6` to `gD2`: the leaf writes the form at the frame's 408, and the edge
drops regions 10 and 11. -/
theorem gB6_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB6 (fun g d => GFacts rt σ0 m0 14 rD1 [(g 48, 16), (g 49, 544)] g d ∧ Key2 1 13 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gD2 (GFacts rt σ0 m0 14 rD2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB6 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB6 = true := by decide
  have hA1 := hA.reP hA.p.1
  have hun : (rD1.recs.all fun q => untouched wGB6.S0 0 q.1 q.2) = true := gB6_writes
  have hF := GFacts.leaf hpre hS hA1 hA0 hm gB6_within (fun h => cutG_lim hA1 (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB6.regions g)[10]? = some (g 48, 16) := rfl
  have h11 : (gB6.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp)
  have hform := inline_form hA hm hb0 (o := 408) (by omega) (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide)
    h48 h48a (ks := [.var 50, .var 51]) rfl gB6_inline gB6_len
  have hks : ([Sym.var 50, .var 51].map fun s => (s.eval (gB6.envAt k g st.data)).toNat) = [1, 13] := by
    show [(g 50).toNat, (g 51).toNat] = [1, 13]
    rw [hA.p.2.1, hA.p.2.2]
    rfl
  rw [hks, prod_term (a := 1) (b := 13) (by decide)] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, [1, 13], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 2)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rD2 [] g st1.data := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD2) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p.1
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB6_edge gB6_cov hF2

/-! ## `prod(b, v_fp, 0) + prod(b, fp, 0)` -/

/-- **`prod(b, v_fp, 0) + prod(b, fp, 0)`**, from `gD2` to `gA3`: the sum at the frame's 24. -/
theorem gD2_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gD2 (GFacts rt σ0 m0 14 rD2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA3
      (GFacts rt σ0 m0 14 rA3 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gD2_regs
  have hA0 : Std0 gD2 = true := by decide
  have hw := callOk2_within gD2_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rD2.recs.all fun q => untouched wGD2.S0 0 q.1 q.2) = true := gD2_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  exact g_formAdd (rk := { rJ with fs := [(56, nextPc)] }) hadd hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl
    rfl rfl (by decide) (prod_sorted _ _ _) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod
    (by decide) (by decide) gD2_call (by decide) hr1 hr2 hr3 hr4 (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
