module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Zeros
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W9

/-!
# `tables`' phase G: `zeros` and the first `[constant(SEP_CONSTRAINT)]`

From `gK`, the clone and the constant copied into `zeros`' buffer and its header written at the frame's 824: `zeros`
a record (`gK_step`). Then the first `[constant(SEP_CONSTRAINT)]`: its buffer from `malloc(24)`, its leaf from
`malloc(544)` (`gV3_step` to `gM36_step`), and the leaf that builds the constant in the buffer, writes the vector's
header at the frame's 200 and moves the two forms' header from the frame's 848 to 224 (`gB36_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `vec![constant(E::ZERO); 2]`. -/
abbrev zerosJ : List FormRs := [constant 0, constant 0]

/-- G's records at `gV3`: the two forms' vector at the frame's 848, `zeros` at 824. -/
abbrev rV3 : GRecs := { rMC3 with vs := [(848, [cs1, cs2]), (824, zerosJ)], hz := [848, 824] }

/-- G's records at `gV4`: `zeros` at the frame's 824, `[constant(SEP_CONSTRAINT)]` at 200, the two forms at 224. -/
abbrev rV4 : GRecs :=
  { rMC3 with vs := [(824, zerosJ), (200, [constant sepConstraintRs]), (224, [cs1, cs2])], hz := [824, 200, 224] }

/-- A vector's header written on the frame: capacity and length `n`, the buffer `b`. -/
theorem vecHdr_frame {d : DataMem} {m0 : MachineData} {o n : Nat} {b : BitVec 64}
    (e0 : UsizeAt d (fr0 m0 + BitVec.ofNat 64 o) n) (e8 : UsizeAt d (fr0 m0 + BitVec.ofNat 64 (o + 8)) b.toNat)
    (e16 : UsizeAt d (fr0 m0 + BitVec.ofNat 64 (o + 16)) n) (hn : n < 2 ^ 63) (hb : b ≠ 0)
    (hba : b.toNat % 8 = 0) : VecHdrAt d (off (fr0 m0) o) ⟨n, b⟩ n := by
  have := Term.vecHdrAt_words (o := o) (b := ⟨n, b⟩) e0 e8 e16 (le_refl _) hn hb hba
  rwa [off]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## `zeros` -/

/-- **`zeros` a record**, from `gK` to `gV3`: the clone and the constant copied into the buffer, the header at the
frame's 824; the edge drops region 10. -/
theorem gK_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gK (GFacts rt σ0 m0 14 rK [(g 52, 48)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gV3 (GFacts rt σ0 m0 14 rV3 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGK ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gK = true := by decide
  have hun : (rK.recs.all fun q => untouched wGK.S0 0 q.1 q.2) = true := gK_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gK_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gK.regions g)[10]? = some (g 52, 48) := rfl
  obtain ⟨h52, h52a⟩ := hA.p.2 (g 52, 48) (by simp)
  have hw := List.all_eq_true.mp gK_words
  have hhd : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈
      [(⟨0, 824, 8, .lit 2⟩ : Write), ⟨0, 832, 8, .ptr 10 0⟩, ⟨0, 840, 8, .lit 2⟩] → o + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval (gK.envAt k g st.data)).toNat :=
    fun o v hmem ho => usize_has hA hm (hw _ hmem) hb0 ho
  have e8 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (824 + 8)) (g 52).toNat := by
    have := hhd 832 (.ptr 10 0) (by simp) (by omega)
    rwa [show (Sym.ptr 10 0).eval (gK.envAt k g st.data) = g 52 by
      show (gK.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h10]
      exact BitVec.add_zero _] at this
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 824) 2 := hhd 824 (.lit 2) (by simp) (by omega)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (824 + 16)) 2 := hhd 840 (.lit 2) (by simp) (by omega)
  have hhdr := vecHdr_frame e0 e8 e16 (by decide) h52 h52a
  -- the two forms copied
  obtain ⟨hcp0, hcp1⟩ := Bool.and_eq_true _ _ |>.mp gK_copies
  have hcopy : ∀ {os od : Nat}, os + 24 ≤ 2064 → od + 24 ≤ 48 → copied wGK.S0 10 od 0 os 3 = true →
      untouched wGK.S0 0 os 24 = true → Same st1.data.dmem st1.data.dmem (off (fr0 m0) os) (off (g 52) od) 24 := by
    intro os od hos hod hcp hrec
    have hmap : Mapped (gK.envAt k g st.data).mem0
        ((gK.envAt k g st.data).base 0 + BitVec.ofNat 64 os) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hut := untouched_same hm hb0 (by omega) hrec
    have hs := copy_same hm h10 (od := od) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact Same.of_two hs hut
  have hu : ∀ o, (o, 24) ∈ rK.recs → untouched wGK.S0 0 o 24 = true := fun o ho =>
    List.all_eq_true.mp gK_writes (o, 24) ho
  have hF2 : GFacts rt σ0 m0 14 rV3 [] g st1.data := GFacts.regroup hF (fun _ h => nomatch h) fun s hat => by
    obtain ⟨⟨ht, hvl, hvs⟩, hcol, hfl, hl, hfs⟩ := hat
    obtain ⟨v0, hv0⟩ := List.length_eq_one_iff.mp (show s.vecs.length = 1 from hvl)
    obtain ⟨t0, t1, hst⟩ : ∃ t0 t1, s.forms = [t0, t1] := by
      have hl' : s.forms.length = 2 := hl
      generalize s.forms = l at hl' ⊢
      rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨_, _⟩⟩⟩ <;> first | exact ⟨_, _, rfl⟩ | simp at hl'
    have f0 := hfs 0 (by decide) (by simp [hst])
    have f1 := hfs 1 (by decide) (by simp [hst])
    have fv := hvs 0 (by decide) (by simp [hv0])
    simp only [hst, hv0, List.getElem_cons_zero, List.getElem_cons_succ] at f0 f1 fv
    have s0 := hcopy (os := 408) (od := 0) (by omega) (by omega) hcp0 (hu 408 (by decide))
    have s1 := hcopy (os := 56) (od := 24) (by omega) (by omega) hcp1 (hu 56 (by decide))
    have c0 := FormAt.move f1.1 s0 fun _ _ => rfl
    have c1 := FormAt.move f0.1 s1 fun _ _ => rfl
    have z0 := HeightsAt.move_one (f1.2 (by decide)) s0
    have z1 := HeightsAt.move_one (f0.2 (by decide)) s1
    refine ⟨{ s with forms := [], vecs := [v0, ⟨⟨2, g 52⟩, [t1, t0]⟩] },
      ⟨⟨ht, rfl, fun i h _ => ?_⟩, hcol, hfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · have hi2 : i < 2 := h
      interval_cases i
      · exact ⟨fv.1, fun _ => fv.2 (by decide)⟩
      · refine ⟨⟨hhdr, rfl, fun j hj _ => ?_⟩, fun _ => HeightsAt.of_ones fun j hj => ?_⟩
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
  exact g_drop (B := gV3) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gK_edge gK_cov hF2

/-! ## The first `[constant(SEP_CONSTRAINT)]`'s blocks -/

/-- **`malloc(24)`**, from `gV3` to `gM35`: the vector's buffer null or a new block. -/
theorem gV3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gV3 (GFacts rt σ0 m0 14 rV3 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM35 (GMal rt σ0 m0 14 rV3 [] 28 24) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGV3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gV3_regs
  have hA0 : Std0 gV3 = true := by decide
  have hun : (rV3.recs.all fun q => untouched wGV3.S0 0 q.1 q.2) = true := gV3_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gV3_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM35) (padF := fun g => []) hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gV3_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM35` to `gB35`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM35_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM35 (GMal rt σ0 m0 14 rV3 [] 28 24) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB35 (GFacts rt σ0 m0 14 rV3 [(g' 28, 24)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM35 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 28 ≠ 0 := fun h0 => by
    have := (zero_test (.var 28) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM35) (B := gB35) (n := 14) (r := rV3) (pad := []) (j := 28) (sz := 24) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rV3 [] 28 24 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM35_edge gM35_within
  rw [show gOf [] (gM35.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB35` to `gM36`: the constant's leaf null or a new block. -/
theorem gB35_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB35 (GFacts rt σ0 m0 14 rV3 [(g 28, 24)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM36 (GMal rt σ0 m0 14 rV3 [(g' 28, 24)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB35 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB35_regs
  have hA0 : Std0 gB35 = true := by decide
  have hun : (rV3.recs.all fun q => untouched wGB35.S0 0 q.1 q.2) = true := gB35_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB35_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM36) (padF := fun g => [(g 28, 24)]) hmal hSr hpre hA0 (by decide) rfl
    rfl rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB35_call
    (by decide) hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM36` to `gB36`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM36_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM36 (GMal rt σ0 m0 14 rV3 [(g 28, 24)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB36
        (GFacts rt σ0 m0 14 rV3 [(g' 28, 24), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM36 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM36) (B := gB36) (n := 14) (r := rV3) (pad := [(g 28, 24)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rV3 [(g 28, 24)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM36_edge gM36_within
  rw [show gOf [] (gM36.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-! ## The first `[constant(SEP_CONSTRAINT)]` a record -/

/-- **`[constant(SEP_CONSTRAINT)]` a record at the frame's 200**, from `gB36` to `gV4`: the constant built in the
buffer, the header at the frame's 200, the two forms' header moved from the frame's 848 to 224; the edge drops
regions 10 and 11. -/
theorem gB36_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB36 (GFacts rt σ0 m0 14 rV3 [(g 28, 24), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gV4 (GFacts rt σ0 m0 14 rV4 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB36 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB36 = true := by decide
  have hun : (rV3.recs.all fun q => untouched wGB36.S0 0 q.1 q.2) = true := gB36_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB36_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (gB36.regions g)[10]? = some (g 28, 24) := rfl
  have h11 : (gB36.regions g)[11]? = some (g 49, 544) := rfl
  obtain ⟨h28, h28a⟩ := hA.p.2 (g 28, 24) (by simp)
  have hw := List.all_eq_true.mp gB36_words
  have hc := inline_constE hA hm h10 (o := 0) (by omega) h11 sepConstraintRs sepL rfl rfl rfl
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) gB36_len
  have hhd : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈
      [(⟨0, 200, 8, .lit 1⟩ : Write), ⟨0, 208, 8, .ptr 10 0⟩, ⟨0, 216, 8, .lit 1⟩] → o + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval (gB36.envAt k g st.data)).toNat :=
    fun o v hmem ho => usize_has hA hm (hw _ (List.mem_append_right _ hmem)) hb0 ho
  have e8 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (200 + 8)) (g 28).toNat := by
    have := hhd 208 (.ptr 10 0) (by simp) (by omega)
    rwa [show (Sym.ptr 10 0).eval (gB36.envAt k g st.data) = g 28 by
      show (gB36.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq h10]
      exact BitVec.add_zero _] at this
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 200) 1 := hhd 200 (.lit 1) (by simp) (by omega)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (200 + 16)) 1 := hhd 216 (.lit 1) (by simp) (by omega)
  have hhdr := vecHdr_frame e0 e8 e16 (by decide) h28 h28a
  -- the two forms' header moved
  have hmove : ∀ {fs : List FormRs} {v : FormsShape}, FormsAt st1.data.dmem (off (fr0 m0) 848) fs v →
      FormsAt st1.data.dmem (off (fr0 m0) 224) fs v := by
    intro fs v hv
    have hmap : Mapped (gB36.envAt k g st.data).mem0
        ((gB36.envAt k g st.data).base 0 + BitVec.ofNat 64 848) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hut := untouched_same hm hb0 (o := 848) (n := 24) (by omega)
      (List.all_eq_true.mp gB36_writes (848, 24) (by decide))
    have hs := copy_same hm hb0 (od := 224) (by omega) gB36_moved hmap
    rw [Env.base_eq hb0] at hs
    exact FormsAt.move hv (Same.of_two hs hut) fun _ _ => rfl
  have hF2 : GFacts rt σ0 m0 14 rV4 [] g st1.data := GFacts.regroup hF (fun _ h => nomatch h) fun s hat => by
    obtain ⟨⟨ht, hvl, hvs⟩, hcol, hfl, hl, hfs⟩ := hat
    obtain ⟨v0, v1, hv⟩ : ∃ v0 v1, s.vecs = [v0, v1] := by
      have hl' : s.vecs.length = 2 := hvl
      generalize s.vecs = l at hl' ⊢
      rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨_, _⟩⟩⟩ <;> first | exact ⟨_, _, rfl⟩ | simp at hl'
    have hf0 : s.forms = [] := List.length_eq_zero_iff.mp hl
    have fv0 := hvs 0 (by decide) (by simp [hv])
    have fv1 := hvs 1 (by decide) (by simp [hv])
    simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at fv0 fv1
    refine ⟨{ s with vecs := [v1, ⟨⟨1, g 28⟩, [some (constNode (g 49) sepConstraintRs)]⟩, v0] },
      ⟨⟨ht, rfl, fun i h _ => ?_⟩, hcol, hfl, hl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    · have hi3 : i < 3 := h
      interval_cases i
      · exact ⟨fv1.1, fun _ => fv1.2 (by decide)⟩
      · refine ⟨⟨hhdr, rfl, fun j hj _ => ?_⟩, fun _ j hj => ⟨0, ?_, le_refl _⟩⟩
        · have hj1 : j < 1 := hj
          interval_cases j
          exact hc
        · obtain rfl : j = 0 := by have hj1 : j < 1 := hj; omega
          have h8 := usize_has hA hm (hw ⟨10, 0 + 8, 8, .lit 0⟩ (by simp [formWr])) h10
            (by show 0 + 8 + 8 ≤ 24; omega)
          have h0 : ((Sym.lit 0).eval (gB36.envAt k g st.data)).toNat = 0 := rfl
          rw [h0] at h8
          exact h8
      · exact ⟨hmove fv0.1, fun _ => fv0.2 (by decide)⟩
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, FormsShape.blocks, Buf.block, hv, hf0, constNode_blocks, List.count_append,
        List.count_cons]
      omega
  refine g_drop (B := gV4) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB36_edge gB36_cov hF2 (funext fun j => ?_)
  by_cases hj : j = 28
  · subst hj
    show (gB36.envAt k g st.data).base 10 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h10]
    exact BitVec.add_zero _
  · have hj' : (j == 28) = false := by simpa using hj
    rw [gOf, show sv σ28 j = .var j by simp [sv, σ28, List.lookup, hj']]
    rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
