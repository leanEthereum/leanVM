module

public import ProverX64V3Clmul.Shim.Steps
public import ProverX64V3Clmul.Shim.Edges.Name
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the drop loops' edges, the columns

Each edge for either loop, from a leaf of the walk from one cut to the next cut's facts
(`Shim/Edges.lean`).

- `inner_skip`, `inner_free`: a column without a block, or its `free`;
- `inner_next`, `inner_cols`: to the next column or past them.
-/


namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- A column's capacity word, its test against `0`. -/
theorem col_cap0 (hr : RunOk PR c x r) {A : Cut2} (hA7 : A.rs[7]? = some (46, 24)) {i j : Nat}
    {todo : List HeapBlock} {g : Nat → BitVec 64} {s : MachineState}
    (hrt : Rt c todo r.dh s.data.dmem) (hcb : r.colsB i ⊆ todo) (hi : i < r.wlen)
    (hcol : ColAt r i j g) :
    (SBool.cmp .eq .W64 (.load 7 0 8) (.lit 0)).eval (A.envAt c.k g s.data) =
      (BitVec.ofNat 64 (fieldOf r.dh (r.colA i j) 0) == 0#64) := by
  have hl : (Sym.load 7 0 8).eval (A.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf r.dh (r.colA i j) 0) :=
    col_load hr hrt hi hcol.lt hcb rfl ((base_of hA7).trans hcol.addr) (k := 0) rfl (by decide)
  rw [eval_cmp0, hl]

/-- A column of capacity `0` owns no block. -/
theorem Run.col_nil {r : Run} {i j : Nat} (h : fieldOf r.dh (r.colA i j) 0 = 0) : r.col i j = [] := by
  rw [Run.col, h]
  rfl

/-- A column of nonzero capacity owns its buffer. -/
theorem Run.col_cons {r : Run} {i j : Nat} (h : fieldOf r.dh (r.colA i j) 0 ≠ 0) :
    r.col i j = [(BitVec.ofNat 64 (fieldOf r.dh (r.colA i j) 1), 24 * fieldOf r.dh (r.colA i j) 0)] := by
  simp only [Run.col, vecBlock, h, ↓reduceIte]

/-- **No block for the column**: the column's facts past its test. -/
theorem inner_skip (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i j : Nat} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i j) g s (rtRel c.σ₀.own))
    (hc : (SBool.cmp .eq .W64 (.load 7 0 8) (.lit 0)).eval ((lInnerHead L st).envAt c.k g s.data) =
      true) :
    At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PCol C c x r st i j) g s (rtRel c.σ₀.own) := by
  obtain ⟨hp, hcol⟩ := hA.p
  have h := col_cap0 hr (A := lInnerHead L st) rfl hp.lf.rt (fun b hb ↦ by simp [hb]) hp.lt hcol
  rw [hc] at h
  have h0 : fieldOf r.dh (r.colA i j) 0 = 0 :=
    ofNat_word_0 (d := r.dh) (a := r.colA i j + BitVec.ofNat 64 (8 * 0)) h.symm
  have htodo : r.cols i j = r.cols i (j + 1) := by
    rw [Run.cols_succ hcol.lt, Run.col_nil h0, List.nil_append]
  exact { hA with p := ⟨htodo ▸ hp, hcol⟩ }

/-- **A column's `free`**: the column's call leaf to the cut past it. -/
theorem inner_free (he : EntryHyp c x R) (hr : RunOk PR c x r) (hfree : FreeSpec c.rt c.S)
    {L : LoopIdx} {st : Bool} {i j : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i j) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lInnerHead L st).envAt c.k g s.data) S s1.data)
    (hpc : Stop.Ok ((lInnerHead L st).envAt c.k g s.data) c.k s1 (.call "free" (lInnerCol L st).i))
    (hc : (SBool.cmp .eq .W64 (.load 7 0 8) (.lit 0)).eval ((lInnerHead L st).envAt c.k g s.data) =
      false)
    (hrdi : S.reg .rdi = some (.load 7 8 8)) (hw : writesWithin S [(0, 0, 8)] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hok : callOk2 [] [] [] (lInnerHead L st) (lInnerCol L st) 8 S [(0, 0, 8)] [] [] = true)
    (hcv : ((lInnerHead L st).dirty ++ [(0, 0, 8)] ++ []).all
      (covered [] (exOf [] []) (lInnerHead L st) (lInnerCol L st)) = true) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH (lInnerCol L st) (PCol C c x r st i j) g s2 (rtRel c.σ₀.own)) s1 := by
  obtain ⟨hp, hcol⟩ := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have hcbs : r.colsB i ⊆ r.cols i j ++ r.colsB i ++ r.rest i := fun b hb ↦ by simp [hb]
  have h := col_cap0 hr (A := lInnerHead L st) rfl hrt hcbs hi hcol
  rw [hc] at h
  have h0 : fieldOf r.dh (r.colA i j) 0 ≠ 0 :=
    ofNat_word_ne0 (d := r.dh) (a := r.colA i j + BitVec.ofNat 64 (8 * 0)) h.symm
  -- `b` opaque: the kernel would otherwise unfold the block's words when checking `htodo`.
  obtain ⟨b, hbdef⟩ : ∃ b : HeapBlock, b = (BitVec.ofNat 64 (fieldOf r.dh (r.colA i j) 1),
    24 * fieldOf r.dh (r.colA i j) 0) := ⟨_, rfl⟩
  have htodo : r.cols i j ++ r.colsB i ++ r.rest i = b :: (r.cols i (j + 1) ++ r.colsB i ++ r.rest i) := by
    -- Over variables: `simp` on the blocks themselves makes the kernel unfold their words.
    have ha : ∀ (b0 : HeapBlock) (A B C : List HeapBlock),
        [b0] ++ A ++ B ++ C = b0 :: (A ++ B ++ C) := by simp
    rw [hbdef, Run.cols_succ hcol.lt, Run.col_cons h0]
    exact ha _ _ _ _
  have hnd := hrt.nodup
  rw [htodo] at hnd
  have hnot := (List.nodup_cons.mp hnd).1
  have hcb := Run.colsB_eq (hr.ccap_ne hi hcol.lt)
  have hwbm : r.wblk ∈ r.cols i (j + 1) ++ r.colsB i ++ r.rest i :=
    List.mem_append_right _ (wblk_rest hr hi)
  have hcbm : r.cblk i ∈ r.cols i (j + 1) ++ r.colsB i ++ r.rest i := by simp [hcb]
  refine free_call he hfree rfl rfl hA hrt hp.lf.df hm hpc rfl hw (by rfl) hrsp (sg := [])
    (b := b) (by rw [htodo]; exact List.mem_cons_self) ?_ hok hcv ?_ (le_refl _)
    (fun d q hq ↦ ?_) (fun _ _ hq ↦ (List.not_mem_nil hq).elim) fun s2 hrt2 hdf hb ↦ ?_
  · rw [hbdef]
    exact (hm.regs .rdi _ hrdi).trans (col_load hr hrt hi hcol.lt hcbs rfl
      ((base_of rfl).trans hcol.addr) (k := 1) rfl (by decide))
  · intro r' bb n h6 hr' t ht
    have hr7 : r' = 6 ∨ r' = 7 := by
      have := regions_lt hr'
      simp [lInnerHead, lInner, mk, baseRs] at this
      omega
    rcases hr7 with rfl | rfl
    · rw [region_get (A := lInnerHead L st) (j := 41) (n := 48) rfl, Option.some.injEq,
        Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      rw [hp.elem]
      obtain ⟨he', hlt⟩ := elem_in hr hi ht
      exact ⟨r.wblk, by rw [htodo]; exact List.mem_cons_of_mem _ hwbm,
        fun h ↦ hnot (h ▸ hwbm), he' ▸ inRange_blk hrt (by rw [htodo]; exact List.mem_cons_of_mem _ hwbm) hlt⟩
    · rw [region_get (A := lInnerHead L st) (j := 46) (n := 24) rfl, Option.some.injEq,
        Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      rw [hcol.addr]
      obtain ⟨he', hlt⟩ := col_in hr hi hcol.lt ht
      exact ⟨r.cblk i, by rw [htodo]; exact List.mem_cons_of_mem _ hcbm,
        fun h ↦ hnot (h ▸ hcbm), he' ▸ inRange_blk hrt (by rw [htodo]; exact List.mem_cons_of_mem _ hcbm) hlt⟩
  · simp only [lInnerCol, lInner, mk, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_elem rfl hp.lf.wptr hp.idx hp.elem
    · exact alias_col rfl (show g 45 = g 46 + 8#64 by rw [hcol.field, hcol.addr])
  · rw [htodo, List.erase_cons_head] at hrt2
    exact ⟨⟨hp.lf.mono hrt2 hdf hb fun _ _ ↦ rfl, hp.idx, hp.elem, hp.lt⟩, hcol⟩

/-- The columns-left test past column `j`. -/
theorem left_test {i j : Nat} {g : Nat → BitVec 64} (hcol : ColAt r i j g) {A : Cut2} {k : Nat}
    {d : MachineData} :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 44) (.lit 1)) (.lit 0)).eval (A.envAt k g d) =
      (BitVec.ofNat 64 (r.nc i - j) - 1#64 == 0#64) := by
  have h44 : (Sym.var 44).eval (A.envAt k g d) = BitVec.ofNat 64 (r.nc i - j) := hcol.left
  rw [eval_cmp, eval_sub, h44, eval_lit, eval_lit]

/-- **To the next column.** -/
theorem inner_next (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {a ret : Nat} {i j : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInner a ret st) (PCol C c x r st i j) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lInner a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lInnerHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 44) (.lit 1)) (.lit 0)).eval
      ((lInner a ret st).envAt c.k g s.data) = false)
    (hw : writesWithin S [] = true)
    (hok : edgeOk2 sigII (lInner a ret st) (lInnerHead L st) 7 S [] = true)
    (hcv : ((lInner a ret st).dirty ++ []).all
      (covered sigII [] (lInner a ret st) (lInnerHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i (j + 1))
      (gOf sigII ((lInner a ret st).envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
  obtain ⟨hp, hcol⟩ := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have hlt : r.nc i < 2 ^ 64 := LibcWitness.wordOf_lt _ _
  rw [left_test hcol] at hc
  have hj : j + 1 < r.nc i := by
    have := hcol.lt
    by_contra hge
    rw [show r.nc i - j = 1 by omega] at hc
    exact absurd hc (by decide)
  have hcb := Run.colsB_eq (hr.ccap_ne hi hcol.lt)
  have hnd := hrt.nodup
  have hcbm : r.cblk i ∈ r.cols i (j + 1) ++ r.colsB i := by simp [hcb]
  have hne : r.wblk ≠ r.cblk i := (ne_of_nodup hnd hcbm (wblk_rest hr hi)).symm
  have hrt1 := (leaf_rt he rfl hA hm hw (by rfl) hrt).1
  have hg : ∀ j, (j < 40 ∨ 47 ≤ j) → gOf sigII ((lInner a ret st).envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_out (by decide) _ hj
  have h41 : gOf sigII ((lInner a ret st).envAt c.k g s.data) 41 = r.elem i := hp.elem
  have h46 : gOf sigII ((lInner a ret st).envAt c.k g s.data) 46 = r.colA i (j + 1) := by
    show (Sym.bin .add .W64 (.lit 24) (.var 46)).eval _ = _
    rw [eval_add, eval_lit, r.colA_succ]
    exact congrArg (24#64 + ·) hcol.addr
  have h45 : gOf sigII ((lInner a ret st).envAt c.k g s.data) 45 = r.colA i (j + 1) + 8#64 := by
    show (Sym.bin .add .W64 (.lit 24) (.var 45)).eval _ = _
    rw [eval_add, eval_lit, r.colA_succ]
    show 24#64 + g 45 = _
    rw [hcol.field, BitVec.add_assoc]
  have h44 : gOf sigII ((lInner a ret st).envAt c.k g s.data) 44 =
      BitVec.ofNat 64 (r.nc i - (j + 1)) := by
    show (Sym.bin .sub .W64 (.var 44) (.lit 1)).eval _ = _
    rw [eval_sub, eval_lit]
    show g 44 - _ = _
    rw [hcol.left, show r.nc i - j = r.nc i - (j + 1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  refine next_edge he rfl hA hrt hp.lf.df hm hpc hok (by rfl) hcv ?_ ?_
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf hb ↦
      ⟨⟨hp.lf.mono hrt' hdf hb hg, hp.idx, h41, hi⟩, hj, hcol.cv, h44, h45, h46⟩
  · refine fresh2_col he hr (A := lInner a ret st) rfl rfl hA
      (fun r hr ↦ by interval_cases r <;> rfl) (by simp [lInnerHead, lInner, mk, baseRs])
      ⟨by show 6 ∈ [6, 7]; decide, by show 7 ∈ [6, 7]; decide⟩ hrt1
      (List.mem_append_right _ (wblk_rest hr hi)) (List.mem_append_left _ hcbm) hne hi hj ?_ ?_
      (by decide : 6 ≤ 7)
    · rw [Cut.regions_get]
      show some (gOf sigII _ 41, 48) = _
      rw [h41]
    · rw [Cut.regions_get]
      show some (gOf sigII _ 46, 24) = _
      rw [h46]
  · intro q hq
    simp only [lInnerHead, lInner, mk, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_elem rfl hp.lf.wptr hp.idx h41
    · exact alias_col rfl (by rw [h45, h46])

/-- **Past the columns.** -/
theorem inner_cols (he : EntryHyp c x R) {L : LoopIdx} {st : Bool}
    {a ret : Nat} {i j : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInner a ret st) (PCol C c x r st i j) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lInner a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lColsHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 44) (.lit 1)) (.lit 0)).eval
      ((lInner a ret st).envAt c.k g s.data) = true)
    (hok : edgeOk2 [] (lInner a ret st) (lColsHead L st) 7 S [] = true)
    (hcv : ((lInner a ret st).dirty ++ []).all (covered [] [] (lInner a ret st) (lColsHead L st)) =
      true) :
    At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i) g s1 (rtRel c.σ₀.own) := by
  obtain ⟨hp, hcol⟩ := hA.p
  have hlt : r.nc i < 2 ^ 64 := LibcWitness.wordOf_lt _ _
  rw [left_test hcol] at hc
  have hj : j + 1 = r.nc i := by
    have := hcol.lt
    by_contra hne
    have h2 : 1 < r.nc i - j := by omega
    have h1 : BitVec.ofNat 64 (r.nc i - j) = BitVec.ofNat 64 1 := by
      have := beq_iff_eq.mp hc
      bv_omega
    have := (ofNat_eq_iff (by omega) (by decide)).mp h1
    omega
  have htodo : r.cols i (j + 1) ++ r.colsB i ++ r.rest i = r.colsB i ++ r.rest i := by
    rw [hj, Run.cols_nc, List.nil_append]
  have h := next_edge he rfl hA hp.lf.rt hp.lf.df hm hpc (σ := []) (p := 7) (lim := []) hok (by rfl) hcv
    (fresh2_none (B := lColsHead L st) (by simp [lColsHead, lCols, mk, baseRs]))
    (fun q hq ↦ by
      simp only [lColsHead, lCols, mk, List.mem_singleton] at hq
      subst hq
      exact alias_elem rfl hp.lf.wptr hp.idx hp.elem)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (P' := PCols C c x r st i) fun hrt' hdf hb ↦
      ⟨⟨hp.lf.mono (htodo ▸ hrt') hdf hb fun _ _ ↦ rfl, hp.idx, hp.elem, hp.lt⟩, hcol.cv⟩
  rwa [gOf_nil] at h

end

end

end ProverX64V3Clmul.Shim
