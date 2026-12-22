module

public import ProverX64V3Clmul.Shim.Steps
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the drop loops' edges

Each edge of a drop loop, for either loop: from a leaf of the walk from one cut (its state `S`, its
conditions' values, its checks the hypotheses) to the next cut's facts. `Loop1` and `Loop2` apply
them to the walks.

- `head_skip`, `head_free`: past the element's name (no block, or its `free`);
- `name_inner`, `name_cols`: to the first column, or past the columns (none);
- `inner_free`: a column's `free`; `inner_next`, `inner_cols`: to the next column or past them;
- `cols_free`: the columns' buffer's `free`; `cols_head`, `cols_done`: to the next element or
  past the elements;
- `entry_head`, `entry_done`: the loop's entry.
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

/-- At element `i`, its name's capacity is `0` exactly when the walk's test says. -/
theorem head_name0 (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i : Nat} {g : Nat → BitVec 64}
    {s : MachineState} (hp : PHead C c x r st i g s.data) :
    (SBool.cmp .eq .W64 (.load 6 0 8) (.lit 0)).eval ((lHead L st).envAt c.k g s.data) =
      (BitVec.ofNat 64 (r.ef i 0) == 0#64) := by
  have hl : (Sym.load 6 0 8).eval ((lHead L st).envAt c.k g s.data) = BitVec.ofNat 64 (r.ef i 0) :=
    elem_load hr hp.lf.rt (fun b hb ↦ by simp [hb]) hp.lt rfl ((base_of rfl).trans hp.elem)
      (k := 0) rfl (by decide)
  rw [eval_cmp0, hl]

/-- **No block for the name**: the head's leaf at the name's cut. -/
theorem head_skip (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i : Nat}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lHead L st) (PHead C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lHead L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lName L st).i))
    (hc : (SBool.cmp .eq .W64 (.load 6 0 8) (.lit 0)).eval ((lHead L st).envAt c.k g s.data) = true)
    (hok : edgeOk2 [] (lHead L st) (lName L st) 7 S [] = true)
    (hcv : ((lHead L st).dirty ++ []).all (covered [] [] (lHead L st) (lName L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lName L st) (PName C c x r st i) g s1 := by
  have hp := hA.p
  have h0 : r.ef i 0 = 0 := by
    have h := head_name0 (L := L) hr hp
    rw [hc] at h
    exact ofNat_word_0 (d := r.dh) (a := r.elem i + BitVec.ofNat 64 (8 * 0)) h.symm
  have htodo : r.elems i ++ r.wb ++ r.bl = r.cols i 0 ++ r.colsB i ++ r.rest i := by
    rw [Run.elems_succ hp.lt]
    simp [Run.rest, Run.nameB, vecBlock, h0]
  have h := next_edge (B := lName L st) (P' := PName C c x r st i) he rfl hA hp.lf.rt hp.lf.df hm hpc
    (σ := []) (p := 7) (lim := []) hok (by rfl) hcv (fresh2_none (by simp [lName, mk, baseRs]))
    (fun q hq ↦ by
      simp only [lName, mk, List.mem_singleton] at hq
      subst hq
      exact alias_elem rfl hp.lf.wptr hp.idx hp.elem)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt hdf hb ↦
      ⟨hp.lf.mono (htodo ▸ hrt) hdf hb fun _ _ ↦ rfl, hp.idx, hp.elem, hp.lt⟩
  rwa [gOf_nil] at h

/-- **The name's `free`**: the head's call leaf to the name's cut. -/
theorem head_free (he : EntryHyp c x R) (hr : RunOk PR c x r) (hfree : FreeSpec c.rt c.S)
    {L : LoopIdx} {st : Bool} {i : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lHead L st) (PHead C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lHead L st).envAt c.k g s.data) S s1.data)
    (hpc : Stop.Ok ((lHead L st).envAt c.k g s.data) c.k s1 (.call "free" (lName L st).i))
    (hc : (SBool.cmp .eq .W64 (.load 6 0 8) (.lit 0)).eval ((lHead L st).envAt c.k g s.data) = false)
    (hrdi : S.reg .rdi = some (.load 6 8 8)) (hw : writesWithin S [(0, 0, 8)] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hok : callOk2 [] [] [] (lHead L st) (lName L st) 7 S [(0, 0, 8)] [] [] = true)
    (hcv : ((lHead L st).dirty ++ [(0, 0, 8)] ++ []).all
      (covered [] (exOf [] []) (lHead L st) (lName L st)) = true) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH (lName L st) (PName C c x r st i) g s2) s1 := by
  have hp := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have h0 : r.ef i 0 ≠ 0 := by
    have h := head_name0 (L := L) hr hp
    rw [hc] at h
    exact ofNat_word_ne0 (d := r.dh) (a := r.elem i + BitVec.ofNat 64 (8 * 0)) h.symm
  set b : HeapBlock := (BitVec.ofNat 64 (r.ef i 1), 1 * r.ef i 0) with hbdef
  have htodo : r.elems i ++ r.wb ++ r.bl = b :: (r.cols i 0 ++ r.colsB i ++ r.rest i) := by
    rw [Run.elems_succ hi]
    simp [Run.rest, Run.nameB, vecBlock, h0, hbdef]
  have hnd := hrt.nodup
  rw [htodo] at hnd
  have hwb : r.wblk ∈ r.elems i ++ r.wb ++ r.bl := by
    rw [htodo]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (wblk_rest hr hi))
  have hne : b ≠ r.wblk := by
    intro h
    rw [h] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ (wblk_rest hr hi))
  refine free_call he hfree rfl rfl hA hrt hp.lf.df hm hpc rfl hw (by rfl) hrsp (sg := [])
    (b := b) (by rw [htodo]; exact List.mem_cons_self) ?_ hok hcv ?_ (by simp [lName, lHead, mk])
    (fun d q hq ↦ by
      simp only [lName, mk, List.mem_singleton] at hq
      subst hq
      exact alias_elem rfl hp.lf.wptr hp.idx hp.elem)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) fun s2 hrt2 hdf hb ↦ ?_
  · exact (hm.regs .rdi _ hrdi).trans (elem_load hr hrt (fun b hb ↦ by simp [hb]) hi rfl
      ((base_of rfl).trans hp.elem) (k := 1) rfl (by decide))
  · intro r' bb n h6 hr' j hj
    have hr6 : r' = 6 := by have := regions_lt hr'; simp [lHead, mk, baseRs] at this; omega
    subst hr6
    rw [region_get (A := lHead L st) (j := 41) (n := 48) rfl, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    rw [hp.elem]
    obtain ⟨he', hlt⟩ := elem_in hr hi hj
    exact ⟨r.wblk, hwb, hne.symm, he' ▸ inRange_blk hrt hwb hlt⟩
  · rw [htodo, List.erase_cons_head] at hrt2
    exact ⟨hp.lf.mono hrt2 hdf hb fun _ _ ↦ rfl, hp.idx, hp.elem, hp.lt⟩

/-- Column `0` is the columns' buffer. -/
theorem Run.colA_zero (r : Run) (i : Nat) : r.colA i 0 = r.cv i := by
  simp [Run.colA]

/-- The next column's address. -/
theorem Run.colA_succ (r : Run) (i j : Nat) : r.colA i (j + 1) = 24#64 + r.colA i j := by
  simp only [Run.colA, Nat.mul_succ, BitVec.ofNat_add]
  ac_rfl

/-- **To the first column**: the name's cut's leaf at the columns' loop, a column left. -/
theorem name_inner (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i : Nat}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lName L st) (PName C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lName L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lInnerHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 6 40 8) (.load 6 40 8)) (.lit 0)).eval
      ((lName L st).envAt c.k g s.data) = false)
    (hw : writesWithin S [] = true)
    (hok : edgeOk2 sigNI (lName L st) (lInnerHead L st) 7 S [] = true)
    (hcv : ((lName L st).dirty ++ []).all (covered sigNI [] (lName L st) (lInnerHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i 0)
      (gOf sigNI ((lName L st).envAt c.k g s.data)) s1 := by
  have hp := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have hsub : r.wb ⊆ r.cols i 0 ++ r.colsB i ++ r.rest i := fun b hb ↦ by simp [Run.rest, hb]
  have hb6 : ((lName L st).envAt c.k g s.data).base 6 = r.elem i := (base_of rfl).trans hp.elem
  have hl4 : (Sym.load 6 32 8).eval ((lName L st).envAt c.k g s.data) = r.cv i :=
    elem_load hr hrt hsub hi rfl hb6 (k := 4) rfl (by decide)
  have hl5 : (Sym.load 6 40 8).eval ((lName L st).envAt c.k g s.data) = BitVec.ofNat 64 (r.nc i) :=
    elem_load hr hrt hsub hi rfl hb6 (k := 5) rfl (by decide)
  have hn : r.nc i ≠ 0 := by
    rw [eval_cmp, eval_and_self, hl5, eval_lit] at hc
    exact ofNat_word_ne0 (d := r.dh) (a := r.elem i + BitVec.ofNat 64 (8 * 5)) hc
  have hcb := Run.colsB_eq (hr.ccap_ne hi (show 0 < r.nc i by omega))
  have hnd := hrt.nodup
  have hcbm : r.cblk i ∈ r.cols i 0 ++ r.colsB i := by simp [hcb]
  have hne : r.wblk ≠ r.cblk i := (ne_of_nodup hnd hcbm (wblk_rest hr hi)).symm
  have hrt1 := (leaf_rt he rfl hA hm hw (by rfl) hrt).1
  have hg : ∀ j, (j < 40 ∨ 47 ≤ j) → gOf sigNI ((lName L st).envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_out (by decide) _ hj
  have h41 : gOf sigNI ((lName L st).envAt c.k g s.data) 41 = r.elem i := hp.elem
  have h46 : gOf sigNI ((lName L st).envAt c.k g s.data) 46 = r.colA i 0 :=
    hl4.trans (r.colA_zero i).symm
  have h45 : gOf sigNI ((lName L st).envAt c.k g s.data) 45 = r.colA i 0 + 8#64 := by
    show (Sym.bin .add .W64 (.load 6 32 8) (.lit 8)).eval _ = _
    rw [eval_add, hl4, eval_lit, r.colA_zero]
  refine next_edge he rfl hA hrt hp.lf.df hm hpc hok (by rfl) hcv ?_ ?_
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf hb ↦
      ⟨⟨hp.lf.mono hrt' hdf hb hg, hp.idx, h41, hi⟩, by omega, hl4,
        by rw [Nat.sub_zero]; exact hl5, h45, h46⟩
  · refine fresh2_col he hr (A := lName L st) rfl rfl hA (fun r hr ↦ by interval_cases r <;> rfl)
      (by simp [lInnerHead, lInner, mk, baseRs])
      ⟨by show 6 ∈ [6, 7]; decide, by show 7 ∈ [6, 7]; decide⟩ hrt1
      (List.mem_append_right _ (wblk_rest hr hi)) (List.mem_append_left _ hcbm) hne hi
      (show 0 < r.nc i by omega) ?_ ?_ (by decide : 6 ≤ 7) (i := i) (j := 0)
    · rw [Cut.regions_get]
      show some (gOf sigNI _ 41, 48) = _
      rw [h41]
    · rw [Cut.regions_get]
      show some (gOf sigNI _ 46, 24) = _
      rw [h46]
  · intro q hq
    simp only [lInnerHead, lInner, mk, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_elem rfl hp.lf.wptr hp.idx h41
    · exact alias_col rfl (by rw [h45, h46])

/-- **No column**: the name's cut's leaf past the columns. -/
theorem name_cols (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i : Nat}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lName L st) (PName C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lName L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lColsHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 6 40 8) (.load 6 40 8)) (.lit 0)).eval
      ((lName L st).envAt c.k g s.data) = true)
    (hok : edgeOk2 sigNC (lName L st) (lColsHead L st) 7 S [] = true)
    (hcv : ((lName L st).dirty ++ []).all (covered sigNC [] (lName L st) (lColsHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i)
      (gOf sigNC ((lName L st).envAt c.k g s.data)) s1 := by
  have hp := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have hsub : r.wb ⊆ r.cols i 0 ++ r.colsB i ++ r.rest i := fun b hb ↦ by simp [Run.rest, hb]
  have hb6 : ((lName L st).envAt c.k g s.data).base 6 = r.elem i := (base_of rfl).trans hp.elem
  have hl4 : (Sym.load 6 32 8).eval ((lName L st).envAt c.k g s.data) = r.cv i :=
    elem_load hr hrt hsub hi rfl hb6 (k := 4) rfl (by decide)
  have hl5 : (Sym.load 6 40 8).eval ((lName L st).envAt c.k g s.data) = BitVec.ofNat 64 (r.nc i) :=
    elem_load hr hrt hsub hi rfl hb6 (k := 5) rfl (by decide)
  have hn : r.nc i = 0 := by
    rw [eval_cmp, eval_and_self, hl5, eval_lit] at hc
    exact ofNat_word_0 (d := r.dh) (a := r.elem i + BitVec.ofNat 64 (8 * 5)) hc
  have htodo : r.cols i 0 ++ r.colsB i ++ r.rest i = r.colsB i ++ r.rest i := by
    simp [Run.cols, innerBlocks, hn]
  have hg : ∀ j, (j < 40 ∨ 47 ≤ j) → gOf sigNC ((lName L st).envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_out (by decide) _ hj
  have h41 : gOf sigNC ((lName L st).envAt c.k g s.data) 41 = r.elem i := hp.elem
  exact next_edge he rfl hA hrt hp.lf.df hm hpc hok (by rfl) hcv
    (fresh2_none (by simp [lColsHead, lCols, mk, baseRs]))
    (fun q hq ↦ by
      simp only [lColsHead, lCols, mk, List.mem_singleton] at hq
      subst hq
      exact alias_elem rfl hp.lf.wptr hp.idx h41)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf hb ↦
      ⟨⟨hp.lf.mono (htodo ▸ hrt') hdf hb hg, hp.idx, h41, hi⟩, hl4⟩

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

/-- **No block for the column**: the column's facts past its test. -/
theorem inner_skip (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i j : Nat} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i j) g s)
    (hc : (SBool.cmp .eq .W64 (.load 7 0 8) (.lit 0)).eval ((lInnerHead L st).envAt c.k g s.data) =
      true) :
    At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PCol C c x r st i j) g s := by
  obtain ⟨hp, hcol⟩ := hA.p
  have h := col_cap0 hr (A := lInnerHead L st) rfl hp.lf.rt (fun b hb ↦ by simp [hb]) hp.lt hcol
  rw [hc] at h
  have h0 : fieldOf r.dh (r.colA i j) 0 = 0 :=
    ofNat_word_0 (d := r.dh) (a := r.colA i j + BitVec.ofNat 64 (8 * 0)) h.symm
  have htodo : r.cols i j = r.cols i (j + 1) := by
    rw [Run.cols_succ hcol.lt]
    simp [Run.col, vecBlock, h0]
  exact { hA with p := ⟨htodo ▸ hp, hcol⟩ }

/-- **A column's `free`**: the column's call leaf to the cut past it. -/
theorem inner_free (he : EntryHyp c x R) (hr : RunOk PR c x r) (hfree : FreeSpec c.rt c.S)
    {L : LoopIdx} {st : Bool} {i j : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i j) g s)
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
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH (lInnerCol L st) (PCol C c x r st i j) g s2) s1 := by
  obtain ⟨hp, hcol⟩ := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have hcbs : r.colsB i ⊆ r.cols i j ++ r.colsB i ++ r.rest i := fun b hb ↦ by simp [hb]
  have h := col_cap0 hr (A := lInnerHead L st) rfl hrt hcbs hi hcol
  rw [hc] at h
  have h0 : fieldOf r.dh (r.colA i j) 0 ≠ 0 :=
    ofNat_word_ne0 (d := r.dh) (a := r.colA i j + BitVec.ofNat 64 (8 * 0)) h.symm
  set b : HeapBlock := (BitVec.ofNat 64 (fieldOf r.dh (r.colA i j) 1),
    24 * fieldOf r.dh (r.colA i j) 0) with hbdef
  have htodo : r.cols i j ++ r.colsB i ++ r.rest i = b :: (r.cols i (j + 1) ++ r.colsB i ++ r.rest i) := by
    rw [Run.cols_succ hcol.lt]
    simp [Run.col, vecBlock, h0, hbdef]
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
  · exact (hm.regs .rdi _ hrdi).trans (col_load hr hrt hi hcol.lt hcbs rfl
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInner a ret st) (PCol C c x r st i j) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lInner a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lInnerHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 44) (.lit 1)) (.lit 0)).eval
      ((lInner a ret st).envAt c.k g s.data) = false)
    (hw : writesWithin S [] = true)
    (hok : edgeOk2 sigII (lInner a ret st) (lInnerHead L st) 7 S [] = true)
    (hcv : ((lInner a ret st).dirty ++ []).all
      (covered sigII [] (lInner a ret st) (lInnerHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i (j + 1))
      (gOf sigII ((lInner a ret st).envAt c.k g s.data)) s1 := by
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInner a ret st) (PCol C c x r st i j) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lInner a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lColsHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 44) (.lit 1)) (.lit 0)).eval
      ((lInner a ret st).envAt c.k g s.data) = true)
    (hok : edgeOk2 [] (lInner a ret st) (lColsHead L st) 7 S [] = true)
    (hcv : ((lInner a ret st).dirty ++ []).all (covered [] [] (lInner a ret st) (lColsHead L st)) =
      true) :
    At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i) g s1 := by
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

/-- The columns' buffer's capacity word, its test against `0`. -/
theorem ccap_test (hr : RunOk PR c x r) {A : Cut2} (hA6 : A.rs[6]? = some (41, 48)) {i : Nat}
    {todo : List HeapBlock} {g : Nat → BitVec 64} {s : MachineState}
    (hrt : Rt c todo r.dh s.data.dmem) (hwb : r.wb ⊆ todo) (hi : i < r.wlen)
    (h41 : g 41 = r.elem i) :
    (SBool.cmp .eq .W64 (.load 6 24 8) (.lit 0)).eval (A.envAt c.k g s.data) =
      (BitVec.ofNat 64 (r.ef i 3) == 0#64) := by
  have hl : (Sym.load 6 24 8).eval (A.envAt c.k g s.data) = BitVec.ofNat 64 (r.ef i 3) :=
    elem_load hr hrt hwb hi rfl ((base_of hA6).trans h41) (k := 3) rfl (by decide)
  rw [eval_cmp0, hl]

/-- **No block for the columns' buffer**: the facts past its `free`. -/
theorem cols_skip (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool} {i : Nat} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i) g s)
    (hc : (SBool.cmp .eq .W64 (.load 6 24 8) (.lit 0)).eval ((lColsHead L st).envAt c.k g s.data) =
      true) :
    At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PColsFreed C c x r st i) g s := by
  obtain ⟨hp, -⟩ := hA.p
  have h := ccap_test hr (A := lColsHead L st) rfl hp.lf.rt
    (fun b hb ↦ by simp [Run.rest, hb]) hp.lt hp.elem
  rw [hc] at h
  have h0 : r.ef i 3 = 0 := ofNat_word_0 (d := r.dh) (a := r.elem i + BitVec.ofNat 64 (8 * 3)) h.symm
  have htodo : r.colsB i ++ r.rest i = r.rest i := by simp [Run.colsB, vecBlock, h0]
  have hp' : PColsFreed C c x r st i g s.data := by
    show LP C c x r st (r.rest i) i g s.data
    rw [← htodo]
    exact hp
  exact { hA with p := hp' }

/-- **The columns' buffer's `free`.** -/
theorem cols_free (he : EntryHyp c x R) (hr : RunOk PR c x r) (hfree : FreeSpec c.rt c.S)
    {L : LoopIdx} {st : Bool} {i : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lColsHead L st).envAt c.k g s.data) S s1.data)
    (hpc : Stop.Ok ((lColsHead L st).envAt c.k g s.data) c.k s1 (.call "free" (lColsFreed L st).i))
    (hc : (SBool.cmp .eq .W64 (.load 6 24 8) (.lit 0)).eval ((lColsHead L st).envAt c.k g s.data) =
      false)
    (hrdi : S.reg .rdi = some (.var 43)) (hw : writesWithin S [(0, 0, 8)] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hok : callOk2 [] [] [] (lColsHead L st) (lColsFreed L st) 7 S [(0, 0, 8)] [] [] = true)
    (hcv : ((lColsHead L st).dirty ++ [(0, 0, 8)] ++ []).all
      (covered [] (exOf [] []) (lColsHead L st) (lColsFreed L st)) = true) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH (lColsFreed L st) (PColsFreed C c x r st i) g s2)
      s1 := by
  obtain ⟨hp, h43⟩ := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  have h := ccap_test hr (A := lColsHead L st) rfl hrt (fun b hb ↦ by simp [Run.rest, hb]) hi hp.elem
  rw [hc] at h
  have h0 : r.ef i 3 ≠ 0 := ofNat_word_ne0 (d := r.dh) (a := r.elem i + BitVec.ofNat 64 (8 * 3)) h.symm
  have htodo : r.colsB i ++ r.rest i = r.cblk i :: r.rest i := by rw [Run.colsB_eq h0]; rfl
  have hnd := hrt.nodup
  rw [htodo] at hnd
  have hnot := (List.nodup_cons.mp hnd).1
  have hwbm := wblk_rest hr hi
  refine free_call he hfree rfl rfl hA hrt hp.lf.df hm hpc rfl hw (by rfl) hrsp (sg := [])
    (b := r.cblk i) (by rw [htodo]; exact List.mem_cons_self) ?_ hok hcv ?_ (le_refl _)
    (fun d q hq ↦ ?_) (fun _ _ hq ↦ (List.not_mem_nil hq).elim) fun s2 hrt2 hdf hb ↦ ?_
  · exact (hm.regs .rdi _ hrdi).trans h43
  · intro r' bb n h6 hr' t ht
    have hr6 : r' = 6 := by have := regions_lt hr'; simp [lColsHead, lCols, mk, baseRs] at this; omega
    subst hr6
    rw [region_get (A := lColsHead L st) (j := 41) (n := 48) rfl, Option.some.injEq,
      Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    rw [hp.elem]
    obtain ⟨he', hlt⟩ := elem_in hr hi ht
    have hm' : r.wblk ∈ r.colsB i ++ r.rest i := by rw [htodo]; exact List.mem_cons_of_mem _ hwbm
    exact ⟨r.wblk, hm', fun h ↦ hnot (h ▸ hwbm), he' ▸ inRange_blk hrt hm' hlt⟩
  · simp only [lColsFreed, lCols, mk, List.mem_singleton] at hq
    subst hq
    exact alias_elem rfl hp.lf.wptr hp.idx hp.elem
  · rw [htodo, List.erase_cons_head] at hrt2
    exact ⟨hp.lf.mono hrt2 hdf hb fun _ _ ↦ rfl, hp.idx, hp.elem, hp.lt⟩

/-- The next-element test: element `i + 1` is past the last. -/
theorem next_test {i : Nat} {g : Nat → BitVec 64} (hr : RunOk PR c x r)
    (h40 : g 40 = BitVec.ofNat 64 i) (h24 : g 24 = BitVec.ofNat 64 r.wlen) (hi : i < r.wlen)
    {A : Cut2} {k : Nat} {d : MachineData} :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 24)).eval (A.envAt k g d) =
      decide (i + 1 = r.wlen) := by
  have := hr.wcap
  have h40' : (Sym.var 40).eval (A.envAt k g d) = BitVec.ofNat 64 i := h40
  have h24' : (Sym.var 24).eval (A.envAt k g d) = BitVec.ofNat 64 r.wlen := h24
  rw [eval_cmp, eval_add, h40', h24', eval_lit, ← BitVec.ofNat_add]
  by_cases h : i + 1 = r.wlen
  · simp [h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact fun h' ↦ h ((ofNat_eq_iff (by omega) (by omega)).mp h')

/-- **To the next element.** -/
theorem cols_head (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {a ret : Nat} {i : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lCols a ret st) (PColsFreed C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lCols a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 24)).eval
      ((lCols a ret st).envAt c.k g s.data) = false)
    (hw : writesWithin S [] = true)
    (hok : edgeOk2 sigH (lCols a ret st) (lHead L st) 6 S [] = true)
    (hcv : ((lCols a ret st).dirty ++ []).all (covered sigH [] (lCols a ret st) (lHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lHead L st) (PHead C c x r st (i + 1))
      (gOf sigH ((lCols a ret st).envAt c.k g s.data)) s1 := by
  have hp := hA.p
  have hi := hp.lt
  have hrt := hp.lf.rt
  rw [next_test hr hp.idx hp.lf.wlen hi] at hc
  have hi1 : i + 1 < r.wlen := by simp at hc; omega
  have hrt1 := (leaf_rt he rfl hA hm hw (by rfl) hrt).1
  have hg : ∀ j, (j < 40 ∨ 47 ≤ j) → gOf sigH ((lCols a ret st).envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_out (by decide) _ hj
  have h40 : gOf sigH ((lCols a ret st).envAt c.k g s.data) 40 = BitVec.ofNat 64 (i + 1) := by
    show (Sym.bin .add .W64 (.var 40) (.lit 1)).eval _ = _
    rw [eval_add, eval_lit, BitVec.ofNat_add]
    exact congrArg (· + _) hp.idx
  have h41 : gOf sigH ((lCols a ret st).envAt c.k g s.data) 41 = r.elem (i + 1) := by
    show (Sym.bin .add .W64 (.var 41) (.lit 48)).eval _ = _
    rw [eval_add, eval_lit]
    show g 41 + _ = _
    rw [hp.elem]
    simp only [Run.elem, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  refine next_edge he rfl hA hrt hp.lf.df hm hpc hok (by rfl) hcv ?_ ?_
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf hb ↦
      ⟨hp.lf.mono hrt' hdf hb hg, h40, h41, hi1⟩
  · refine fresh2_elem he hr (A := lCols a ret st) rfl rfl hA
      (fun r hr ↦ by interval_cases r <;> rfl) (by simp [lHead, mk, baseRs])
      (by show 6 ∈ [6]; decide) hrt1 (wblk_rest hr hi) hi1 ?_ (le_refl 6)
    rw [Cut.regions_get]
    show some (gOf sigH _ 41, 48) = _
    rw [h41]
  · intro q hq
    simp only [lHead, mk, List.mem_singleton] at hq
    subst hq
    exact alias_elem rfl hp.lf.wptr h40 h41

/-- **Past the elements**, from the columns' cuts. -/
theorem cols_done (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {a ret : Nat} {i : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lCols a ret st) (PColsFreed C c x r st i) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lCols a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lDone L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 24)).eval
      ((lCols a ret st).envAt c.k g s.data) = true)
    (hok : edgeOk2 [] (lCols a ret st) (lDone L st) 6 S [] = true)
    (hcv : ((lCols a ret st).dirty ++ []).all (covered [] [] (lCols a ret st) (lDone L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lDone L st) (PDone C c x r st) g s1 := by
  have hp := hA.p
  rw [next_test hr hp.idx hp.lf.wlen hp.lt] at hc
  have hi1 : i + 1 = r.wlen := by simpa using hc
  have htodo : r.rest i = r.wb ++ r.bl := by simp [Run.rest, hi1, Run.elems_wlen]
  have h := next_edge he rfl hA hp.lf.rt hp.lf.df hm hpc (σ := []) (p := 6) (lim := []) hok (by rfl)
    hcv (fresh2_none (B := lDone L st) (by simp [lDone, lAfter, mk, baseRs]))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (P' := PDone C c x r st) fun hrt' hdf hb ↦ hp.lf.mono (htodo ▸ hrt') hdf hb fun _ _ ↦ rfl
  rwa [gOf_nil] at h

/-- **The first element**, from the loop's entry. -/
theorem entry_head (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L st) (PEntry C c x r st) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lEntry L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.var 24) (.lit 0)).eval ((lEntry L st).envAt c.k g s.data) = false)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk (lEntry L st) lim = true)
    (hw : writesWithin S lim = true)
    (hok : edgeOk2 sigE (lEntry L st) (lHead L st) 6 S lim = true)
    (hcv : ((lEntry L st).dirty ++ lim).all (covered sigE [] (lEntry L st) (lHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lHead L st) (PHead C c x r st 0)
      (gOf sigE ((lEntry L st).envAt c.k g s.data)) s1 := by
  have hp : LF C c x r st (r.elems 0 ++ r.wb ++ r.bl) g s.data := hA.p
  have := hr.wcap
  have hi : 0 < r.wlen := by
    rw [eval_cmp0] at hc
    have h24 : (Sym.var 24).eval ((lEntry L st).envAt c.k g s.data) = BitVec.ofNat 64 r.wlen := hp.wlen
    rw [h24] at hc
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0] at hc
    exact absurd hc (by decide)
  have hrt1 := (leaf_rt he rfl hA hm hw hlim hp.rt).1
  have hg : ∀ j, (j < 40 ∨ 47 ≤ j) → gOf sigE ((lEntry L st).envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_out (by decide) _ hj
  have h41 : gOf sigE ((lEntry L st).envAt c.k g s.data) 41 = r.elem 0 := by
    show g 21 = _
    rw [hp.wptr]
    simp [Run.elem]
  have hwbm : r.wblk ∈ r.elems 0 ++ r.wb ++ r.bl := by simp [Run.wb_eq (hr.wcap_ne hi)]
  refine next_edge he rfl hA hp.rt hp.df hm hpc hok hlim hcv ?_ ?_
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf hb ↦
      ⟨hp.mono hrt' hdf hb hg, rfl, h41, hi⟩
  · refine fresh2_elem he hr (A := lEntry L st) rfl rfl hA
      (fun r hr ↦ by interval_cases r <;> rfl) (by simp [lHead, mk, baseRs])
      (by show 6 ∈ [6]; decide) hrt1 hwbm hi ?_ (le_refl 6)
    rw [Cut.regions_get]
    show some (gOf sigE _ 41, 48) = _
    rw [h41]
  · intro q hq
    simp only [lHead, mk, List.mem_singleton] at hq
    subst hq
    exact alias_elem rfl hp.wptr rfl h41

/-- **No element**: the loop's entry past the elements. -/
theorem entry_done (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L st) (PEntry C c x r st) g s)
    {S : SState} {s1 : MachineState} (hm : Match ((lEntry L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lDone L st).i))
    (hc : (SBool.cmp .eq .W64 (.var 24) (.lit 0)).eval ((lEntry L st).envAt c.k g s.data) = true)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk (lEntry L st) lim = true)
    (hok : edgeOk2 [] (lEntry L st) (lDone L st) 6 S lim = true)
    (hcv : ((lEntry L st).dirty ++ lim).all (covered [] [] (lEntry L st) (lDone L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lDone L st) (PDone C c x r st) g s1 := by
  have hp : LF C c x r st (r.elems 0 ++ r.wb ++ r.bl) g s.data := hA.p
  have := hr.wcap
  have hw0 : r.wlen = 0 := by
    rw [eval_cmp0] at hc
    have h24 : (Sym.var 24).eval ((lEntry L st).envAt c.k g s.data) = BitVec.ofNat 64 r.wlen := hp.wlen
    rw [h24] at hc
    exact (ofNat_eq_iff (by omega) (by decide)).mp (by simpa using hc)
  have htodo : r.elems 0 ++ r.wb ++ r.bl = r.wb ++ r.bl := by
    rw [← hw0, Run.elems_wlen, List.nil_append]
  have h := next_edge he rfl hA hp.rt hp.df hm hpc (σ := []) (p := 6) hok hlim
    hcv (fresh2_none (B := lDone L st) (by simp [lDone, lAfter, mk, baseRs]))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (P' := PDone C c x r st) fun hrt' hdf hb ↦ hp.mono (htodo ▸ hrt') hdf hb fun _ _ ↦ rfl
  rwa [gOf_nil] at h

end

end

end ProverX64V3Clmul.Shim
