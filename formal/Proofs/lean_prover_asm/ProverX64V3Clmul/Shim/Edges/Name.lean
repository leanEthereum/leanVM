module

public import ProverX64V3Clmul.Shim.Steps
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the drop loops' edges, to the columns

Each edge for either loop, from a leaf of the walk from one cut to the next cut's facts
(`Shim/Edges.lean`).

- `name_inner`, `name_cols`: to the first column, or past the columns (none).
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lName L st) (PName C c x r st i) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lName L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lInnerHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 6 40 8) (.load 6 40 8)) (.lit 0)).eval
      ((lName L st).envAt c.k g s.data) = false)
    (hw : writesWithin S [] = true)
    (hok : edgeOk2 sigNI (lName L st) (lInnerHead L st) 7 S [] = true)
    (hcv : ((lName L st).dirty ++ []).all (covered sigNI [] (lName L st) (lInnerHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L st) (PInner C c x r st i 0)
      (gOf sigNI ((lName L st).envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lName L st) (PName C c x r st i) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lName L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lColsHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 6 40 8) (.load 6 40 8)) (.lit 0)).eval
      ((lName L st).envAt c.k g s.data) = true)
    (hok : edgeOk2 sigNC (lName L st) (lColsHead L st) 7 S [] = true)
    (hcv : ((lName L st).dirty ++ []).all (covered sigNC [] (lName L st) (lColsHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i)
      (gOf sigNC ((lName L st).envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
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
  have hcols : r.cols i 0 = [] := by
    have h := Run.cols_nc r i
    rwa [hn] at h
  have htodo : r.cols i 0 ++ r.colsB i ++ r.rest i = r.colsB i ++ r.rest i := by
    rw [hcols, List.nil_append]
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

end

end

end ProverX64V3Clmul.Shim
