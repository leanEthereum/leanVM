module

public import ProverX64V3Clmul.Shim.Steps
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the drop loops' edges, the columns' buffer

Each edge for either loop, from a leaf of the walk from one cut to the next cut's facts
(`Shim/Edges.lean`).

- `cols_skip`, `cols_free`: the columns' buffer without a block, or its `free`;
- `cols_head`, `cols_done`: to the next element or past the elements.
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i) g s (rtRel c.σ₀.own))
    (hc : (SBool.cmp .eq .W64 (.load 6 24 8) (.lit 0)).eval ((lColsHead L st).envAt c.k g s.data) =
      true) :
    At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PColsFreed C c x r st i) g s (rtRel c.σ₀.own) := by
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lColsHead L st) (PCols C c x r st i) g s (rtRel c.σ₀.own))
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
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH (lColsFreed L st) (PColsFreed C c x r st i) g s2 (rtRel c.σ₀.own))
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lCols a ret st) (PColsFreed C c x r st i) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lCols a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 24)).eval
      ((lCols a ret st).envAt c.k g s.data) = false)
    (hw : writesWithin S [] = true)
    (hok : edgeOk2 sigH (lCols a ret st) (lHead L st) 6 S [] = true)
    (hcv : ((lCols a ret st).dirty ++ []).all (covered sigH [] (lCols a ret st) (lHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lHead L st) (PHead C c x r st (i + 1))
      (gOf sigH ((lCols a ret st).envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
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
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lCols a ret st) (PColsFreed C c x r st i) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lCols a ret st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lDone L st).i))
    (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.var 24)).eval
      ((lCols a ret st).envAt c.k g s.data) = true)
    (hok : edgeOk2 [] (lCols a ret st) (lDone L st) 6 S [] = true)
    (hcv : ((lCols a ret st).dirty ++ []).all (covered [] [] (lCols a ret st) (lDone L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lDone L st) (PDone C c x r st) g s1 (rtRel c.σ₀.own) := by
  have hp := hA.p
  rw [next_test hr hp.idx hp.lf.wlen hp.lt] at hc
  have hi1 : i + 1 = r.wlen := by simpa using hc
  have htodo : r.rest i = r.wb ++ r.bl := by simp [Run.rest, hi1, Run.elems_wlen]
  have h := next_edge he rfl hA hp.lf.rt hp.lf.df hm hpc (σ := []) (p := 6) (lim := []) hok (by rfl)
    hcv (fresh2_none (B := lDone L st) (by simp [lDone, lAfter, mk, baseRs]))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (P' := PDone C c x r st) fun hrt' hdf hb ↦ hp.lf.mono (htodo ▸ hrt') hdf hb fun _ _ ↦ rfl
  rwa [gOf_nil] at h

end

end

end ProverX64V3Clmul.Shim
