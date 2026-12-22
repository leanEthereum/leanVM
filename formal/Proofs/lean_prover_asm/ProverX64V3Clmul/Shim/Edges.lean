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
  refine free_call he hfree rfl rfl hA hrt hp.lf.df hm hpc rfl hw (by rfl) hrsp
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

end

end

end ProverX64V3Clmul.Shim
