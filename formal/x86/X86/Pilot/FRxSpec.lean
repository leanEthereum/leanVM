module

public import X86.Pilot.FRxTurn
public import X86.Pilot.GFrDefs

/-!
# `fold_reduce` with an exact frame: the exit and the contract

`exitx` and `spec`, copies of `exit` and `FoldReduce.spec`, over `At47x`: `fold_reduce` for `find_first` meets
`GFr.FRPost` (`FoldReduce.Post` with each registry entry kept or gone at an address that was not data memory, and
every byte outside the stack and the registry as it was).
-/

namespace X86.Pilot.FRx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks X86.Pilot.FoldReduce
open X86.Code.F.Stable_parallel_fold_reduce

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The exit** (a copy of `exit`): the result, the pops, the return. -/
theorem exitx {D k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre D m) {st : MachineState}
    (hA : At47x D k m st) :
    Eventually stepX (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ GFr.FRPost D m st.data) st := by
  obtain ⟨b0m, b0n, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  have bm := b0m.of_kept hk
  let E := Env.ofMachine st.data [(B0 m, 120)] (fun _ ↦ 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨bm, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S47 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with e_ax e_dx e_sp e_pop e_mem
  refine walk_then hp FoldReduceWalks.wE hwf (by walk_ret) hA.pc hm ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ .done _ ?_, trivial⟩
  have hd6 : st6.data.dmem = st.data.dmem := Match.dmem_eq hm6 hwf e_mem
  have hpop : ∀ q ∈ ([(Reg64.rbx, 80), (.r12, 88), (.r14, 96), (.r15, 104)] : List (Reg64 × Nat)),
      q.2 + 8 ≤ 120 ∧ word st.data.dmem (B0 m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
    intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by decide, hA.cf.words (80, reg m .rbx) (by simp [wsA, wsS])⟩
    · exact ⟨by decide, hA.cf.words (88, reg m .r12) (by simp [wsA, wsS])⟩
    · exact ⟨by decide, hA.cf.words (96, reg m .r14) (by simp [wsA, wsS])⟩
    · exact ⟨by decide, hA.cf.words (104, reg m .r15) (by simp [wsA, wsS])⟩
  refine ⟨exit_ret (r := 0) rfl bm (o := 112) (by decide)
      (hA.cf.words (112, word m.dmem (rspOf m)) (by simp [wsA, wsS])) hpc6,
    exit_rsp hm6 rfl e_sp (k := 120) (by rw [← b112 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_, fun q ↦ ?_,
    ?_, ?_⟩
  · rw [show reg st6.data .rax = _ from hm6.regs .rax _ e_ax, show reg st6.data .rdx = _ from hm6.regs .rdx _ e_dx]
    exact hA.acc
  · rw [hd6]
    exact hA.lv q
  · rw [hd6]
    exact hA.f
  · refine ⟨exit_saved hm6 rfl bm e_pop hpop fun q hq hn ↦ ?_, hd6 ▸ hk, hm6.df.trans hA.cf.df⟩
    rcases cs_cases hq hn with rfl | rfl
    · exact hA.cs.1
    · exact hA.cs.2

/-- **The contract with an exact frame** (`GFr.FRPost`): placed anywhere, `fold_reduce` for `find_first` with
`__rust_alloc`'s contract (a nonnull block), `dispatch`'s (`DispatchSpec D`), `New_call_29`'s at the task's label and
`free`'s. -/
theorem spec {D k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hd : DispatchSpec D) (hG : Spec (Labels.label taskL) GrindTask.Pre GrindTask.Post)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) : Spec (Host.addrOf k) (Pre D) (GFr.FRPost D) :=
  fun m h ↦ Eventually.bind (toA17x hp hra h) fun _ ⟨hA, hx⟩ ↦
    Eventually.bind (toHeadx hp hd hG h hA hx) fun _ ⟨p, hH, hx0⟩ ↦
    Eventually.bind (Sym.loop (I := fun n s ↦ ∃ j, n = nb m - j ∧ Head D k m p j s ∧
        SameOutside m.dmem s.data.dmem (Fx D m p)) (Q := At47x D k m)
      (fun _ _ ⟨j, hn, hH', hx'⟩ ↦ Eventually.mono (turnx hp hfree h hH' hx') fun _ h' ↦ h'.elim .inl fun h2 ↦
        .inr ⟨nb m - (j + 1), by have := hH'.lt; omega, j + 1, rfl, h2⟩) ⟨0, rfl, hH, hx0⟩)
      fun _ h47 ↦ exitx hp h h47

end

end

end X86.Pilot.FRx
