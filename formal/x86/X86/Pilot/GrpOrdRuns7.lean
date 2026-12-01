module

public import X86.Pilot.GrpOrdRuns6

/-!
# `child::group_order`: the runs' loop's turn

`runsTurn`: from 146, a run starts at `i` (`g_pow`, `fromG`) or the group repeats: the head at `i + 1`, or 180.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

theorem runsTurn {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData}
    (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState} (hA : At146 k m ob rb i st) :
    Eventually (stepX) (fun st' => At146 k m ob rb (i + 1) st' ∨ At180 k m ob rb st') st := by
  have hwf := wf146 h hA
  have hm := match146 h hA
  have hg := grp146 h hA
  have hn24 := h.n24
  have hi := hA.lt
  let E := E146 k m ob i st.data
  ok_split w146_ok with c0 c2 cx1 sp1 r151 hks1 mem1 rr1
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks1
  obtain ⟨kax, kbx, ksi, k8, k12, k14⟩ := hks1
  have hcl := cl_eval E (i := i) hA.cl
  have ceq : ∀ b, (SBool.cmp .eq .W64 (.reg .rax) (.load 1 16 8)).eval E = b →
      (b = true ↔ reg st.data .rax = (ord m i).2.2) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [show E.load 1 16 8 = _ from hg] at hb
    rw [← hb, beq_iff_eq]
    rfl
  have skip : ∀ st1 : MachineState, Match E w146.S1 st1.data → i ≠ 0 → reg st.data .rax = (ord m i).2.2 →
      runs (ord m) (i + 1) = runs (ord m) i ∧ MemR m ob rb st1.data ∧ st1.data.dmem = st.data.dmem := by
    intro st1 hm1 hi0 hax
    have hd := Match.dmem_eq hm1 hwf mem1
    exact ⟨runs_skip ⟨hi0, ((hA.rax hi0).symm.trans hax)⟩, hA.mem.congr hd hm1.df, hd⟩
  refine walk_then hp w146 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr ?_), fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc⟩ => ?_, trivial⟩
  · have hi0 : i = 0 := of_decide_eq_true (hcl.symm.trans hc.1)
    exact Eventually.bind (callG hgp h hA (fun ⟨e, _⟩ => e hi0) c0 hm1 hpc) fun _ hG => fromG hp h hG
  · have hi0 : i ≠ 0 := of_decide_eq_false (hcl.symm.trans hc.2.2.1)
    have hax := (ceq _ hc.2.1).mp rfl
    have e := (cE_eval E hA.r14 hA.r15 hi hn24 hc.1).mp rfl
    obtain ⟨hs, hM, hd⟩ := skip st1 hm1 hi0 hax
    have hL : (runs (ord m) i).length = gN m := by rw [← hs, e, ← h.runsOk]; rfl
    exact ⟨hpc, (hm1.regs _ _ sp1).trans (eval_ptr rfl 16), (hm1.regs _ _ kbx).trans hA.rbx,
      (hm1.regs _ _ k8).trans hA.r8, (hm1.regs _ _ k12).trans (hA.r12.trans (by rw [hL])),
      by rw [hd, hA.len, hL], hM, by rw [hd, ← hL]; exact hA.done⟩
  · have hi0 : i ≠ 0 := of_decide_eq_false (hcl.symm.trans hc.2.2.1)
    have hax := (ceq _ hc.2.1).mp rfl
    have e : i + 1 ≠ nOf m := fun e => absurd ((cE_eval E hA.r14 hA.r15 hi hn24 hc.1).mpr e) (by decide)
    obtain ⟨hs, hM, hd⟩ := skip st1 hm1 hi0 hax
    refine ⟨hpc, by omega, (hm1.regs _ _ sp1).trans (eval_ptr rfl 16), (hm1.regs _ _ kbx).trans hA.rbx,
      (hm1.regs _ _ ksi).trans hA.rsi, (hm1.regs _ _ k8).trans hA.r8, (hm1.regs _ _ k12).trans (hA.r12.trans
        (by rw [hs])), (hm1.regs _ _ k14).trans hA.r14, (hm1.regs _ _ r151).trans ?_,
      (congrArg (low .W8) (hm1.regs _ _ cx1)).trans (((lowMerge _ _).trans
        (by show low .W8 (BitVec.ofNat 64 1) = BitVec.ofNat 8 1; decide)).trans (by simp)),
      fun _ => (hm1.regs _ _ kax).trans hax,
      by rw [hd, hA.len, hs], hM, by rw [hd]; exact hA.srtd, by rw [hd, hs]; exact hA.done⟩
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r15) = _
    rw [hA.r15, ofNat_add64]
    congr 1
    omega
  · have hi0 : i ≠ 0 := of_decide_eq_false (hcl.symm.trans hc.2.1)
    have hax : reg st.data .rax ≠ (ord m i).2.2 := fun e => absurd ((ceq _ hc.1).mpr e) (by decide)
    exact Eventually.bind (callG hgp h hA (fun ⟨_, e⟩ => hax ((hA.rax hi0).trans e)) c2 hm1 hpc)
      fun _ hG => fromG hp h hG

end

end

end X86.Pilot.GrpOrd
