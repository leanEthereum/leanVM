module

public import X86.Pilot.GrpOrdRuns2

/-!
# `child::group_order`: `g_pow` on a run's group

`callG`: from a `w146` leaf calling `g_pow` on entry `i`'s group (a run starts there), back at 156 (`AtG`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

theorem callG {k : Nat} (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData} (h : Pre m)
    {ob rb : BitVec 64} {i : Nat} {st : MachineState} (hA : At146 k m ob rb i st)
    (hpush : ¬(i ≠ 0 ∧ (ord m (i - 1)).2.2 = (ord m i).2.2)) {S : SState} (hS : w146C S = true)
    {st1 : MachineState} (hm1 : Match (E146 k m ob i st.data) S st1.data)
    (hpc1 : st1.pc = Labels.label gpL ∧ retOf st1.data = Host.addrOf (k + 156)) :
    Eventually (stepX) (AtG k m ob rb i) st1 := by
  have hwf := wf146 h hA
  have wb := W_B h
  have fn := h.frame.2.1
  have hwn := h.wNw
  unfold NoWrap at fn hwn
  unfold w146C at hS
  ok_split hS with hdi hbp hsp h13 hks hww hr
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kbx, k12, k14, k15⟩ := hks
  have hreg1 : ∀ q s, S.reg q = some s → reg st1.data q = s.eval (E146 k m ob i
      st.data) := fun q s hq => hm1.regs q s hq
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (16 - 8)) :=
    hm1.sameOutside_range hwf hww (r := 0) (b := B m) (sz := 160) (lo := 8) (hi := 16) rfl
      (h.frame.2.1.mono (by decide)) (by decide)
  have hX1 : ∀ q, InRange (B m + BitVec.ofNat 64 8) (16 - 8) q → LW m q := fun q hq => by
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [fn])]; omega_only [fn]),
      toNat_add_ofNat _ _ (by omega_only [fn])] at hq
    exact (inRange_iff (by omega_only [hwn])).mpr (by omega_only [hq, wb])
  obtain ⟨hM1, -, hob1⟩ := MemR.keep h hA.mem hf1 (fun q hq => .inr (.inr (hX1 q hq))) hm1.df (hm1.kept hwf)
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (hm1.regs _ _ hsp).trans (eval_ptr rfl 8)
  have hpre1 := gPre h hsp1 hM1.cf.kept hM1.f
  refine call_leaf (env := E146 k m ob i st.data) (k := k) (i := 156) hpc1 hgp hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hf2, hsv⟩ := hq
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have eF : (GPow.F st1.data).toNat = (B m).toNat - 96 := by
    unfold GPow.F
    have gb := h.geo.b
    have gl := h.geo.lo
    have e8 : (rspOf st1.data).toNat = (B m).toNat + 8 := by
      rw [hsp1, toNat_add_ofNat _ _ (by omega_only [fn])]
    rw [toNat_below (by omega_only [e8, gb, gl]), e8]
    omega_only []
  have hX2 : ∀ q, InRange (GPow.F st1.data) 104 q → LW m q := fun q hq => by
    rw [inRange_iff (by rw [eF]; omega_only [fn, h.geo.b, h.geo.lo]), eF] at hq
    exact (inRange_iff (by omega_only [hwn])).mpr (by have := h.geo.w; omega_only [hq, wb, this, h.geo.b, h.geo.lo])
  obtain ⟨hM2, -, hob2⟩ := MemR.keep h hM1 hf2 (fun q hq => .inr (.inr (hX2 q hq))) hsv.2.2 hsv.2.1
  have hg := grp146 h hA
  have hn : nOf m ≠ 0 := by have := hA.lt; omega
  refine .done _ ⟨hpc2, hA.lt, hpush, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), ?_,
    (hcs .rbx rfl).trans ((hreg1 _ _ kbx).trans hA.rbx), (hcs .rbp rfl).trans ((hreg1 _ _ hbp).trans hA.rsi),
    (hcs .r12 rfl).trans ((hreg1 _ _ k12).trans hA.r12), (hcs .r13 rfl).trans ((hreg1 _ _ h13).trans hg),
    (hcs .r14 rfl).trans ((hreg1 _ _ k14).trans hA.r14), (hcs .r15 rfl).trans ((hreg1 _ _ k15).trans hA.r15),
    (lowW h hf2 hX2 (by decide) (by decide)).trans ((lowW h hf1 hX1 (by decide) (by decide)).trans hA.len), hM2,
    ordKeep (fun j hj => (hob2 hn j hj).trans (hob1 hn j hj)) hA.srtd, ?_⟩
  · rw [show reg st2.data .rax = _ from hax, gpow_eq h hM1.f, hreg1 _ _ hdi]
    exact congrArg (gpv m) hg
  · have hle : (runs (ord m) i).length ≤ gN m := by
      rw [← h.runsOk]
      exact runs_len_mono _ (Nat.le_of_lt hA.lt)
    exact lowR h hM1 hf2 hX2 hle (lowR h hA.mem hf1 hX1 hle hA.done)

end

end

end X86.Pilot.GrpOrd
