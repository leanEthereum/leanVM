module

public import X86.Pilot.HashManyTail2
public import X86.Cfg.Tac2

/-! `HashMany.wturn` again, by `X86.Cfg.Tac2` (a validation): the eight bounds checks refuted by `walk_open`. -/

namespace X86.Cfg.Tac2CheckWturn

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a X86.Pilot.HashMany

@[expose] public section

variable [XHostV]

theorem wturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g i : Nat} (st : MachineState)
    (hW : W117 k m g i st) :
    Eventually (stepX) (fun st' => W117 k m g (i + 1) st' ∨ B147 k m g st') st := by
  obtain ⟨hb17, hil⟩ := wlim hW
  obtain ⟨hgl, h4L, -, -⟩ := xplaces hpre hW.gc hb17
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hiw := hW.il
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (lenOf m) := hW.gc.r12.trans (toN _)
  have hex : (SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval (EK k m st.data g (nbOf m) i) =
      decide (i + 1 = wOf m) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr 2 32).eval (EK k m st.data g (nbOf m) i)) (st.data.regs.get64 .r14) = _
    rw [wpt, hW.r14, fcmp _ (by omega) (by omega)]
    simp only [Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff (show 0 < 32 by decide)]
  walk_open hp wW (xwf k hpre hW.gc hil hb17) hW.pc (ew_match hpre hW)
    [EK, hW.rax, h12, hW.gc.r13, hW.rcx] [hb17, h4L, hgl, hiw, hwl]
  · refine .done _ (.inl (wloop (wout hpre hW hm') ?_ hpc'))
    have hc1 : (!((SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval _)) = true := hc.1
    simp only [hex, Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · refine .done _ (.inr (wtail (wout hpre hW hm') ?_ hpc'))
    have hc1 : (!((SBool.cmp .eq .W64 (.ptr 2 32) (.reg .r14)).eval _)) = false := hc.1
    simpa only [hex, Bool.not_eq_false', decide_eq_true_eq] using hc1

end

end X86.Cfg.Tac2CheckWturn
