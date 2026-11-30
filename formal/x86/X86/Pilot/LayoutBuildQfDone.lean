module

public import X86.Pilot.LayoutBuildQfFam
public import X86.Pilot.LayoutBuildGpDone

/-!
# `cpu::layout::build`: `QFillOk` proved

Block 13 to 14: `wF` to `dispatch(len, New_call_21, &[&0, Q])` (`qfD`: what the dispatch entry knows; the value at
frame offset 432 is 0), `dispatch_step` over `qfF`, and on the join every word of `q` zero.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildDWalks
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- `q`'s block's bytes: fresh at the entry. -/
theorem qNone {m : MachineData} {d : DataMem} {Q p : BitVec 64} (qB : Own m d Q (8 * qn m))
    (hp : InRange Q (8 * qn m) p) : m.dmem.get? p = none := by
  have hn : 8 * qn m ≠ 0 := by intro h0; unfold InRange at hp; omega
  rw [inR_eq (p := Q) (a := p)]
  exact (qB.2 hn).2.2.2.2.2 _ hp

/-- The frame's words at `filled`'s dispatch: block 13's, the execution at 64. -/
def L14 (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  ws m ++ [(16, progP m), (232, BitVec.ofNat 64 (qn m)), (368, BitVec.ofNat 64 (gpn m)), (376, G),
    (384, BitVec.ofNat 64 (gpn m)), (432, 0#64), (592, BitVec.ofNat 64 (cells m))] ++ [(64, execP m)]

omit [AllocModel] [XHost] in
theorem l14_off {m : MachineData} {G : BitVec 64} : ∀ p ∈ L14 m G, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [L14, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | rfl <;> simp

/-- **What `filled`'s dispatch entry knows**, from block 13 and `wF`. -/
theorem qfD {D k : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q : BitVec 64}
    {st st1 : MachineState} (h13 : At13 D k m G Q st) {ret : BitVec 64}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret) wF.S0 st1.data)
    (hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret).WF)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32) :
    QfD st1.data (F m + BitVec.ofNat 64 432) Q (qn m) ∧ DispatchKit.dataOf st1.data = F m + BitVec.ofNat 64 264 ∧
      DispatchKit.callOf st1.data = Labels.label X86.Code.F.New_call_21.sym := by
  have hN := nums h
  obtain ⟨b0m, -, -⟩ := reg0 h
  have hk1 : Kept m.dmem st1.data.dmem := h13.cf.kept.trans (hm1.kept hwf)
  ok_split wF_ok with f_dx f_si f_di f_sp f_k f72 f272 f280 f_ww f_rg
  have hrg : wF.S0.regions[0]? = some 760 := by rw [f_rg]; rfl
  have hdx : DispatchKit.dataOf st1.data = F m + BitVec.ofNat 64 264 :=
    (hm1.regs .rdx _ f_dx).trans ((eval_ptr rfl 272).trans (f_b0 m 264).symm)
  have w264 := fword hm1 hwf rfl hrg (o := 264) (by decide)
  have w272 := fword hm1 hwf rfl hrg (o := 272) (by decide)
  rw [f272] at w264
  rw [f280] at w272
  have qs := h.ck.qSz
  have r0 := hN.r0
  have top := hN.top
  have hf := hN.f
  have cM : Mapped m.dmem (F m + BitVec.ofNat 64 264) 16 := by rw [f_b0]; exact b0m.shift (by decide)
  have vM : Mapped m.dmem (F m + BitVec.ofNat 64 432) 8 := by rw [f_b0]; exact b0m.shift (by decide)
  have nw : ∀ o n, o + n ≤ 744 → NoWrap (F m + BitVec.ofNat 64 o) n := fun o n hon => by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]
    omega
  have ev : (Sym.ptr 0 440).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret) = F m + BitVec.ofNat 64 432 :=
    (eval_ptr rfl 440).trans (f_b0 m 432).symm
  have e8 : F m + BitVec.ofNat 64 264 + BitVec.ofNat 64 8 = F m + BitVec.ofNat 64 272 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨by rw [hdx, w264, ev], by rw [hdx, e8, w272]; exact h13.rbp, ?_, by omega,
    by rw [hdx]; exact cM.of_kept hk1, by rw [hdx]; exact nw 264 16 (by decide), vM.of_kept hk1,
    nw 432 8 (by decide), ?_, ?_, ?_, fun p hp hro => ?_⟩, hdx, ?_⟩
  · unfold DispatchKit.nOf
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ f_di]
    show (reg st.data .r12).toNat = _
    rw [h13.r12, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [hdx]
    unfold Apart
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega), toNat_add_ofNat _ _ (by rw [hf]; omega)]
    omega
  · by_cases hn : 8 * qn m = 0
    · rw [hn]; intro i hi; omega
    · exact (h13.qB.2 hn).2.2.1.of_kept (hm1.kept hwf)
  · by_cases hn : 8 * qn m = 0
    · rw [hn]; unfold NoWrap; have := Q.isLt; omega
    · exact (h13.qB.2 hn).2.2.2.1
  · have h0 := qNone h13.qB hp
    rcases hro with hc | hv
    · rw [hdx] at hc
      have := mapAt cM hc
      rw [h0] at this
      exact absurd this (by decide)
    · rw [hdx, w264, ev] at hv
      have := mapAt vM hv
      rw [h0] at this
      exact absurd this (by decide)
  · unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ f_si]
    have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_21.sym)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret) =
          (Labels.label X86.Code.F.New_call_21.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_21.sym).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl

end

end

end X86.Pilot.LayoutBuild
