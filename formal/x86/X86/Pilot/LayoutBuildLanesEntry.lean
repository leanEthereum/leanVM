module

public import X86.Pilot.LayoutBuildLanesKit
public import X86.Cfg.Tac2

/-!
# `cpu::layout::build`: `virt` allocated to the output lanes' loop

`wL0` from `At159` to `At173 0`: `virt`'s length `25 steps` is a multiple of `steps` (`andNeg`), so the loop runs; the
column bound's count `ncol - 106 + 1`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildLWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem negN (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp only [UnOp.apply, low_W64, ext_W64]

theorem winV_zero {m : MachineData} {Q P : BitVec 64} {c : Nat} : winV m Q P 0 false 0 c = winS m Q 0 (ncol m) c := by
  unfold winV
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold isSpare; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp))]

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- `virt`'s words rounded down to `steps`: all of them. -/
theorem andSteps {m : MachineData} (hv : 8 * (lanes * steps m) ≤ 2 ^ 63 - 8) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 (lanes * steps m)) (UnOp.apply .neg .W64 (BitVec.ofNat 64 (steps m))) =
      BitVec.ofNat 64 (lanes * steps m) := by
  simp only [BinOp.apply, low_W64, ext_W64, negN]
  rw [show steps m = 2 ^ (tau m 5 % 64) from rfl, andNeg (Nat.mod_lt _ (by decide)) (by
    rw [show steps m = 2 ^ (tau m 5 % 64) from rfl] at hv; unfold lanes at hv ⊢; omega), Nat.mul_div_cancel _
    (Nat.two_pow_pos _)]

/-- **`virt` allocated to the output lanes' loop.** -/
theorem laneEntry {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) {m : MachineData} (h : Pre D TP m)
    {G Q Wp P : BitVec 64} {cap : Nat} {st : MachineState} (h159 : At159 D k m G Q Wp P cap st) :
    Eventually stepX (At173 D k m G Q Wp P cap 0) st := by
  have hN := nums h
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk := h159.kk.cf.kept
  have hv := h.ck.virt
  have hst1 : 1 ≤ steps m := Nat.two_pow_pos _
  have wO : Own m st.data.dmem Wp (16 * ncol m) := h159.kk.own (Wp, 16 * ncol m) (by simp [bs3])
  obtain ⟨-, -, wm, wnw, -, wnone⟩ := wO.2 (by omega)
  have wA := fApart wnone wnw b0m (by omega) (by decide)
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (Wp, 80)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨wm.mono (by omega), wnw.mono (by omega)⟩, trivial⟩
      (List.pairwise_pair.mpr ((wA.mono (by omega) (Nat.le_refl _)).symm))
  have lw : ∀ p ∈ L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap,
      (Env.ofMachine st.data [(B0 m, 760), (Wp, 80)] (fun _ => 0) 0).load 0 (p.1 + 8) 8 = p.2 := fun p hp => by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk) (by
      simp only [L14w, LOw, LSw, LPw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((h' | h' | h' | h' | h' | h' | h') | (h' | h')) | (h' | h' | h' | h' | h')) | (h' | h' | h') <;>
        subst h' <;> simp), ← f_b0]
    exact h159.fw p hp
  have l64 := lw (56, Wp) (by simp [LSw])
  have l616 := lw (608, P) (by simp [LPw])
  have l624 := lw (616, BitVec.ofNat 64 (lanes * steps m)) (by simp [LPw])
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := h159.rsp.trans (fB hN).symm
  have hrbx : st.data.regs.get64 .rbx = B0 m + BitVec.ofNat 64 608 := h159.rbx.trans (f_b0 m 600)
  have hm : Match (Env.ofMachine st.data [(B0 m, 760), (Wp, 80)] (fun _ => 0) 0) SL0 st.data := by
    match_with using [SL0] [hrsp, hrbx, l64] []
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (steps m) := h159.rbp
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 158 := h159.r14.trans (by rw [nc])
  have ha := andSteps hv
  ok_split wL0_ok with a_k a_ax a_cx a_dx a_si a_di a_sp a_8 a_9 a_mem a_rg
  have hl25 : lanes * steps m = 25 * steps m := rfl
  have hvl : lanes * steps m < 2 ^ 63 := by omega
  walk_open hp wL0 hwf h159.pc hm [l624, hrbp, ha] [hst1, hl25, hvl] as st1 hm1 hc1 hpc1
  have hf := same_nil hm1 hwf a_mem
  have hkk := hm1.kept hwf
  have sw : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  refine .done _ ⟨hpc1, by decide, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_, ?_, ?_, ?_,
    (reg_all hm1 a_k (by simp)).trans hrbp, ?_, (hm1.regs .r9 _ a_9).trans l64,
    (reg_all hm1 a_k (by simp)).trans h159.r12, (reg_all hm1 a_k (by simp)).trans h159.r13,
    fun p hp => (sw _).trans (h159.fw p hp), fun c hc => ?_, h159.capB, fun t ht => (sw _).trans (h159.pZ t ht),
    MK.step h h159.kk ⟨fun p hp => (sw _).trans (h159.kk.cf.words p hp), hm1.df.trans h159.kk.cf.df, hk.trans hkk⟩
      hkk (by simp [bs3]) (by simp [bs3]) own0 (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf
      fun _ h => h.elim⟩
  · rw [show reg st1.data .rax = _ from hm1.regs .rax _ a_ax]
    simp only [negS, Sym.eval, Env.ofMachine_regs, hrbp, negN]
  · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ a_cx]
    simp only [negS, Sym.eval, Env.ofMachine_regs, hrbp, l624, ha, Nat.sub_zero]
  · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ a_dx]
    simp only [Sym.eval, l616, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
  · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
    simp only [Sym.eval, SBool.eval, Env.ofMachine_regs, hr14]
    decide
  · rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    simp only [Sym.eval, l64, BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ a_8]
    simp only [Sym.eval, Env.ofMachine_regs, hrbp, mulN]
    rw [Nat.mul_comm]
  · rw [winV_zero]
    exact ⟨(sw _).trans (h159.win c hc).1, (sw _).trans (h159.win c hc).2⟩

end

end

end X86.Pilot.LayoutBuild
