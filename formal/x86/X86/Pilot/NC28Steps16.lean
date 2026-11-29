module

public import X86.Pilot.NC28Steps15
public import X86.Pilot.VecLanes
public import X86.Pilot.LayerMulAdd

/-!
# `Dense::table`'s pool task (`New_call_28`): an item's values

Back from `memcpy`: `Acc8::sum` of each accumulator copy (the binary XORs an accumulator's four registers and the two
128-bit lanes, then reduces: `coefQ`, which is `valW` by `coefQ_eval`) added to the block's partial; the next item or
the block's output (`gstep`).
-/

namespace X86.Pilot.NC28Steps16

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps9
open X86.Pilot.XmulXAt (redX_eval)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)

@[expose] public section

section
variable [Host]

/-! ## The lanes' sums -/

theorem laneQ (E : Env) {k c i : Nat} {A : Nat → BitVec 64}
    (hL : ∀ e < 8, E.load 0 (1632 + 256 * k + accOff e c i) 8 = A e) :
    (yQ k c (2 + i)).eval E ^^^ (yQ k c i).eval E = xs 8 A := by
  have f : ∀ e < 8, ∀ o, o = 1632 + 256 * k + accOff e c i → E.load 0 o 8 = A e :=
    fun e he o ho => by rw [ho]; exact hL e he
  simp only [yQ, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [f 0 (by decide) (1632 + 256 * k + 32 * c + 8 * i) (by unfold accOff; omega),
    f 2 (by decide) (1632 + 256 * k + 32 * c + 8 * i + 64) (by unfold accOff; omega),
    f 4 (by decide) (1632 + 256 * k + 32 * c + 8 * i + 128) (by unfold accOff; omega),
    f 6 (by decide) (1632 + 256 * k + 32 * c + 8 * i + 192) (by unfold accOff; omega),
    f 1 (by decide) (1632 + 256 * k + 32 * c + 8 * (2 + i)) (by unfold accOff; omega),
    f 3 (by decide) (1632 + 256 * k + 32 * c + 8 * (2 + i) + 64) (by unfold accOff; omega),
    f 5 (by decide) (1632 + 256 * k + 32 * c + 8 * (2 + i) + 128) (by unfold accOff; omega),
    f 7 (by decide) (1632 + 256 * k + 32 * c + 8 * (2 + i) + 192) (by unfold accOff; omega)]
  simp only [xs]
  ac_rfl

theorem laneQ_sum (E : Env) {k c i : Nat} (hi : i < 2) {A : Nat → BitVec 64}
    (hL : ∀ e < 8, E.load 0 (1632 + 256 * k + accOff e c i) 8 = A e) :
    (Sym.vlane (vQ k c) i).eval E = xs 8 A := by
  rw [← laneQ E hL]
  show ((vQ k c).eval E).extractLsb' (64 * i) 64 = _
  rw [vQ, xor128 E _ _ hi, lanes4_lane E _ _ _ _ (by omega), lanes4_lane E _ _ _ _ (by omega)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

/-- **A value's coefficient**: the binary's reduction of the lanes' sums is `Acc8::sum`'s. -/
theorem coefQ_eval (E : Env) {m : MachineData} {t k c : Nat}
    (hL : ∀ e < 8, ∀ h < 2, E.load 0 (1632 + 256 * k + accOff e c h) 8 = accW m t (cnt m t) k e c h) :
    (coefQ k c).eval E = valW m t k c := by
  rw [coefQ, redX_eval, laneQ_sum E (by decide) (fun e he => hL e he 0 (by decide)),
    laneQ_sum E (by decide) (fun e he => hL e he 1 (by decide))]
  rfl

/-- The partial after one more item. -/
theorem part_succ {m : MachineData} {b t i cc : Nat} (h : loB m b ≤ t) :
    valW m t i cc ^^^ partW m b (t - loB m b) i cc = partW m b (t + 1 - loB m b) i cc := by
  rw [show t + 1 - loB m b = t - loB m b + 1 by omega]
  show _ = partW m b (t - loB m b) i cc ^^^ valW m (loB m b + (t - loB m b)) i cc
  rw [show loB m b + (t - loB m b) = t by omega, BitVec.xor_comm]

/-! ## The step -/

/-- **An item's values** added to the partial: the next item, or the block's output. -/
theorem gstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState)
    (hG : G288 k m b t st) :
    Eventually (step1 Host.exe) (fun st' => I43 k m b (t + 1) st' ∨ S370 k m b st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hG.iv
  have hT := hV.it
  have hB := hT.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SG st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.rbx, .ptr 0 1632)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hG.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hG.rbx.trans (eval_ptr rfl 1632).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → E.load 0 o 8 = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hcoef : ∀ i < 4, ∀ cc < 2, (coefQ i cc).eval E = valW m t i cc := fun i hi cc hcc =>
    coefQ_eval E fun e he h hh => by
      rw [hld _ (by unfold accOff; omega)]
      exact hG.cp i hi e he cc hcc h hh
  obtain ⟨-, hhi, -, hhb⟩ := bnd hpre hB.lt
  have htl := hT.lt
  have htg := hT.ge
  have hcG : cG.eval E = !decide (t + 1 = hiB m b) := by
    show (!CmpOp.apply .eq .W64 ((Sym.reg .r14).eval E) ((Sym.load 0 224 8).eval E)) = _
    rw [show (Sym.reg .r14).eval E = _ from hG.r14, show (Sym.load 0 224 8).eval E = _ from hld 224 (by decide),
      hT.w224]
    simp only [CmpOp.apply, low_W64]
    rw [eqN (by omega) (by omega)]
  ok_split wG_ok with r0 f0 hkp hpo hww
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have key : ∀ st1 : MachineState, Match E wG.S0 st1.data →
      rspOf st1.data = G m + BitVec.ofNat 64 128 ∧ st1.data.regs.get64 .r14 = BitVec.ofNat 64 (t + 1) ∧
      Bk m b st1 ∧ fw m st1.data.dmem 224 = BitVec.ofNat 64 (hiB m b) ∧ fw m st1.data.dmem 216 = ncP m ∧
      fw m st1.data.dmem 160 = mP m ∧ Pw m b (t + 1 - loB m b) st1.data.dmem := by
    intro st1 hm1
    have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wG.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r0]; rfl) rfl ho
    refine ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), (kp_reg hm1 hkp (by simp)).trans hG.r14,
      bk_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hB (by decide),
      (fwL hpre hf1 (o := 224) (lo := 160) (hi := 232) (by decide) (by decide) (by decide) (by decide)).trans hT.w224,
      (fwL hpre hf1 (o := 216) (lo := 160) (hi := 232) (by decide) (by decide) (by decide) (by decide)).trans hT.w216,
      (fwL hpre hf1 (o := 160) (lo := 160) (hi := 232) (by decide) (by decide) (by decide) (by decide)).trans hT.w160,
      fun i hi cc hcc => ?_⟩
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hpo i (List.mem_range.mpr hi)) cc (List.mem_range.mpr hcc)
    rw [hw1 _ (by omega), beq_iff_eq.mp hx]
    show BinOp.apply .xor .W64 ((coefQ i cc).eval E) (E.load 0 (320 + 16 * i + 8 * cc) 8) = _
    rw [hcoef i hi cc hcc, hld _ (by omega), hT.pw i hi cc hcc]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact part_succ htg
  refine walk_then hp wG hwf (by walk_ret) hG.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hc : cG.eval E = true := hc1.1
    rw [hcG] at hc
    have hlt : t + 1 < hiB m b := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key st1 hm1
    exact ⟨hpc1, k1, k2, ⟨k3, by omega, hlt, k4, k5, k6, k7⟩⟩
  · have hc : cG.eval E = false := hc1.1
    rw [hcG] at hc
    have heq : t + 1 = hiB m b := by
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      exact hc
    obtain ⟨k1, -, k3, -, -, -, k7⟩ := key st1 hm1
    rw [heq] at k7
    exact ⟨hpc1, k1, k3, k7⟩

end

end

end X86.Pilot.NC28Steps16
