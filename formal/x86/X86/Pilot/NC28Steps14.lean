module

public import X86.Pilot.NC28Steps13

/-!
# `Dense::table`'s pool task (`New_call_28`): a chunk's end

Back from product 3: the product XORed into accumulator 3, then the next chunk's head or, after the last chunk, the
item's sums (`wstep`).
-/

namespace X86.Pilot.NC28Steps14

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps11 X86.Pilot.NC28Steps12
open X86.Pilot.NC28Steps13

@[expose] public section

section
variable [Host]

/-- Every accumulator past chunk `q`. -/
theorem ac_four {m : MachineData} {t q : Nat} {d : DataMem} (h : Ac m t q 4 d) : Ac m t (q + 1) 0 d :=
  fun i hi e he cc hc h' hh => by
    rw [h i hi e he cc hc h' hh]
    simp only [hi, Nat.not_lt_zero, ↓reduceIte]

/-- **A chunk's end**: the next chunk's head, or the item's sums. -/
theorem wstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState)
    (hU : U247 k m b t q 3 st) :
    Eventually (step1 Host.exe) (fun st' => C119 k m b t (q + 1) st' ∨ F279 k m b t st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hU.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SU 3) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (256 * (3 + 1))), (.r13, .lit (256 * 3)),
        (.r14, .ptr 0 (440 + 16 * 3)), (.r15, .ptr 0 1632)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hU.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hU.r12, hU.r13, hU.r14.trans (eval_ptr rfl _).symm,
        hU.r15.trans (eval_ptr rfl _).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wU3_ok with r0 f0 hau r14 rsi rbx ww
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hcl : cnt m t - q - 1 < 2 ^ 64 := by have := cntLt (m := m) t; omega
  have hcU : cU.eval E = !decide (cnt m t - q - 1 = 0) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 152 8).eval E) ((Sym.load 0 152 8).eval E))
      (BitVec.ofNat 64 0)) = _
    rw [hld 152 (by decide), hU.ch.w152, eqz hcl]
  have key : ∀ st1 : MachineState, Match E wU3.S0 st1.data →
      rspOf st1.data = G m + BitVec.ofNat 64 128 ∧ st1.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m) ∧
      st1.data.regs.get64 .r14 = BitVec.ofNat 64 (cAt m t (q + 1)) ∧
      st1.data.regs.get64 .rsi = BitVec.ofNat 64 (cnt m t - (q + 1)) ∧ Ww m b t st1 ∧
      Ac m t (q + 1) 0 st1.data.dmem := by
    intro st1 hm1
    have hf1 := frW hm1 hwf ww (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wU3.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r0]; rfl) rfl ho
    have hacc : ∀ w < 32, fw m st1.data.dmem (2656 + 256 * 3 + 8 * w) =
        fw m st.data.dmem (1632 + 8 * w) ^^^ fw m st.data.dmem (2656 + 256 * 3 + 8 * w) := fun w hw => by
      rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hau w (List.mem_range.mpr hw))]
      show BinOp.apply .xor .W64 ((Sym.load 0 (1632 + 8 * w) 8).eval E)
        ((Sym.load 0 (2656 + 256 * 3 + 8 * w) 8).eval E) = _
      rw [hld _ (by omega), hld _ (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hoth : ∀ i < 4, i ≠ 3 → ∀ o, 2656 + 256 * i ≤ o → o + 8 ≤ 2912 + 256 * i →
        fw m st1.data.dmem o = fw m st.data.dmem o := fun i hi hij o ho1 ho2 =>
      fwL hpre hf1 (lo := 2656 + 256 * i) (hi := 2912 + 256 * i) (by lim_dec) ho1 ho2 (by omega)
    refine ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), (hm1.regs .rbx _ rbx).trans hU.rbx, ?_, ?_,
      ww_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hW (by decide) (by decide),
      ac_four (ac_next hU.ac hU.prod hacc hoth fun _ _ _ => rfl)⟩
    · rw [hm1.regs .r14 _ r14, hld 144 (by decide), hU.ch.w144]
      unfold cAt
      rw [show 4096 * kk m t + 8 * q + 8 = 4096 * kk m t + 8 * (q + 1) by omega]
    · rw [hm1.regs .rsi _ rsi, hld 152 (by decide), hU.ch.w152, Nat.sub_sub]
  refine walk_then hp wU3 hwf (by walk_ret) hU.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hc : cU.eval E = true := hc1.1
    rw [hcU] at hc
    have hlt : q + 1 < cnt m t := by
      have := hU.lt
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key st1 hm1
    exact ⟨hpc1, hlt, k1, k2, k3, k4, k5, k6⟩
  · have hc : cU.eval E = false := hc1.1
    rw [hcU] at hc
    have heq : q + 1 = cnt m t := by
      have := hU.lt
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      omega
    obtain ⟨k1, -, -, -, k5, k6⟩ := key st1 hm1
    rw [heq] at k6
    exact ⟨hpc1, k1, k5.rw.iv, k6⟩

end

end

end X86.Pilot.NC28Steps14
