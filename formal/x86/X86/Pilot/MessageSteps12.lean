module

public import X86.Pilot.MessageSteps11

/-!
# The pool task of `constraints::message_joined`: a sum's term

Back from `reduce`: the reduced sum plus the linear part to 448, then `mul_unreduced` by `eq`'s values at 1216, the
vector's term of sum `e` at 864 (`dstep`).
-/

namespace X86.Pilot.MessageSteps12

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps9

@[expose] public section

section
variable [Host]

/-- **Back from `reduce`**: `sum.reduce() + linear` times `eq`'s values, unreduced, at 864. -/
theorem dstep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i t b e : Nat} (st : MachineState) (hR : R349 k m i t b e st) :
    Eventually (step1 Host.exe) (D366 k m i t b e) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hpr := hR.pr
  have hsb := hpr.sb
  obtain ⟨hwf, hm⟩ := envF hpre hsb.vb.tk.bs.cf.kept hR.rsp (Host.addrOf (k + 366)).toBitVec
  obtain ⟨hmG, hnG⟩ := mapG hpre hsb.vb.tk.bs.cf.kept
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0)
      (Host.addrOf (k + 366)).toBitVec) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wD_0 with hdi hsi hdx hsp hbp hk5 hx16 hww hrg
  refine walk_then hp wD hwf (by walk_ret) hR.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hreg : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hsb1 := sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hreg .r15 (by simp)).trans hsb.r15)
    ((hreg .r13 (by simp)).trans hsb.r13)
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval
      (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) (Host.addrOf (k + 366)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have hxw : ∀ el < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (448 + 16 * el + 8 * h)) =
      xW m e b el h := fun el hel h hh => by
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hx16 (2 * el + h) (List.mem_range.mpr (by omega)))
    rw [show 448 + 16 * el + 8 * h = 448 + 8 * (2 * el + h) by omega, hw _ (by omega), hx, ev_xor,
      hld (704 + 8 * (2 * el + h)) (by omega), hld (576 + 8 * (2 * el + h)) (by omega),
      show 704 + 8 * (2 * el + h) = 704 + 16 * el + 8 * h by omega,
      show 576 + 8 * (2 * el + h) = 576 + 16 * el + 8 * h by omega, hR.lin el hel h hh, hR.red el hel h hh, xW,
      BitVec.xor_comm]
  refine mulcall hmul hpre hsb1.vb.tk.bs hsp1 (os := 448) (orh := 1216) ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 448))
    ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 1216)) ((hm1.regs .rdi _ hdi).trans hR.r14) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 fun st2 hpc2 hsp2 hprod hf2 hsv2 hcs => ?_
  have hc2 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hq' : q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h <;> simp [h]
    have hq'' : q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h <;> simp [h]
    exact (hcs q hq').trans (hreg q hq'')
  refine ⟨hpc2, ⟨sbs_keep hpre hsb1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hcs .rbp (by simp)) hsv2.2.2 hsv2.2.1 ((hc2 .r15 (by simp)).trans hsb.r15) ((hc2 .r13 (by simp)).trans hsb.r13),
      (hc2 .rbx (by simp)).trans hpr.rbx, (hc2 .r12 (by simp)).trans hpr.r12, ?_⟩, hsp2, fun w hw' => ?_⟩
  · rw [word_keepL (by omega) hf2 (by decide) (by decide), word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hpr.w832
  · have h := hprod (eOfW w) (by unfold eOfW; omega) (w / 4 % 2) (by omega) (w % 2) (by omega)
    rw [show 864 + (64 * (eOfW w / 2) + 32 * (w / 4 % 2) + 16 * (eOfW w % 2) + 8 * (w % 2)) = 864 + 8 * w by
      unfold eOfW; omega] at h
    rw [h]
    have hA : ∀ hh < 2, MulUnreduced.aW st1.data (eOfW w) hh = xW m e b (eOfW w) hh := fun hh hh2 => by
      unfold MulUnreduced.aW
      rw [show MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 448 from
          (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 448), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 448 + (16 * eOfW w + 8 * hh) = 448 + 16 * eOfW w + 8 * hh by omega,
        hxw _ (by unfold eOfW; omega) hh hh2]
    have hB : ∀ hh < 2, MulUnreduced.bW st1.data (eOfW w) hh = eqW m b (eOfW w) hh := fun hh hh2 => by
      unfold MulUnreduced.bW
      rw [show MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 1216 from
          (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 1216), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 1216 + (16 * eOfW w + 8 * hh) = 1216 + 16 * eOfW w + 8 * hh by omega,
        hsb1.eq _ (by unfold eOfW; omega) hh hh2]
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
    rfl

end

end

end X86.Pilot.MessageSteps12
