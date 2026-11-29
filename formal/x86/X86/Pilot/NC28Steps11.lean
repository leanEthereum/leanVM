module

public import X86.Pilot.NC28Steps10

/-!
# `Dense::table`'s pool task (`New_call_28`): `mul_unreduced`'s call, the last `x_at` turn

One `mul_unreduced` call on frame operands (`mcall`); turn 7: `x f` to 1504, `w0 + w1` to 512, the operand pointers,
then product 0 (`ustep0`).
-/

namespace X86.Pilot.NC28Steps11

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section
variable [Host]

/-- **One `mul_unreduced` call**: operands at frame offsets `a` and `c`, the product at 1632. -/
theorem mcall {k : Nat} (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) {m : MachineData}
    (hpre : Pre m) {a c : Nat} (ha1 : 128 ≤ a) (ha2 : a + 128 ≤ 1632) (ha3 : a % 32 = 0) (hc1 : 128 ≤ c)
    (hc2 : c + 128 ≤ 1632) (hc3 : c % 32 = 0) (hac : a + 128 ≤ c ∨ c + 128 ≤ a) {E : Env} {st1 : MachineState}
    (hpc : Stop.Ok E k st1 (.call mulL 247)) (hcf : CallFrame m (SA m) (ws m) st1.data)
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 120) (hdi : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1632)
    (hsi : st1.data.regs.get64 .rsi = G m + BitVec.ofNat 64 a)
    (hdx : st1.data.regs.get64 .rdx = G m + BitVec.ofNat 64 c) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 247) → rspOf st2.data = G m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ cc < 2, ∀ h < 2, fw m st2.data.dmem (1632 + accOff e cc h) =
        (kar cc (fw m st1.data.dmem (a + 16 * e)) (fw m st1.data.dmem (a + 16 * e + 8))
          (fw m st1.data.dmem (c + 16 * e)) (fw m st1.data.dmem (c + 16 * e + 8))).extractLsb' (64 * h) 64) →
      SameOutside st1.data.dmem st2.data.dmem (limF m [(0, 1632, 1888)]) → CallFrame m (SA m) (ws m) st2.data →
      Saved st1.data st2.data → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hcf.kept
  have fp : ∀ o n, o + n ≤ 3712 → 0 < n → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n ∧
      NoWrap (G m + BitVec.ofNat 64 o) n := fun o n h hn => frame_part hmG hnG (Kept.refl _) h hn
  have fa : ∀ o1 n1 o2 n2, o1 + n1 ≤ 3712 → o2 + n2 ≤ 3712 → 0 < n1 → 0 < n2 →
      (o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) →
      Apart (G m + BitVec.ofNat 64 o1) n1 (G m + BitVec.ofNat 64 o2) n2 :=
    fun o1 n1 o2 n2 h1 h2 h3 h4 h5 => frame_apart hnG h1 h2 h3 h4 h5
  have al : ∀ o, o % 32 = 0 → o ≤ 3712 → (G m + BitVec.ofNat 64 o).toNat % 32 = 0 := fun o h ho => by
    rw [g_add hpre ho]; omega
  have hP : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MulUnreduced.selfOf, MulUnreduced.rhsOf, MulUnreduced.outOf, hsi, hdx, hdi, hsp]
    · exact (fp a 128 (by omega) (by decide)).1
    · exact (fp a 128 (by omega) (by decide)).2
    · exact (fp c 128 (by omega) (by decide)).1
    · exact (fp c 128 (by omega) (by decide)).2
    · exact (fp 1632 256 (by decide) (by decide)).1
    · exact (fp 1632 256 (by decide) (by decide)).2
    · exact (fp 120 8 (by decide) (by decide)).1
    · exact (fp 120 8 (by decide) (by decide)).2
    · exact al a ha3 (by omega)
    · exact al c hc3 (by omega)
    · exact al 1632 rfl (by decide)
    · exact fa a 128 c 128 (by omega) (by omega) (by decide) (by decide) hac
    · exact fa a 128 1632 256 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa a 128 120 8 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa c 128 1632 256 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa c 128 120 8 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa 1632 256 120 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  have hX : ∀ p, InRange (MulUnreduced.outOf st1.data) 256 p → limF m [(0, 1632, 1888)] p := fun p h => by
    unfold MulUnreduced.outOf at h
    rw [hdi] at h
    exact inR_limF hpre (by decide) h
  refine CallFrame.step hcf hpc hmul hP (X := limF m [(0, 1632, 1888)]) (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩)
    (ws_notF hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hpr, hf2, hsv⟩ := hq
  refine cont st2 hpc2 (by rw [rsp_back hsp hsp2]) (fun e he cc hc h hh => ?_) (hf2.mono hX) hcf2 hsv
  have := hpr e he cc hc h hh
  unfold MulUnreduced.outOf MulUnreduced.aW MulUnreduced.bW MulUnreduced.selfOf MulUnreduced.rhsOf at this
  rw [hdi, hsi, hdx, offA, offA, offA, offA, offA] at this
  unfold fw accOff
  rw [this, show a + (16 * e + 8 * 0) = a + 16 * e by omega, show a + (16 * e + 8 * 1) = a + 16 * e + 8 by omega,
    show c + (16 * e + 8 * 0) = c + 16 * e by omega, show c + (16 * e + 8 * 1) = c + 16 * e + 8 by omega]

end

end

end X86.Pilot.NC28Steps11
