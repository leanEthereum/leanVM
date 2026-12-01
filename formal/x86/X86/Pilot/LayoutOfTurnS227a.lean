module

public import X86.Pilot.LayoutOfTurnS185b
public import X86.Pilot.RustAlloc

/-!
# `cpu::layout::layout_of`: the count columns' `__rust_alloc`

From the call (`AC`) back to 227 (`call227`): a fresh block of `24 n` bytes, every other byte outside the registry
and the callee's window kept, `TFix` kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS ralL)
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

theorem nCc_pos {t : Nat} (ht : t < 6) : 0 < nCc t ∧ nCc t ≤ 27 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

variable [XHostV] [AllocModel]

/-- What `__rust_alloc` writes, from a call at `F - 8`: bytes not data memory before, the registry, its window. -/
def XA (m : MachineData) (d : DataMem) (a : BitVec 64) : Prop :=
  d.get? a = none ∨ InRange base size a ∨ InRange (F m - BitVec.ofNat 64 (stack + 40)) (stack + 32) a

/-- The callee's window lies inside the function's, below the frame. -/
theorem xa_win {m : MachineData} (hpre : Pre m) {a : BitVec 64}
    (ha : InRange (F m - BitVec.ofNat 64 (stack + 40)) (stack + 32) a) :
    InRange (W m) (wN + 8) a ∧ a.toNat + 8 ≤ (F m).toNat := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at ha
  exact ⟨by rw [inRange_iff (by omega)]; omega, by omega⟩

/-- **The count columns' `__rust_alloc(24 n, 8)`**, back at 227. -/
theorem call227 {k : Nat} (hra : Spec (Labels.label ralL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} (st : MachineState) (h : AC k m t d0 st)
    {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 227) → rspOf st2.data = F m → TFix m t d0 st2 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → reg st2.data .rax ≠ 0 →
      (∀ i < 24 * nCc t, st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none) →
      NoWrap (reg st2.data .rax) (24 * nCc t) → Mapped st2.data.dmem (reg st2.data .rax) (24 * nCc t) →
      Apart (reg st2.data .rax) (24 * nCc t) base size →
      live st2.data.dmem (reg st2.data .rax) = some (24 * nCc t) →
      (∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q) →
      SameOutside st.data.dmem st2.data.dmem (XA m st.data.dmem) → Kept st.data.dmem st2.data.dmem →
      Eventually stepX Q st2) : Eventually stepX Q st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk1 := h.fs.fx.cf.kept
  obtain ⟨env, hpc1⟩ := h.ok
  have hs1 : (rspOf st.data).toNat = (F m).toNat - 8 := by
    rw [h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hWn : (RustAlloc.W st.data).toNat = (F m).toNat - 8 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]
  have hWe : RustAlloc.W st.data = F m - BitVec.ofNat 64 (stack + 40) := by
    apply BitVec.eq_of_toNat_eq
    rw [hWn, toNat_below (by omega)]
    omega
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hP : RustAlloc.Pre st.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [h.rsi]; decide, by omega, ?_, by unfold NoWrap; omega,
      by unfold Apart; omega, h.fs.fx.cf.df.trans hpre.df⟩
    have he : RustAlloc.W st.data = W m + BitVec.ofNat 64 3120 :=
      BitVec.eq_of_toNat_eq (by rw [hWn, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he]
    exact (hpre.wMap.shift (by omega)).of_kept hk1
  have hXm : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬XA m st.data.dmem (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho j hj hx => by
      rcases hx with hx | hx | hx
      · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
      · exact word_reg hpre ho j hj hx
      · have := (xa_win hpre hx).2
        rw [off2, toNat_add_ofNat _ _ (by omega)] at this
        omega
  refine CallFrame.step h.fs.fx.cf hpc1 hra hP (X := XA m st.data.dmem) (fun d' hq =>
    ⟨(hq.1.2.1 hq.2).2.2.2.mono fun a ha => ?_, hq.1.2.2⟩) (fun p hp j hj => hXm p.1 (ws_off m p hp).2 j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl ((hq.1.2.1 hq.2).1.2.1 i hi)
    · exact .inr (.inl ha)
    · rw [hWe] at ha
      exact .inr (.inr ha)
  obtain ⟨⟨-, hq1, hsv⟩, hne⟩ := hq
  obtain ⟨c5, -, c6, c8⟩ := hq1 hne
  have hsz : RustAlloc.sizeOf st.data = 24 * nCc t := by
    unfold RustAlloc.sizeOf; rw [h.rdi]
    show (BitVec.ofNat 64 (24 * nCc t)).toNat = _
    rw [BitVec.toNat_ofNat]
    have := (nCc_pos h.fs.t6).2
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsz] at c5 c6 c8
  have hf2 : SameOutside st.data.dmem st2.data.dmem (XA m st.data.dmem) := c8.mono fun a ha => by
    rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl (c5.2.1 i hi)
    · exact .inr (.inl ha)
    · rw [hWe] at ha
      exact .inr (.inr ha)
  have hnn : ∀ q, (st.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq e => by
    have := c5.2.1 0 (by have := (nCc_pos h.fs.t6).1; omega)
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq; exact absurd hq (by decide)
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    c6.2 q (hnn q hq)
  have hfx2 : TFix m t d0 st2 := TFix.step hpre h.fs.fx hcf2 (h.fs.fx.fw.keep hf2 fun p hp j hj => hXm p.1 (by
      have := fws_off m p hp; omega) j hj) hf2 (fun a ha => by
        rcases ha with ha | ha | ha
        · exact .inr ha
        · exact .inl (.inr (.inr (.inl ha)))
        · obtain ⟨h1, h2⟩ := xa_win hpre ha
          refine .inl (.inl ?_)
          rw [inRange_iff (by omega)] at h1 ⊢
          omega)
    (fun i hi hx => hXm (440 + i) (by omega) 0 (by omega) (by rw [BitVec.add_zero]; exact hx)) hlv
    (h.fs.fx.kd.trans hsv.2.1)
  refine cont st2 hpc2 ?_ hfx2 hcs2 hne c5.2.1 c5.1 c5.2.2.1 c5.2.2.2 c6.1 hlv hf2 hsv.2.1
  rw [hsp2, h.rsp]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_below (by omega)]
  show ((F m).toNat - 8 + 8) % 2 ^ 64 = _
  omega

end

end X86.Pilot.LayoutOf
