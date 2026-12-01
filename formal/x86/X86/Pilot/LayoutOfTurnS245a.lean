module

public import X86.Pilot.LayoutOfTurnS242

/-!
# `cpu::layout::layout_of`: a count column's `malloc(32)`

From the call (`CM`) back to 245 (`call245`): a fresh block of 32 bytes, every other byte outside the registry and
the callee's window kept, `TFix` kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS)
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- A tag stored by a walk: the four bytes of a literal at a region's base. -/
theorem tag_walk [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : E.regions[r]? = some (b, sz)) (hle : 4 ≤ sz) {c : Nat}
    (hl : loadSym S.mem r 0 4 = .lit c) : TagAt d.dmem b c := fun i hi => by
  have h0 := hm.mem r b sz hb i (by omega)
  rw [memByte_eq hwf hb (by omega)] at h0
  rw [h0]
  have h1 := hm.byteOf_loadSym hwf hb (o := 0) (n := 4) (by omega) (by omega) hi
  rw [hl, Nat.zero_add] at h1
  rw [← h1]
  rfl

variable [XHostV] [AllocModel]

/-- **A count column's `malloc(32)`**, back at 245. -/
theorem call245 {k : Nat} (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {p : BitVec 64} {j : Nat} (st : MachineState)
    (h : CM k m t d0 p j st) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 245) → rspOf st2.data = F m → TFix m t d0 st2 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → reg st2.data .rax ≠ 0 →
      (∀ i < 32, st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none) →
      NoWrap (reg st2.data .rax) 32 → Mapped st2.data.dmem (reg st2.data .rax) 32 →
      Apart (reg st2.data .rax) 32 base size → live st2.data.dmem (reg st2.data .rax) = some 32 →
      (∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q) →
      SameOutside st.data.dmem st2.data.dmem (XA m st.data.dmem) → Kept st.data.dmem st2.data.dmem →
      Eventually stepX Q st2) : Eventually stepX Q st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk1 := h.fs.fx.cf.kept
  obtain ⟨env, hpc1⟩ := h.ok
  have hs1 : (rspOf st.data).toNat = (F m).toNat - 8 := by
    rw [h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hWn : (win st.data).toNat = (F m).toNat - 8 - stack := by
    unfold win; rw [toNat_below (by omega), hs1]
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hP : MallocPre st.data := by
    refine ⟨by omega, ?_, by unfold NoWrap; omega, by unfold Apart; omega, h.fs.fx.cf.df.trans hpre.df⟩
    have he : win st.data = W m + BitVec.ofNat 64 3152 :=
      BitVec.eq_of_toNat_eq (by rw [hWn, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he]
    exact (hpre.wMap.shift (by omega)).of_kept hk1
  have hwin : ∀ a, InRange (win st.data) stack a → InRange (F m - BitVec.ofNat 64 (stack + 40)) (stack + 32) a :=
    fun a ha => by
      rw [inRange_iff (by omega)] at ha
      rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]
      omega
  have hXm : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬XA m st.data.dmem (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho j hj => xa_frame hpre hk1 ho j hj
  have hrdi : (reg st.data .rdi).toNat = 32 := by rw [h.rdi]; rfl
  refine CallFrame.step h.fs.fx.cf hpc1 hmal hP (X := XA m st.data.dmem) (fun d' hq =>
    ⟨((hq.1.2.1 hq.2).2.2.2).mono fun a ha => ?_, hq.1.2.2⟩) (fun p hp j hj => hXm p.1 (ws_off m p hp).2 j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl ((hq.1.2.1 hq.2).1.2.1 i hi)
    · exact .inr (.inl ha)
    · exact .inr (.inr (hwin a ha))
  obtain ⟨⟨-, hq1, hsv⟩, hne⟩ := hq
  obtain ⟨c5, -, c6, c8⟩ := hq1 hne
  rw [hrdi] at c5 c6 c8
  have hf2 : SameOutside st.data.dmem st2.data.dmem (XA m st.data.dmem) := c8.mono fun a ha => by
    rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl (c5.2.1 i hi)
    · exact .inr (.inl ha)
    · exact .inr (.inr (hwin a ha))
  have hnn : ∀ q, (st.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq e => by
    have := c5.2.1 0 (by omega)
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
