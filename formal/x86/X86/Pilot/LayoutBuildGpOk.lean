module

public import X86.Pilot.LayoutBuildGpFam

/-!
# `cpu::layout::build`: `GpOk` proved

Block 6 to 7: `wG` to `dispatch(count, New_call_40, &[G])`, `dispatch`'s single-thread contract (`DispatchSpecI D`,
from an inline entry) over `gpF`, and on the join `g_powers`' words. `g_pow`'s tables at the entry (`GpTab`: data memory
apart from the window and the registry, the matrix's bytes, the task's code pointer below `2^32`) come from the
precondition's `TP`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildDWalks
open X86.Code.F.Layout_build_449cb0cf (code jumps)
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`g_pow`'s tables at the entry.** -/
structure GpTab (D : Nat) (m : MachineData) : Prop where
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W D m) (wN D + 8)
  hW : Apart GPow.hiT 524288 (W D m) (wN D + 8)
  mW : Apart GPow.mT 8 (W D m) (wN D + 8)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  lab : (Labels.label X86.Code.F.New_call_390ccfe5.sym).toBitVec.toNat < 2 ^ 32

omit [XHostV] in
/-- A step writing inside the window only: `Keep`, the registry. -/
theorem memKeep {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d d' : DataMem}
    {X : BitVec 64 → Prop} (kp : Keep D m d) (hf : SameOutside d d' X) (hX : ∀ a, X a → InRange (W D m) (wN D) a) :
    Keep D m d' ∧ ∀ q, live d' q = live d q := by
  have hN := nums h
  have wnw : NoWrap (W D m) (wN D) := h.wNw.mono (by omega)
  have gw : Apart base size (W D m) (wN D) := (h.wG.mono (by omega) (Nat.le_refl _)).symm
  have hl : ∀ q, live d' q = live d q :=
    live_eq hf fun i hi hx => not_inRange_of_apart gw base_nw wnw hi (hX _ hx)
  exact ⟨⟨(kp.fr.trans hf).mono fun a ha => ha.elim id fun hx => .inl (hX a hx),
    fun q hq => (hl q).trans (kp.lv q hq)⟩, hl⟩

/-- The tables' bytes, as at the entry. -/
theorem tabSame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) (tab : GpTab D m)
    {d : DataMem} (kp : Keep D m d) {p : BitVec 64}
    (hp : InRange GPow.loT 524288 p ∨ InRange GPow.hiT 524288 p ∨ InRange GPow.mT 8 p) :
    d.get? p = m.dmem.get? p := by
  have hN := nums h
  have wnw : NoWrap (W D m) (wN D) := h.wNw.mono (by omega)
  refine kp.fr p fun hx => ?_
  rcases hx with hx | hx | hx
  · rcases hp with hp | hp | hp
    · exact apartNot (tab.lW.mono (Nat.le_refl _) (by omega)) tab.lNw wnw hp hx
    · exact apartNot (tab.hW.mono (Nat.le_refl _) (by omega)) tab.hNw wnw hp hx
    · exact apartNot (tab.mW.mono (Nat.le_refl _) (by omega)) tab.mNw wnw hp hx
  · rcases hp with hp | hp | hp
    · exact apartNot tab.lG tab.lNw base_nw hp hx
    · exact apartNot tab.hG tab.hNw base_nw hp hx
    · exact apartNot tab.mG tab.mNw base_nw hp hx
  · rcases hp with hp | hp | hp
    · have := mapAt tab.lMap hp; rw [hx] at this; exact absurd this (by decide)
    · have := mapAt tab.hMap hp; rw [hx] at this; exact absurd this (by decide)
    · have := mapAt (fun i hi => by rw [tab.mAt i (by simpa [GPow.mBytes] using hi)]; rfl) hp
      rw [hx] at this
      exact absurd this (by decide)

/-- `g_pow` as at the entry. -/
theorem gpowSame {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (tab : GpTab D m)
    (kp : Keep D m d.dmem) {e : Nat} (he : e < 2 ^ 32) : GPowersTask.gpowE d e = GPowersTask.gpowE m e :=
  GPowersTask.gpowE_congr
    (fun i hi => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact tabSame h tab kp (.inl (DispatchKit.inRange_self tab.lNw (by omega))))
    (fun i hi => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact tabSame h tab kp (.inr (.inl (DispatchKit.inRange_self tab.hNw (by omega))))) he

/-- The frame's words at `g_powers`' dispatch. -/
def L6 (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  ws m ++ [(16, progP m), (592, BitVec.ofNat 64 (cells m))] ++ [(368, BitVec.ofNat 64 (gpn m)), (376, G)]

omit [AllocModel] [XHostV] in
theorem l6_off {m : MachineData} {G : BitVec 64} : ∀ p ∈ L6 m G, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [L6, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> simp

end

end

end X86.Pilot.LayoutBuild
