module

public import X86.Pilot.LayoutOfTurnKit5
public import X86.Pilot.LayoutOfTurnWalks3
public import X86.Pilot.GrowNNOne

/-!
# `cpu::layout::layout_of`: a flush's `grow_one`

At a call of `RawVec::grow_one` on one of the two full `Vec<Vec<Coord>>`s (header at frame `hv`, 104 or 32), after a
walk writing only the return slot: back from it with the loop's state, room for one more element, the frame's bytes
outside the header's first 16 kept, a `Vec<Coord>` at the frame's 80 kept (`growVV`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.GrowKit
open X86.Pilot.LayoutOfTurnWalks

@[expose] public section

variable [AllocModel]

/-- **A `Vec<Vec<Coord>>` kept**, its buffer data memory after the change. -/
theorem VVAt.keepM {m : MachineData} {d0 d d' : DataMem} {hs : List (BitVec 64)} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hYX : ∀ a, Yn m d0 d hs a → ¬X a)
    (hY : ∀ a, Yn m d0 d hs a → Yn m d0 d' hs a) {h : BitVec 64} (h0 : capAt d' h = capAt d h)
    (h8 : ptrAt d' h = ptrAt d h) (h16 : lenAt d' h = lenAt d h)
    (hbuf : ∀ j < 24 * lenAt d h, ¬X (ptrAt d h + BitVec.ofNat 64 j))
    (hkm : capAt d h ≠ 0 → Mapped d' (ptrAt d h) (capAt d h * 24))
    (hlv : capAt d h ≠ 0 → live d' (ptrAt d h) = live d (ptrAt d h)) {css : List (List Coord)}
    (hv : VVAt m d0 d hs h css) : VVAt m d0 d' hs h css := by
  refine ⟨h16.trans hv.len, by rw [h0]; exact hv.le, by rw [h0]; exact hv.c63,
    fun z => by rw [h8]; exact hv.dg (by rw [← h0]; exact z), fun z => ?_, fun i hi => ?_⟩
  · rw [h0] at z
    obtain ⟨o1, o2, -, o4, o5, o6⟩ := hv.own z
    rw [h0, h8]
    exact ⟨o1, (hlv z).trans o2, hkm z, o4, o5, o6⟩
  · rw [h8]
    have hl := hv.len
    have hi' : i < lenAt d h := by omega
    refine (hv.el i hi).moveG hf hYX hY ?_ (el_words hf hbuf hi' (o := 8) (by omega))
      (el_words hf hbuf hi' (o := 16) (by omega))
    have := el_words hf hbuf hi' (o := 0) (by omega)
    rwa [BitVec.add_zero] at this

variable [XHostV]

/-- **`TFix` through a callee** that may free blocks new since `d0`: the registry kept at `d0`'s data bytes. -/
theorem TFix.stepD {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {st st2 : MachineState}
    (h : TFix m t d0 st) (hcf : CallFrame m (F m) (ws m) st2.data)
    (hfw : WordsAt st2.data.dmem (F m) (fws m)) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem X) (hX : ∀ a, X a → Xk m d0 a ∨ st.data.dmem.get? a = none)
    (hod : ∀ i < 6, ¬X (F m + BitVec.ofNat 64 (440 + i)))
    (hlv : ∀ q, (d0.get? q).isSome → live st2.data.dmem q = live st.data.dmem q)
    (hkd : Kept d0 st2.data.dmem) : TFix m t d0 st2 := by
  refine ⟨hcf, hfw, fun i hi => (hf _ (hod i hi)).trans (h.od i hi), (h.fr.trans hf).mono fun a ha => ha.elim id
    fun hx => ?_, fun q hq => (hlv q hq).trans (h.lv q hq), h.bd, h.k0, hkd⟩
  rcases hX a hx with h1 | h1
  · exact h1
  · by_cases hg : InRange base size a
    · exact .inr (.inr (.inl hg))
    · exact .inr (.inr (.inr (fresh0 hpre h.fr h.cf.kept hg h1)))

omit [AllocModel] [XHostV] in
theorem hs0_mem {m : MachineData} {hv : Nat} (hhv : hv = 104 ∨ hv = 32) :
    ∀ v ∈ hs0 m, v = F m + BitVec.ofNat 64 hv ∨ v = F m + BitVec.ofNat 64 (136 - hv) := by
  intro v hv'
  simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hhv with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp

omit [AllocModel] [XHostV] in
theorem hs0_in {m : MachineData} {hv : Nat} (hhv : hv = 104 ∨ hv = 32) :
    F m + BitVec.ofNat 64 hv ∈ hs0 m ∧ F m + BitVec.ofNat 64 (136 - hv) ∈ hs0 m := by
  rcases hhv with rfl | rfl <;> exact ⟨by simp [hs0], by simp [hs0]⟩

end

end X86.Pilot.LayoutOf
