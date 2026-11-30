module

public import X86.Pilot.STPushHead

/-!
# `Hints::push`: back from `Hints::stream`, the common facts

At a machine `AtCall` the hints' header and block are the entry's (`hdr1`, `cap1`, `ptr1`, `len1`), the old block
misses the window (`old_off`); the frame's words and the window survive `Hints::stream` (`frame_out`, `frame_win`,
`winM`).
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

theorem W1_nat {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) :
    (STStream.W m1).toNat = (B m).toNat - (stack + 280) := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  show (rspOf m1 - BitVec.ofNat 64 (stack + 280)).toNat = _
  rw [hA.rsp, toNat_below (by omega_only [hB, h0])]

/-- The frame's words miss a range that misses the frame from offset 8. -/
theorem frame_out {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : ∀ a, (B m).toNat + 8 ≤ a.toNat → a.toNat < (B m).toNat + 56 → ¬X a) :
    ∀ p ∈ ws m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  intro p hp i hi
  have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (B m).toNat + (p.1 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi])]
  exact hX _ (by omega) (by omega)

/-- A byte of the frame from offset 8 is in the window and was data memory. -/
theorem frame_win {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) {a : BitVec 64}
    (h1 : (B m).toNat + 8 ≤ a.toNat) (h2 : a.toNat < (B m).toNat + 56) :
    ¬Off m a ∧ (m1.dmem.get? a).isSome := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  refine ⟨fun h => by unfold Off at h; omega_only [h, h1, h2, hB, hW, h0, w0], hA.kept _ ?_⟩
  have e : W m + BitVec.ofNat 64 (a.toNat - (W m).toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, hB, hW, h0, w0])]
    omega_only [h1, hB, hW, h0]
  rw [← e]
  exact hpre.stk.wMap _ (by omega_only [h1, h2, hB, hW, h0, w0])

/-- The hints' header at the call is the entry's. -/
theorem hdr1 {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) {o : Nat} (ho : o + 8 ≤ 24) :
    word m1.dmem (reg m .rdi + BitVec.ofNat 64 o) = word m.dmem (reg m .rdi + BitVec.ofNat 64 o) := by
  have vN : NoWrap (reg m .rdi) 24 := by have := (hpre.st m1 hA).vN; unfold STStream.vOf at this; rwa [hA.rdi] at this
  exact hA.fr.word fun i hi => off_notB hpre (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact off_of_apart vN hpre.vW (by omega))

theorem cap1 {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) :
    capAt m1.dmem (reg m .rdi) = capAt m.dmem (reg m .rdi) := by
  have := hdr1 hpre hA (o := 0) (by decide)
  simp only [BitVec.add_zero] at this
  unfold capAt
  rw [this]

theorem ptr1 {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) :
    ptrAt m1.dmem (reg m .rdi) = ptrAt m.dmem (reg m .rdi) := hdr1 hpre hA (o := 8) (by decide)

theorem len1 {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) :
    lenAt m1.dmem (reg m .rdi) = lenAt m.dmem (reg m .rdi) := by
  unfold lenAt
  rw [hdr1 hpre hA (o := 16) (by decide)]

/-- The hints' old block misses the window. -/
theorem old_off {m m1 : MachineData} (hpre : Pre m) (hA : AtCall m m1) {a : BitVec 64} (ha : ¬Off m a) :
    ¬InRange (STStream.ptrM m1) (STStream.blkM m1) a := by
  have hs1 := hpre.st m1 hA
  have hv : STStream.vOf m1 = reg m .rdi := hA.rdi
  unfold STStream.ptrM STStream.blkM blkAt
  rw [hv]
  split
  · intro hin
    unfold InRange at hin
    omega
  · next hc =>
    have own := hs1.vec.own
    unfold STStream.vOf at own
    rw [hA.rdi] at own
    obtain ⟨-, -, -, o4, -, -⟩ := own hc
    have bW := hpre.bW (by rwa [cap1 hpre hA] at hc)
    rw [← cap1 hpre hA, ← ptr1 hpre hA] at bW
    unfold NoWrap at o4
    unfold Apart at bW
    unfold Off at ha
    intro hin
    rw [inRange_iff o4] at hin
    omega

/-- The window survives `Hints::stream`. -/
theorem winM {m m1 mS : MachineData} (hpre : Pre m) (hA : AtCall m m1)
    (hsv : SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1))) : Mapped mS.dmem (W m) (stack + 336) := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geo hpre
  intro i hi
  refine hsv.2.1 _ (old_off hpre hA fun h => ?_) (hA.kept _ (hpre.stk.wMap i hi))
  unfold Off at h
  rw [toNat_add_ofNat _ _ (by omega_only [w0, hi])] at h
  omega_only [h, hi]

end

end X86.Pilot.STPush
