module

public import X86.Pilot.MallocKit

/-!
# After `calloc`

`afterCalloc`: `MallocKit.afterMalloc` for `calloc(k, s)`, its block of `k * s` zero bytes.
-/

namespace X86.Pilot.MallocKit

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- **After `calloc`**, called from the frame's base after writes in the frame only: a fresh nonnull block of
`k * s` zero bytes at RAX (`k * s < 2 ^ 64`), 16-byte aligned, in the registry; every byte outside it, the registry,
the window and the frame as at the entry. -/
theorem afterCalloc {fr : Nat} {m d d' : MachineData} (h : Stk fr m) (hsp : rspOf d = R fr m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (R fr m) fr)) (hq : NonNull CallocPost d d') :
    reg d' .rax ≠ 0 ∧ (reg d .rdi).toNat * (reg d .rsi).toNat < 2 ^ 64 ∧
      Fresh m.dmem d'.dmem (reg d' .rax) ((reg d .rdi).toNat * (reg d .rsi).toNat) ∧
      (∀ i < (reg d .rdi).toNat * (reg d .rsi).toNat, d'.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) = some 0) ∧
      (reg d' .rax).toNat % 16 = 0 ∧ Adds m.dmem d'.dmem (reg d' .rax) ((reg d .rdi).toNat * (reg d .rsi).toNat) ∧
      SameOutside m.dmem d'.dmem (fun q => InRange (reg d' .rax) ((reg d .rdi).toNat * (reg d .rsi).toNat) q ∨
        InRange base size q ∨ InRange (W fr m) (stack + fr) q) ∧
      SameOutside d.dmem d'.dmem (fun q => InRange (reg d' .rax) ((reg d .rdi).toNat * (reg d .rsi).toNat) q ∨
        InRange base size q ∨ InRange (W fr m) stack q) ∧ Saved d d' := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hlt, hF, hz, h16, hadd, hfr⟩ := hok h0
  obtain ⟨hW, hR⟩ := h.nat
  have hs0 := h.sp
  have w0 := h.wNw
  have g := h.frameG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at g
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf fun i hi hr => by
    revert hr
    range_omega
  have hwin : win d = W fr m := by
    unfold win
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hR, hW]
    have := h.sp
    omega
  refine ⟨h0, hlt, ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, hz, h16,
    ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hl q),
        (hl _).symm.trans hadd.3⟩, (hf.trans hfr).mono fun q hq => ?_, by rw [← hwin]; exact hfr,
    hsv⟩
  · rcases hm : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · rcases hq with hq | hq | hq | hq
    · exact .inr (.inr (h.inW hq))
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [hwin] at hq
      exact .inr (.inr (hq.mono (by omega)))

end

end X86.Pilot.MallocKit
