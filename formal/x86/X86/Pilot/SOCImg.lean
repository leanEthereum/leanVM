module

public import X86.Pilot.SOCKit

/-!
# `stack_open::commit`: the loaded image through the call

The image's bytes are data memory (`DirsAt.mapped`), and the precondition keeps them apart from every other byte the
call writes, so every point whose writes stay in `Wr` still has the image loaded (`img_keep`).
-/

namespace X86.Pilot.SOCImg

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit

@[expose] public section

/-- The bytes directives fill are data memory. -/
theorem DirsAt.mapped [Labels] {d : DataMem} :
    ∀ {ds : List Directive} {a : Int64}, DirsAt d a ds →
      ∀ i < usizes ds, (d.get? (a.toBitVec + BitVec.ofNat 64 i)).isSome
  | [], _, _, i, hi => by simp [usizes] at hi
  | .label _ :: ds, a, h, i, hi => DirsAt.mapped (ds := ds) h i (by simpa [usizes, usize] using hi)
  | .byteArray arr :: ds, a, ⟨h1, h2⟩, i, hi => by
    simp only [usizes, List.map_cons, List.sum_cons, usize] at hi
    by_cases hlt : i < arr.size
    · rw [h1 i (by simpa using hlt)]; rfl
    · have := DirsAt.mapped h2 (i - arr.size) (by simp only [usizes]; omega)
      rwa [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
  | .word n e :: ds, a, ⟨h1, h2⟩, i, hi => by
    simp only [usizes, List.map_cons, List.sum_cons, usize] at hi
    by_cases hlt : i < n
    · rw [h1 i (by simpa [leBytesOf] using hlt)]; rfl
    · have := DirsAt.mapped h2 (i - n) (by simp only [usizes]; omega)
      rwa [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
  | .instr _ :: _, _, h, _, _ => h.elim

section
variable [XHostV] [AllocModel]

/-- **The image through writes in `Wr`.** -/
theorem img_keep {K : Nat} {m : MachineData} (hpre : Pre K m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Wr K m)) : X86.Code.ImageLoaded d := by
  refine Loaded.of_sameOutside hpre.img hf
    ((DataTree.All.and hpre.img hpre.imgSep).imp fun l ds a ⟨hd, hs⟩ i hi hw => ?_)
  rcases hw with h | h | h | h | h | h
  · exact hs i hi (.inr (.inr (.inl h)))
  · exact hs i hi (.inr (.inr (.inr (.inl h))))
  · refine hs i hi (.inl ?_)
    unfold InRange at h ⊢
    have := (geo hpre).2.2.1
    rw [this]
    omega
  · exact hs i hi (.inr (.inl h))
  · have := DirsAt.mapped hd i hi
    rw [h] at this
    exact absurd this (by decide)
  · exact hs i hi (.inr (.inr (.inr (.inr h))))

end

end

end X86.Pilot.SOCImg
