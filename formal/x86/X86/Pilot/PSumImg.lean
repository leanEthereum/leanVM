module

public import X86.Pilot.PSumNewKit
public import X86.Pilot.SOCImg

/-!
# `sumcheck::product_sumcheck`: the loaded image through the call

Every item of the image is the one `find` returns for its label (`image_find`: a search tree, decided), so
`ImgApart` (stated over `find`) keeps every item's bytes apart from the ranges (`imgAll`), and the image stays loaded
at every state whose bytes outside `Wr` are the entry's (`img_at`).
-/

namespace X86.Pilot.PSumImg

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PSumDefs X86.Pilot.PSumKeep
open X86.Pilot.ADCallees (InAny ImgByte ImgApart)

@[expose] public section

/-- A search tree: keys strictly between the bounds, each node's key its label's. -/
def bst : DataTree → Option Nat → Option Nat → Bool
  | .leaf, _, _ => true
  | .node l k lab _ _ _ r, lo, hi =>
    lo.all (· < k) && hi.all (k < ·) && (k == labelKey lab) && bst l lo (some k) && bst r (some k) hi

/-- **In a search tree, `findKey` finds every item.** -/
theorem bst_find : ∀ {t : DataTree} {lo hi : Option Nat}, bst t lo hi = true →
    t.All fun l ds a => lo.all (· < labelKey l) ∧ hi.all (labelKey l < ·) ∧ t.findKey (labelKey l) l = some (ds, a)
  | .leaf, _, _, _ => trivial
  | .node L k lab ds a al R, lo, hi, h => by
    simp only [bst, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    subst h3
    have iL := bst_find h4
    have iR := bst_find h5
    have lt : ∀ {o : Option Nat} {x y : Nat}, o.all (· < x) = true → x < y → o.all (· < y) = true := by
      intro o x y h hxy
      cases o with
      | none => rfl
      | some z => simp only [Option.all_some, decide_eq_true_eq] at h ⊢; omega
    have gt : ∀ {o : Option Nat} {x y : Nat}, o.all (x < ·) = true → y < x → o.all (y < ·) = true := by
      intro o x y h hxy
      cases o with
      | none => rfl
      | some z => simp only [Option.all_some, decide_eq_true_eq] at h ⊢; omega
    refine ⟨iL.imp fun l ds' a' hb => ?_, ⟨h1, h2, by unfold DataTree.findKey; simp⟩,
      iR.imp fun l ds' a' hb => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hb
      simp only [Option.all_some, decide_eq_true_eq] at b2
      refine ⟨b1, gt h2 b2, ?_⟩
      unfold DataTree.findKey
      simp only [show ¬labelKey l = labelKey lab from by omega, b2, ↓reduceIte]
      exact b3
    · obtain ⟨b1, b2, b3⟩ := hb
      simp only [Option.all_some, decide_eq_true_eq] at b1
      refine ⟨lt h1 b1, b2, ?_⟩
      unfold DataTree.findKey
      simp only [show ¬labelKey l = labelKey lab from by omega, show ¬labelKey l < labelKey lab from by omega,
        ↓reduceIte]
      exact b3

theorem image_bst : bst X86.Code.image none none = true := by decide +kernel

theorem image_find : X86.Code.image.All fun l ds a => X86.Code.image.find l = some (ds, a) :=
  (bst_find image_bst).imp fun _ _ _ h => h.2.2

theorem inRange_off (a : BitVec 64) {i n : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

section
variable [XHostV]

/-- **`ImgApart` item by item.** -/
theorem imgAll {R : List (BitVec 64 × Nat)} (h : ImgApart R) :
    X86.Code.image.All fun l ds _ => ∀ i < usizes ds, ¬InAny R ((Labels.label l).toBitVec + BitVec.ofNat 64 i) :=
  image_find.imp fun l ds a hf _ hi hin => h _ ⟨l, ds, a, hf, inRange_off _ hi⟩ hin

variable [AllocModel]

/-- **The image loaded** at every state whose bytes outside `Wr` are the entry's. -/
theorem img_at {m : MachineData} (hpre : Pre m) {d : MachineData} (hf : SameOutside m.dmem d.dmem (Wr m)) :
    X86.Code.ImageLoaded d := by
  refine Loaded.of_sameOutside hpre.img hf
    ((DataTree.All.and hpre.img (imgAll hpre.imgSep)).imp fun l ds a ⟨hd, hs⟩ i hi hw => ?_)
  rcases hw with h | h | h
  · exact hs i hi (inAny_append.mpr (.inl h))
  · exact hs i hi (inAny_append.mpr (.inr h))
  · have := SOCImg.DirsAt.mapped hd i hi
    rw [h] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.PSumImg
