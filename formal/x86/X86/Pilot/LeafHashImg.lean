module

public import X86.Pilot.LeafHashKit

/-!
# `LeafHasher::hash`: the images

The images' block after `i` copies: image `j` holds its leaf's bytes `f j o` when `j < i` or `o` is in its zero
prefix, else zero (`ImgAt`). `img_step` is one `memcpy` of row `i` behind its zeros; `leafL_getD` the leaf's bytes.
-/

namespace X86.Pilot.LeafHash

open X86.Sym

@[expose] public section

theorem leafL_length {d : DataMem} {s r : BitVec 64} {i : Nat} (hrb : rbOf d s ≤ imOf d s) :
    (leafL d s r i).length = imOf d s := by
  simp only [leafL, List.length_append, List.length_replicate, bytesOf, List.length_map, List.length_range]
  omega

/-- A leaf's byte: zero in the prefix, then its row's. -/
theorem leafL_getD {d : DataMem} {s r : BitVec 64} {i o : Nat} (ho : o < imOf d s) :
    (leafL d s r i).getD o 0 = if o < imOf d s - rbOf d s then 0 else
      (d.get? (r + BitVec.ofNat 64 (rbOf d s * i) + BitVec.ofNat 64 (o - (imOf d s - rbOf d s)))).getD 0 := by
  unfold leafL
  rw [List.getD_eq_getElem?_getD]
  by_cases h : o < imOf d s - rbOf d s
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate]
    simp only [h, ↓reduceIte, Option.getD_some]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [h, ↓reduceIte, bytesOf, List.length_replicate, List.getElem?_map,
      List.getElem?_range (show o - (imOf d s - rbOf d s) < rbOf d s by omega), Option.map_some, Option.getD_some]

/-- The block at `p` after `i` copies: `n` images of `im` bytes, the last `rb` of each the row. -/
def ImgAt (d : DataMem) (p : BitVec 64) (im rb n i : Nat) (f : Nat → Nat → UInt8) : Prop :=
  ∀ j < n, ∀ o < im, d.get? (p + BitVec.ofNat 64 (im * j + o)) = some (if j < i ∨ o < im - rb then f j o else 0)

theorem img_addr {p : BitVec 64} {im rb i o : Nat} (_hrb : rb ≤ im) (ho : im - rb ≤ o) :
    p + BitVec.ofNat 64 (im * i + o) = p + BitVec.ofNat 64 (im - rb + im * i) + BitVec.ofNat 64 (o - (im - rb)) := by
  rw [← add_ofNat_add]
  congr 2
  omega

/-- **One copy**: row `i` behind image `i`'s zeros, every other byte of the block kept. -/
theorem img_step {d d' : DataMem} {p : BitVec 64} {im rb n i : Nat} {f : Nat → Nat → UInt8} {Z : BitVec 64 → Prop}
    (hnw : p.toNat + im * n ≤ 2 ^ 64) (hrb : rb ≤ im) (hi : i < n) (hI : ImgAt d p im rb n i f)
    (hf : SameOutside d d' (fun q => InRange (p + BitVec.ofNat 64 (im - rb + im * i)) rb q ∨ Z q))
    (hZ : ∀ x < im * n, ¬Z (p + BitVec.ofNat 64 x))
    (hcp : ∀ o < rb, d'.get? (p + BitVec.ofNat 64 (im - rb + im * i) + BitVec.ofNat 64 o) =
      some (f i (im - rb + o))) :
    ImgAt d' p im rb n (i + 1) f := by
  intro j hj o ho
  have hjn : im * (j + 1) ≤ im * n := Nat.mul_le_mul_left _ hj
  have hin : im * (i + 1) ≤ im * n := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at hjn hin
  by_cases h : j = i ∧ im - rb ≤ o
  · obtain ⟨rfl, h2⟩ := h
    rw [img_addr hrb h2, hcp _ (by omega)]
    simp only [Nat.lt_succ_self, true_or, ↓reduceIte]
    congr 2
    omega
  · have hx : im * j + o < im * n := by omega
    rw [hf _ fun hq => ?_, hI j hj o ho]
    · have e : (j < i + 1 ∨ o < im - rb) ↔ (j < i ∨ o < im - rb) := by omega
      simp only [e]
    rcases hq with hq | hq
    · unfold InRange at hq
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hq
      rcases Nat.lt_or_ge j i with hji | hji
      · have : im * (j + 1) ≤ im * i := Nat.mul_le_mul_left _ hji
        rw [Nat.mul_succ] at this
        omega
      · rcases Nat.lt_or_ge i j with hij | hij
        · have : im * (i + 1) ≤ im * j := Nat.mul_le_mul_left _ hij
          rw [Nat.mul_succ] at this
          omega
        · have : j = i := by omega
          subst this
          omega
    · exact hZ _ hx hq

end

end X86.Pilot.LeafHash
