/-
  LeanVM.Guest.B1.Sig.SpIndex

  The hypertree index the windows spell: each layer's tree and leaf, and the cells the check pins
  to them.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import Statement.LeanSphincs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field

/-!
# The index

The windows' bytes `b_0`, `b_1`, `b_2` (the layers' leaves' low bytes) and the top window's byte
`h` spell the index `2^24 (h mod 4) + 2^16 b_2 + 2^8 b_1 + b_0` (`spIdxOf`): layer `0`'s tree is
`2^16 (h mod 4) + 2^8 b_2 + b_1` and its leaf `b_0`, layer `1`'s tree `2^8 (h mod 4) + b_2` and its
leaf `b_1`, layer `2`'s tree `0` and its leaf `2^8 (h mod 4) + b_2` (`spTree_spIdxOf`,
`spLeaf_spIdxOf`). The check's equations on the index's pieces (`spLayers`, `spTopArm`) make each
piece the number those bytes spell (`spHx_words`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Guest

@[expose] public section

/-- The index the bytes spell. -/
def spIdxOf (b0 b1 b2 h : ℕ) : ℕ := 2 ^ 24 * (h % 4) + 2 ^ 16 * b2 + 2 ^ 8 * b1 + b0

theorem spIdxOf_lt {b0 b1 b2 h : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    spIdxOf b0 b1 b2 h < 2 ^ Sphincs.indexBits := by
  unfold spIdxOf Sphincs.indexBits; have := Nat.mod_lt h (show 4 > 0 by norm_num); omega

/-- The index as `Sphincs.Index`. -/
def spIndexOf (b0 b1 b2 h : ℕ) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) : Sphincs.Index :=
  ⟨spIdxOf b0 b1 b2 h, spIdxOf_lt h0 h1 h2⟩

section
variable {b0 b1 b2 h : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
include h0 h1 h2

theorem spTree0 : (Sphincs.treeOfIndex 0 (spIndexOf b0 b1 b2 h h0 h1 h2)).val =
    2 ^ 16 * (h % 4) + 2 ^ 8 * b2 + b1 := by
  simp only [Sphincs.treeOfIndex, spIndexOf, spIdxOf, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.layerCount]
  norm_num [Sphincs.layerCount]; omega

theorem spLeaf0 : (Sphincs.leafOfIndex 0 (spIndexOf b0 b1 b2 h h0 h1 h2)).val = b0 := by
  simp only [Sphincs.leafOfIndex, spIndexOf, spIdxOf, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.layerCount]
  norm_num [Sphincs.layerCount]; omega

theorem spTree1 : (Sphincs.treeOfIndex 1 (spIndexOf b0 b1 b2 h h0 h1 h2)).val = 2 ^ 8 * (h % 4) + b2 := by
  simp only [Sphincs.treeOfIndex, spIndexOf, spIdxOf, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.layerCount]
  norm_num [Sphincs.layerCount]; omega

theorem spLeaf1 : (Sphincs.leafOfIndex 1 (spIndexOf b0 b1 b2 h h0 h1 h2)).val = b1 := by
  simp only [Sphincs.leafOfIndex, spIndexOf, spIdxOf, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.layerCount]
  norm_num [Sphincs.layerCount]; omega

theorem spTree2 : (Sphincs.treeOfIndex 2 (spIndexOf b0 b1 b2 h h0 h1 h2)).val = 0 := by
  simp only [Sphincs.treeOfIndex, spIndexOf, spIdxOf, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.layerCount]
  have := Nat.mod_lt h (show 4 > 0 by norm_num)
  norm_num [Sphincs.layerCount]; omega

theorem spLeaf2 : (Sphincs.leafOfIndex 2 (spIndexOf b0 b1 b2 h h0 h1 h2)).val = 2 ^ 8 * (h % 4) + b2 := by
  simp only [Sphincs.leafOfIndex, spIndexOf, spIdxOf, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.layerCount]
  have := Nat.mod_lt h (show 4 > 0 by norm_num)
  norm_num [Sphincs.layerCount]; omega

end

/-! ## The pieces as words -/

theorem word_mul_two_pow {a s : ℕ} (h : 2 ^ s * a < 2 ^ 64) :
    word a 0 * word (2 ^ s) 0 = word (2 ^ s * a) 0 := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, mul_comm, Value.ofBits_two_pow_mul h]
  rfl

theorem word_add_low {a b s : ℕ} (hb : b < 2 ^ s) :
    word (2 ^ s * a) 0 + word b 0 = word (2 ^ s * a + b) 0 := by
  rw [show word (2 ^ s * a) 0 = ofK (K.ofBits (2 ^ s * a)) from rfl, show word b 0 = ofK (K.ofBits b) from rfl,
    ← ofK_add, ← K.ofBits_xor, Value.two_pow_mul_xor hb]
  rfl

/-- **The index's pieces are the numbers the bytes spell**: from the check's equations on them
(`spLayers`, the top arm's pin) and the windows' bytes. -/
theorem spHx_words {hH3 hT1 hT0 hK1 hK0 e0 e1 e2 : E} {b0 b1 b2 h : ℕ} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (eb0 : e0 = word b0 0) (eb1 : e1 = word b1 0) (eb2 : e2 = word b2 0)
    (eH3 : hH3 = word (h % 4) 0) (eT1 : hT1 = hH3 * word 256 0 + e2) (eT0 : hT0 = hT1 * word 256 0 + e1)
    (eK1 : hK1 = hT1 * word (2 ^ 40) 0 + e1) (eK0 : hK0 = hT0 * word (2 ^ 40) 0 + e0) :
    hT1 = word (2 ^ 8 * (h % 4) + b2) 0 ∧ hT0 = word (2 ^ 16 * (h % 4) + 2 ^ 8 * b2 + b1) 0 ∧
      hK1 = word (2 ^ 40 * (2 ^ 8 * (h % 4) + b2) + b1) 0 ∧
      hK0 = word (2 ^ 40 * (2 ^ 16 * (h % 4) + 2 ^ 8 * b2 + b1) + b0) 0 := by
  have hh := Nat.mod_lt h (show 4 > 0 by norm_num)
  have w256 : word 256 0 = word (2 ^ 8) 0 := rfl
  have t1 : hT1 = word (2 ^ 8 * (h % 4) + b2) 0 := by
    rw [eT1, eH3, eb2, w256, word_mul_two_pow (by omega), word_add_low (by omega)]
  have t0 : hT0 = word (2 ^ 16 * (h % 4) + 2 ^ 8 * b2 + b1) 0 := by
    rw [eT0, t1, eb1, w256, word_mul_two_pow (by omega), word_add_low (by omega)]
    congr 1; ring
  refine ⟨t1, t0, ?_, ?_⟩
  · rw [eK1, t1, eb1, word_mul_two_pow (by omega), word_add_low (by omega)]
  · rw [eK0, t0, eb0, word_mul_two_pow (by omega), word_add_low (by omega)]

end
end LeanVM.Guest.B1.Sig
