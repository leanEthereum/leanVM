/-
  LeanVM.Guest.B1.LeanPcs.ByteFns

  B1 for `lean_pcs_lane`, `lean_pcs_reverse` and `lean_pcs_element`: a word of a leanPCS claim, tied to its bytes.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ByteNat
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.CoreData
public import LeanVM.Core.Find
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits

/-!
# `lean_pcs_lane`, `lean_pcs_reverse`, `lean_pcs_element`

Each (`LeanVM/Guest/Program/`) hints the eight bytes of a word of `K` in the exponent, range
checks each below `256`, reads its word in the window table, and asserts the hinted word equal to
what the bytes rebuild. On a memory image and the window table, a hinted byte with its range check
and its read is a number below `256` and its word (`byteWin_iff`, eight at a time `limbWin_iff`),
so each function's relation is its meaning, both ways:

* **`lean_pcs_lane_holds`**: `x` is in `K` and the function returns its pieces (`lanePieces`);
* **`lean_pcs_reverse_holds`**: `x` is in `K` and the function returns it with its bytes reversed
  (`reverseK`);
* **`lean_pcs_element_holds`**: the function returns the four pieces of `x`'s `24` big-endian bytes
  (`elementPieces`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## A hinted byte -/

/-- `g^255`, the bound of a range check below `256`. -/
theorem word_bound256 : word 9223372036854810629 0 = ofK (addressOfIndex 255) := by decide +kernel

/-- **A hinted byte** (`byte_value`): a word range checked below `256` and read in the window table
is `g^b` for a number `b < 256`, and what is read is `b`'s word. -/
theorem byteWin_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (Q : E → Prop) :
    (∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d, LoadHolds rd (tabs * x) 0 d ∧ Q d) ↔
      ∃ b, b < 256 ∧ Q (word b 0) := by
  obtain ⟨κ, h8, h32, L, rfl⟩ := hr
  have hK : 256 ≤ 2 ^ κ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h8)
  have hw : ∀ b < 256, LoadHolds L.read (tabs * ofK (addressOfIndex b)) 0 (word b 0) :=
    fun b hb ↦ by
      rw [← gen_pow_eq_ofK, loadHolds_mul_gen_pow, word_eOfNat]
      exact ht b (lt_of_lt_of_le hb (by decide))
  constructor
  · rintro ⟨x, y, t1, h1, hk, t2, h2, d, hd, hq⟩
    obtain ⟨b, hb, rfl⟩ := (rangeCheck_iff h32 L x (K := 256) (by norm_num) hK).mp
      ⟨y, t1, t2, h1, word_bound256 ▸ hk, h2⟩
    rw [loadHolds_unique hd (hw b hb)] at hq
    exact ⟨b, hb, hq⟩
  · rintro ⟨b, hb, hq⟩
    obtain ⟨y, t1, t2, h1, hk, h2⟩ := (rangeCheck_iff h32 L (ofK (addressOfIndex b)) (K := 256)
      (by norm_num) hK).mpr ⟨b, hb, rfl⟩
    exact ⟨_, y, t1, h1, word_bound256.trans hk, t2, h2, _, hw b hb, hq⟩

/-- **Eight hinted bytes in a row**, a limb's. -/
theorem limbWin_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (Q : E → E → E → E → E → E → E → E → Prop) :
    (∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d0, LoadHolds rd (tabs * x) 0 d0 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d1, LoadHolds rd (tabs * x) 0 d1 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d2, LoadHolds rd (tabs * x) 0 d2 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d3, LoadHolds rd (tabs * x) 0 d3 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d4, LoadHolds rd (tabs * x) 0 d4 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d5, LoadHolds rd (tabs * x) 0 d5 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d6, LoadHolds rd (tabs * x) 0 d6 ∧
    ∃ x y t1, LoadHolds rd x 0 t1 ∧ word 9223372036854810629 0 = x * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d7, LoadHolds rd (tabs * x) 0 d7 ∧
        Q d0 d1 d2 d3 d4 d5 d6 d7) ↔
      ∃ b0, b0 < 256 ∧ ∃ b1, b1 < 256 ∧ ∃ b2, b2 < 256 ∧ ∃ b3, b3 < 256 ∧ ∃ b4, b4 < 256 ∧
        ∃ b5, b5 < 256 ∧ ∃ b6, b6 < 256 ∧ ∃ b7, b7 < 256 ∧
          Q (word b0 0) (word b1 0) (word b2 0) (word b3 0) (word b4 0) (word b5 0) (word b6 0)
            (word b7 0) := by
  simp only [byteWin_iff hr ht]

/-! ## The guest's sums -/

section Sums

variable {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}

/-- Eight bytes summed highest first, as `lean_pcs_reverse` and `lean_pcs_limb` rebuild a word. -/
theorem horner8 (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256)
    (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    ((((((word b7 0 * word 256 0 + word b6 0) * word 256 0 + word b5 0) * word 256 0 +
      word b4 0) * word 256 0 + word b3 0) * word 256 0 + word b2 0) * word 256 0 +
        word b1 0) * word 256 0 + word b0 0 = word (leNat [b0, b1, b2, b3, b4, b5, b6, b7]) 0 := by
  simp (disch := omega) only [word_shl_add 8 (c := 256) (by norm_num)]
  refine congrArg (word · 0) ?_
  simp only [leNat]
  omega

/-- Six bytes summed highest first, `lean_pcs_limb`'s head. -/
theorem horner6 (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256)
    (h5 : b5 < 256) :
    ((((word b5 0 * word 256 0 + word b4 0) * word 256 0 + word b3 0) * word 256 0 +
      word b2 0) * word 256 0 + word b1 0) * word 256 0 + word b0 0 =
        word (leNat [b0, b1, b2, b3, b4, b5]) 0 := by
  simp (disch := omega) only [word_shl_add 8 (c := 256) (by norm_num)]
  refine congrArg (word · 0) ?_
  simp only [leNat]
  omega

/-- Two bytes summed highest first, `lean_pcs_limb`'s tail. -/
theorem horner2 (h0 : b0 < 256) (h1 : b1 < 256) :
    word b1 0 * word 256 0 + word b0 0 = word (leNat [b0, b1]) 0 := by
  rw [word_shl_add 8 (by norm_num) h0 (by omega)]
  refine congrArg (word · 0) ?_
  simp only [leNat]
  omega

/-- A head of six bytes above two zero bytes, the piece `P` of an element. -/
theorem piece_head (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) :
    word (leNat [b0, b1, b2, b3, b4, b5]) 0 * word 65536 0 =
      word (leNat [0, 0, b0, b1, b2, b3, b4, b5]) 0 := by
  rw [word_shl 16 (by norm_num) (by simp only [leNat]; omega)]
  refine congrArg (word · 0) ?_
  simp only [leNat]
  omega

/-- A tail of two bytes below a head of six, the pieces `Q` and `R` of an element. -/
theorem piece_join {t0 t1 : ℕ} (g0 : t0 < 256) (g1 : t1 < 256) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) :
    word (leNat [t0, t1]) 0 + word (leNat [b0, b1, b2, b3, b4, b5]) 0 * word 65536 0 =
      word (leNat [t0, t1, b0, b1, b2, b3, b4, b5]) 0 := by
  rw [word_add_shl 16 (by norm_num) (by simp only [leNat]; omega) (by simp only [leNat]; omega)]
  refine congrArg (word · 0) ?_
  simp only [leNat]
  omega

/-- A tail of two bytes above a head of six, the word `lean_pcs_reverse` returns. -/
theorem tail_join {t0 t1 : ℕ} (g0 : t0 < 256) (g1 : t1 < 256) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) :
    word (leNat [t0, t1]) 0 * word 281474976710656 0 + word (leNat [b0, b1, b2, b3, b4, b5]) 0 =
      word (leNat [b0, b1, b2, b3, b4, b5, t0, t1]) 0 := by
  rw [word_shl_add 48 (by norm_num) (by simp only [leNat]; omega) (by simp only [leNat]; omega)]
  refine congrArg (word · 0) ?_
  simp only [leNat]
  omega

end Sums

/-! ## `lean_pcs_lane` -/

/-- **`lean_pcs_lane(tabs, x)`**: `x` is in `K`, and the function returns its pieces. -/
def MeaningLeanPcsLane : List E → List E → Prop
  | [_, x], rets => IsInK x ∧ rets = lanePieces (kToNat (x.limb 0))
  | _, _ => False

/-- **`lean_pcs_lane`'s core IR is its meaning**, on a memory image and the window table. -/
theorem lean_pcs_lane_holds {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (x : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, x] rets ↔ MeaningLeanPcsLane [tabs, x] rets := by
  rw [rel_iff_fnSem (find% «lean_pcs_lane»)]
  vc []
  rw [limbWin_iff hr ht, MeaningLeanPcsLane]
  constructor
  · rintro ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, hx, rfl⟩
    simp (disch := omega) only [word_add_shl 8 (c := 256) (by norm_num),
      word_add_shl 16 (c := 65536) (by norm_num), word_add_shl 24 (c := 16777216) (by norm_num),
      word_add_shl 48 (c := 281474976710656) (by norm_num)] at hx ⊢
    obtain rfl := (e_add_eq_zero_iff.mp hx).symm
    refine ⟨isInK_word _, ?_⟩
    rw [kToNat_word (by omega), lanePieces]
    simp only [List.cons.injEq, and_true, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (congr 1; omega)
  · rintro ⟨hk, rfl⟩
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, -, hn⟩ :=
      exists_digits8 (kToNat_lt (x.limb 0))
    simp only [leNat] at hn
    refine ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, ?_⟩
    simp (disch := omega) only [word_add_shl 8 (c := 256) (by norm_num),
      word_add_shl 16 (c := 65536) (by norm_num), word_add_shl 24 (c := 16777216) (by norm_num),
      word_add_shl 48 (c := 281474976710656) (by norm_num)]
    rw [e_add_eq_zero_iff, lanePieces]
    conv_lhs => rw [word_kToNat hk]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; omega)

/-! ## `lean_pcs_reverse` -/

/-- **`lean_pcs_reverse(tabs, x)`**: `x` is in `K`, and the function returns it with its eight bytes
reversed. -/
def MeaningLeanPcsReverse : List E → List E → Prop
  | [_, x], rets => IsInK x ∧ rets = [ofK (reverseK (x.limb 0))]
  | _, _ => False

/-- The word of a number with its bytes reversed. -/
theorem reverseK_word {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256)
    (h7 : b7 < 256) :
    ofK (reverseK ((word (leNat [b0, b1, b2, b3, b4, b5, b6, b7]) 0).limb 0)) =
      word (leNat [b7, b6, b5, b4, b3, b2, b1, b0]) 0 := by
  have hlt : leNat [b0, b1, b2, b3, b4, b5, b6, b7] < 2 ^ 64 :=
    lt_of_lt_of_eq (leNat_lt (bs := [b0, b1, b2, b3, b4, b5, b6, b7])
      (by simp [h0, h1, h2, h3, h4, h5, h6, h7])) (by norm_num)
  rw [reverseK_eq, kToNat_word hlt, digits8_leNat h0 h1 h2 h3 h4 h5 h6 h7]
  rfl

/-- **`lean_pcs_reverse`'s core IR is its meaning**, on a memory image and the window table. -/
theorem lean_pcs_reverse_holds {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (x : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_reverse» [tabs, x] rets ↔
      MeaningLeanPcsReverse [tabs, x] rets := by
  rw [rel_iff_fnSem (find% «lean_pcs_reverse»)]
  vc []
  rw [limbWin_iff hr ht, MeaningLeanPcsReverse]
  constructor
  · rintro ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, hx, rfl⟩
    rw [horner8 h0 h1 h2 h3 h4 h5 h6 h7] at hx
    obtain rfl := (e_add_eq_zero_iff.mp hx).symm
    rw [horner2 h1 h0, horner6 h7 h6 h5 h4 h3 h2, tail_join h1 h0 h7 h6 h5 h4 h3 h2,
      reverseK_word h0 h1 h2 h3 h4 h5 h6 h7]
    exact ⟨isInK_word _, rfl⟩
  · rintro ⟨hk, rfl⟩
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, -, hn⟩ :=
      exists_digits8 (kToNat_lt (x.limb 0))
    refine ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, ?_⟩
    rw [horner8 h0 h1 h2 h3 h4 h5 h6 h7, horner2 h1 h0, horner6 h7 h6 h5 h4 h3 h2,
      tail_join h1 h0 h7 h6 h5 h4 h3 h2, e_add_eq_zero_iff, ← hn, ← word_kToNat hk]
    refine ⟨rfl, ?_⟩
    conv_rhs => rw [word_kToNat hk, hn]
    rw [reverseK_word h0 h1 h2 h3 h4 h5 h6 h7]

/-! ## `lean_pcs_element` -/

/-- **What `lean_pcs_element`'s sums ask** of the bytes of three limbs, lowest first: `x` has the limbs
they rebuild, and the returned words are its pieces. -/
theorem element_sums {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : ℕ}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256) (ha4 : a4 < 256)
    (ha5 : a5 < 256) (ha6 : a6 < 256) (ha7 : a7 < 256) (hb0 : b0 < 256) (hb1 : b1 < 256)
    (hb2 : b2 < 256) (hb3 : b3 < 256) (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256)
    (hb7 : b7 < 256) (hc0 : c0 < 256) (hc1 : c1 < 256) (hc2 : c2 < 256) (hc3 : c3 < 256)
    (hc4 : c4 < 256) (hc5 : c5 < 256) (hc6 : c6 < 256) (hc7 : c7 < 256) (x : E) (rets : List E) :
    (((((((word a7 0 * word 256 0 + word a6 0) * word 256 0 + word a5 0) * word 256 0 +
        word a4 0) * word 256 0 + word a3 0) * word 256 0 + word a2 0) * word 256 0 +
          word a1 0) * word 256 0 + word a0 0 +
        word 0 1 * (((((((word b7 0 * word 256 0 + word b6 0) * word 256 0 + word b5 0) *
          word 256 0 + word b4 0) * word 256 0 + word b3 0) * word 256 0 + word b2 0) *
            word 256 0 + word b1 0) * word 256 0 + word b0 0) +
        word 0 0 1 * (((((((word c7 0 * word 256 0 + word c6 0) * word 256 0 + word c5 0) *
          word 256 0 + word c4 0) * word 256 0 + word c3 0) * word 256 0 + word c2 0) *
            word 256 0 + word c1 0) * word 256 0 + word c0 0) + x = 0 ∧
      [(((((word c2 0 * word 256 0 + word c3 0) * word 256 0 + word c4 0) * word 256 0 +
          word c5 0) * word 256 0 + word c6 0) * word 256 0 + word c7 0) * word 65536 0,
        word c0 0 * word 256 0 + word c1 0 +
          (((((word b2 0 * word 256 0 + word b3 0) * word 256 0 + word b4 0) * word 256 0 +
            word b5 0) * word 256 0 + word b6 0) * word 256 0 + word b7 0) * word 65536 0,
        word b0 0 * word 256 0 + word b1 0 +
          (((((word a2 0 * word 256 0 + word a3 0) * word 256 0 + word a4 0) * word 256 0 +
            word a5 0) * word 256 0 + word a6 0) * word 256 0 + word a7 0) * word 65536 0,
        word a0 0 * word 256 0 + word a1 0] = rets) ↔
      x = word (leNat [a0, a1, a2, a3, a4, a5, a6, a7]) (leNat [b0, b1, b2, b3, b4, b5, b6, b7])
          (leNat [c0, c1, c2, c3, c4, c5, c6, c7]) ∧ rets = elementPieces x := by
  rw [horner8 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7, horner8 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7,
    horner8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7, word_limbs, e_add_eq_zero_iff,
    horner6 hc7 hc6 hc5 hc4 hc3 hc2, horner6 hb7 hb6 hb5 hb4 hb3 hb2,
    horner6 ha7 ha6 ha5 ha4 ha3 ha2, horner2 hc1 hc0, horner2 hb1 hb0, horner2 ha1 ha0,
    piece_head hc7 hc6 hc5 hc4 hc3 hc2, piece_join hc1 hc0 hb7 hb6 hb5 hb4 hb3 hb2,
    piece_join hb1 hb0 ha7 ha6 ha5 ha4 ha3 ha2]
  have hp := elementPieces_ofDigits (forall_mem8 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7)
    (forall_mem8 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7) (forall_mem8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7)
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, hp.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, hp.symm⟩

/-- **`lean_pcs_element`'s core IR**, on a memory image and the window table: it returns the four
pieces of `x`'s bytes. -/
theorem lean_pcs_element_holds {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (x : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_element» [tabs, x] rets ↔ rets = elementPieces x := by
  rw [rel_iff_fnSem (find% «lean_pcs_element»)]
  vc []
  constructor
  · intro h
    obtain ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, a4, ha4, a5, ha5, a6, ha6, a7, ha7, h1⟩ :=
      (limbWin_iff hr ht _).mp h
    obtain ⟨b0, hb0, b1, hb1, b2, hb2, b3, hb3, b4, hb4, b5, hb5, b6, hb6, b7, hb7, h2⟩ :=
      (limbWin_iff hr ht _).mp h1
    obtain ⟨c0, hc0, c1, hc1, c2, hc2, c3, hc3, c4, hc4, c5, hc5, c6, hc6, c7, hc7, h3⟩ :=
      (limbWin_iff hr ht _).mp h2
    exact ((element_sums ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hc0 hc1
      hc2 hc3 hc4 hc5 hc6 hc7 x rets).mp h3).2
  · intro h
    have hx := word_limbs_kToNat x
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, -, hA⟩ :=
      exists_digits8 (kToNat_lt (x.limb 0))
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, -, hB⟩ :=
      exists_digits8 (kToNat_lt (x.limb 1))
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, -, hC⟩ :=
      exists_digits8 (kToNat_lt (x.limb 2))
    rw [hA, hB, hC] at hx
    exact (limbWin_iff hr ht _).mpr ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, a4, ha4, a5, ha5, a6, ha6,
      a7, ha7, (limbWin_iff hr ht _).mpr ⟨b0, hb0, b1, hb1, b2, hb2, b3, hb3, b4, hb4, b5, hb5, b6,
      hb6, b7, hb7, (limbWin_iff hr ht _).mpr ⟨c0, hc0, c1, hc1, c2, hc2, c3, hc3, c4, hc4, c5, hc5,
      c6, hc6, c7, hc7, (element_sums ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6
      hb7 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 x rets).mpr ⟨hx, h⟩⟩⟩⟩

end
end LeanVM.Guest.B1.LeanPcs
