/-
  LeanVM.Guest.B1.Sig.Codeword

  A codeword's groups as its check walks them: the digit values a group's dispatch takes, each
  chain's hinted start, and sums of digits.
-/

module

public import LeanVM.Guest.B1.Sig.Shapes
public import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.Value.Tower
public import LeanVM.Guest.Value.Bits
import LeanVM.Parameters.Generator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A codeword's groups

leanXMSS's digest is 20 bytes, and a group is one byte: its four digits, most significant first
(`byteDigit`). A group's dispatch takes the arm of its byte, its selector's exponent (`logG`, the
unique exponent below the arm count). The guest folds the groups' digit sums into a product of
powers of `g` (`digit_product_iff`: the product is `g ^ 160` exactly when the digits sum to the
target) and the bytes into two cells, groups `0` to `15` at byte `g` of the first, groups `16` to
`19` at bytes `0` to `3` of the second (`digest_bytes`: the slot they make holds the digest's 20
bytes).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-! ## Exponents -/

open Classical in
/-- The exponent `k < bound` with `x = g^k` (`0` if none). -/
noncomputable def logG (x : E) (bound : Nat) : Nat :=
  ((List.range bound).find? fun k => decide (x = ofK (addressOfIndex k))).getD 0

theorem logG_eq {x : E} {k bound : Nat} (hk : k < bound) (hb : bound ≤ 2 ^ 64 - 1)
    (hx : x = ofK (addressOfIndex k)) : logG x bound = k := by
  classical
  unfold logG
  have hsome : ((List.range bound).find? fun k => decide (x = ofK (addressOfIndex k))).isSome := by
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hk, by simp [hx]⟩
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hk', Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hk'
  have hp := List.find?_some hk'
  simp only [decide_eq_true_eq] at hp
  rw [hx] at hp
  have hk' := List.mem_range.mp hmem
  exact (gpow_injOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (ofK_injective hp)).symm

theorem logG_lt (x : E) {bound : Nat} (hb : 0 < bound) : logG x bound < bound := by
  unfold logG
  generalize hf : List.find? _ (List.range bound) = o
  cases o with
  | none => simpa using hb
  | some k => simpa using List.mem_range.mp (List.mem_of_find?_eq_some hf)

/-! ## The groups of a codeword -/

/-! ## Sums of digits -/

theorem eOfNat192_add_shift {S k s : Nat} (hS : S < 2 ^ s) :
    eOfNat192 S + eOfNat192 (2 ^ s * k) = eOfNat192 (S + 2 ^ s * k) := by
  rw [← eOfNat192_xor, Nat.xor_comm, two_pow_mul_xor hS, add_comm]

/-! ## The digit sum in the exponent -/

/-- The product of `g` to the digit sums of `n` groups' bytes is `g` to their sum. -/
theorem prod_gen_pow (v : Nat → Nat) (n : Nat) :
    ∏ g ∈ Finset.range n, gen ^ digitSum4 (v g) = gen ^ ∑ g ∈ Finset.range n, digitSum4 (v g) :=
  Finset.prod_pow_eq_pow_sum _ _ _

/-- **The product of the groups' `g ^ digitSum` is `g ^ 160` exactly when the digit sum is `160`**
(`digit_product == GEN ** LX_TARGET_SUM`), for the `20` bytes `v g`. -/
theorem digit_product_iff (v : Nat → Nat) :
    ∏ g ∈ Finset.range 20, gen ^ digitSum4 (v g) = gen ^ 160 ↔
      ∑ g ∈ Finset.range 20, digitSum4 (v g) = 160 := by
  rw [prod_gen_pow]
  have hle : ∑ g ∈ Finset.range 20, digitSum4 (v g) ≤ 20 * 12 := by
    calc ∑ g ∈ Finset.range 20, digitSum4 (v g) ≤ ∑ _g ∈ Finset.range 20, 12 :=
          Finset.sum_le_sum fun g _ => digitSum4_le _
      _ = 20 * 12 := by simp
  constructor
  · exact fun h => gen_pow_inj (by omega) (by norm_num) h
  · exact fun h => by rw [h]

/-- **The running product**: from `1`, each group's step multiplies in `g ^ digitSum`, so after
`n` groups it is `g` to their sum (`digit_product` after `lx_group`). -/
theorem digit_product_fold (v : Nat → Nat) (P : Nat → E) (h0 : P 0 = 1)
    (hs : ∀ g, P (g + 1) = P g * gen ^ digitSum4 (v g)) (n : Nat) :
    P n = ∏ g ∈ Finset.range n, gen ^ digitSum4 (v g) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hs, ih, Finset.prod_range_succ]

/-! ## The digest's bytes in two cells -/

/-- The integer of bytes `v g < 256`, little endian, is below `256 ^ n`. -/
theorem sumPow_lt (v : Nat → Nat) {n : Nat} (hv : ∀ g < n, v g < 256) :
    ∑ g ∈ Finset.range n, v g * 2 ^ (8 * g) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 8 * (n + 1) = 8 * n + 8 by ring, pow_add]
    have h1 := ih fun g hg => hv g (by omega)
    have h2 := hv n (by omega)
    have h3 : v n ≤ 255 := by omega
    generalize 2 ^ (8 * n) = a at h1 ⊢
    have h4 : v n * a ≤ 255 * a := Nat.mul_le_mul_right a h3
    show _ < a * 256
    omega

/-- Byte `k` of the integer of bytes `v g`, `n` of them: `v k`, or zero past them. -/
theorem sumPow_byte (v : Nat → Nat) {n : Nat} (hv : ∀ g < n, v g < 256) (k : Nat) :
    (∑ g ∈ Finset.range n, v g * 2 ^ (8 * g)) / 256 ^ k % 256 = if k < n then v k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun g hg => hv g (by omega)
    have hlt := sumPow_lt v (n := n) fun g hg => hv g (by omega)
    have h2 : 2 ^ (8 * n) = 256 ^ n := by rw [pow_mul]; norm_num
    rw [h2] at hlt
    rw [Finset.sum_range_succ, h2]
    rcases Nat.lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at ih
      rw [ite_eq_left (show k < n + 1 by omega)]
      have e : 256 ^ n = 256 ^ k * 256 ^ (n - k) := by rw [← pow_add]; congr 1; omega
      have hp : 256 ∣ 256 ^ (n - k) := dvd_pow_self _ (by omega)
      obtain ⟨c, hc⟩ := hp
      rw [show v n * 256 ^ n = 256 ^ k * (256 * (v n * c)) by rw [e, hc]; ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih
    · subst h
      rw [ite_eq_right (show ¬ k < k by omega)] at ih
      rw [ite_eq_left (show k < k + 1 by omega), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (hv k (by omega))
    · rw [ite_eq_right (show ¬ k < n by omega)] at ih
      rw [ite_eq_right (show ¬ k < n + 1 by omega)]
      have h1 := hv n (by omega)
      have h3 : 256 ^ n * 256 ≤ 256 ^ k := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : v n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.div_eq_of_lt (by omega)]

/-- Cells' sums of placed bytes: `eOfNat192` adds them. -/
theorem sum_eOfNat192 (v : Nat → Nat) {n : Nat} (hv : ∀ g < n, v g < 256) :
    ∑ g ∈ Finset.range n, eOfNat192 (v g * 2 ^ (8 * g)) =
      eOfNat192 (∑ g ∈ Finset.range n, v g * 2 ^ (8 * g)) := by
  induction n with
  | zero => simp [eOfNat192_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih fun g hg => hv g (by omega),
      Nat.mul_comm (v n) (2 ^ (8 * n))]
    exact eOfNat192_add_shift (sumPow_lt v fun g hg => hv g (by omega))

/-- A cell holding a number: its sixteen bytes. -/
theorem cellBytes_eOfNat192_map (N : Nat) :
    LeanVM.Guest.Value.Keccak.cellBytes (eOfNat192 N) =
      (List.range 16).map fun k => UInt8.ofNat (N / 256 ^ k) := by
  simp only [LeanVM.Guest.Value.Keccak.cellBytes, K.toBytes, wordBytes_eq_map, eOfNat192,
    ofLimbs_limb0, ofLimbs_limb1]
  rw [show (16 : Nat) = 8 + 8 from rfl, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    rw [lane_ofBits, byteOf_ofNat' _ (List.mem_range.mp hk)]
  · refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    simp only [Function.comp]
    rw [lane_ofBits, byteOf_ofNat' _ hk, Nat.div_div_eq_div_mul, pow_add,
      show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, Nat.mul_comm]

/-- **The two cells' slot value**: the first `20` bytes of the cells holding numbers `N` and `M`. -/
theorem slotValue_eOfNat192 (N M : Nat) :
    slotValue (eOfNat192 N) (eOfNat192 M) =
      (List.range 20).map fun k =>
        UInt8.ofNat (if k < 16 then N / 256 ^ k else M / 256 ^ (k - 16)) := by
  have h : slotValue (eOfNat192 N) (eOfNat192 M) =
      (LeanVM.Guest.Value.Keccak.cellBytes (eOfNat192 N) ++
        LeanVM.Guest.Value.Keccak.cellBytes (eOfNat192 M)).take 20 := by
    simp [slotValue, placedBytes, keccakValueBytes, LeanVM.Guest.Value.Keccak.cellBytes]
  rw [h, cellBytes_eOfNat192_map, cellBytes_eOfNat192_map]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_take, List.getElem_append, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range]
  by_cases hk : k < 16
  · simp [hk]
  · simp [hk]

/-- **The digest's bytes from the two cells the groups assemble**: groups `0` to `15` at byte `g` of
the first cell, groups `16` to `19` at byte `g - 16` of the second (`encoded_lo`, `encoded_hi`),
each group's constant `v * 2 ^ (8 * (g % 16))` summed in the field: the slot they make holds the
bytes `v g`. -/
theorem digest_bytes {v : Nat → Nat} (hv : ∀ g < 20, v g < 256) {lo hi : E}
    (hlo : lo = ∑ g ∈ Finset.range 16, eOfNat192 (v g * 2 ^ (8 * (g % 16))))
    (hhi : hi = ∑ g ∈ Finset.range 4, eOfNat192 (v (16 + g) * 2 ^ (8 * ((16 + g) % 16)))) :
    slotValue lo hi = (List.range 20).map fun g => UInt8.ofNat (v g) := by
  have e0 : ∑ g ∈ Finset.range 16, eOfNat192 (v g * 2 ^ (8 * (g % 16))) =
      ∑ g ∈ Finset.range 16, eOfNat192 (v g * 2 ^ (8 * g)) :=
    Finset.sum_congr rfl fun g hg => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hg)]
  have e1 : ∑ g ∈ Finset.range 4, eOfNat192 (v (16 + g) * 2 ^ (8 * ((16 + g) % 16))) =
      ∑ g ∈ Finset.range 4, eOfNat192 ((fun g => v (16 + g)) g * 2 ^ (8 * g)) :=
    Finset.sum_congr rfl fun g hg => by
      rw [show (16 + g) % 16 = g by have := Finset.mem_range.mp hg; omega]
  rw [hlo, hhi, e0, e1, sum_eOfNat192 v (n := 16) (fun g hg => hv g (by omega)),
    sum_eOfNat192 (fun g => v (16 + g)) (n := 4) (fun g hg => hv _ (by omega)),
    slotValue_eOfNat192]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.mp hk
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  by_cases h : k < 16
  · simp only [h, ↓reduceIte]
    rw [sumPow_byte v (n := 16) (fun g hg => hv g (by omega))]
    simp only [h, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by have := hv k hk; omega)).symm
  · simp only [h, ↓reduceIte]
    rw [sumPow_byte (fun g => v (16 + g)) (n := 4) (fun g hg => hv _ (by omega))]
    simp only [show k - 16 < 4 by omega, ↓reduceIte, show 16 + (k - 16) = k by omega]
    exact (Nat.mod_eq_of_lt (by have := hv k hk; omega)).symm

/-- **The slot is the digest** when the bytes `v g` are the `20` bytes of `D`. -/
theorem digest_bytes_eq {v : Nat → Nat} {D : List UInt8} (hD : D.length = 20)
    (hv : ∀ g < 20, v g = (D.getD g 0).toNat) {lo hi : E}
    (hlo : lo = ∑ g ∈ Finset.range 16, eOfNat192 (v g * 2 ^ (8 * (g % 16))))
    (hhi : hi = ∑ g ∈ Finset.range 4, eOfNat192 (v (16 + g) * 2 ^ (8 * ((16 + g) % 16)))) :
    slotValue lo hi = D := by
  rw [digest_bytes (fun g hg => by rw [hv g hg]; exact UInt8.toNat_lt _) hlo hhi]
  apply List.ext_getElem (by simp [hD])
  intro k h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, hv k h1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  simp

end
end LeanVM.Guest.B1.Sig
