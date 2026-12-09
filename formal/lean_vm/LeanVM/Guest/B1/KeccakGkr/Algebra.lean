/-
  LeanVM.Guest.B1.KeccakGkr.Algebra

  The identities behind the guest's factored Keccak weights: the equality weights of the local
  point split into slice and lane, the first claim's weight as a product, and a layer's batched
  weights as a lane table times a slice table.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
import LeanVM.ToMathlib.Finset
public import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Guest.Value.Tower
import LeanVM.Protocol.Keccak.Bits
import VCVio.EvalDist.ProbabilityNotation

/-!
# The weights' algebra

With the bit position `j = 64·lane + z` and the local point `loc = a ++ b` (`a` the six slice
coordinates, `b` the five lane coordinates):

* `eqAt_lz`: `eq(loc, 64l + z) = eq(a, z) · eq(b, l)`;
* `sum_eqAt_pow`: `Σ_z eq(a, z)·x^z = Π_t (1 + a_t (1 + x^(2^t)))`;
* `firstWeight_eq`: the first claim's weight at `loc` (`dot (eq.take 1600) (firstWeights words)`) is
  `low · ((Σ_l eq(b, l)·words_l) · (1 + a₄(1 + g^16))(1 + a₅(1 + g^32)) + Σ_{i < 9} eq(b, ⌊i/4⌋)·eq((a₄, a₅), i % 4)·words_{25 + i})`,
  `low = Π_{t < 4} (1 + a_t (1 + g^(2^t)))`;
* `batch_factor`: a layer's batched weights are `lanesOut ⊗ eqKernel a`, so the next
  claim's weights are `laterWeights (lanesOut loc β) (eqKernel a)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- `eq(a ++ b, 64l + z) = eq(a, z)·eq(b, l)` for six slice coordinates. -/
theorem eqAt_lz (a b : List E) (ha : a.length = 6) {z : ℕ} (hz : z < 64) (l : ℕ) :
    eqAt (a ++ b) (64 * l + z) = eqAt a z * eqAt b l := by
  have h1 : eqAt a (64 * l + z) = eqAt a z := by
    rw [eqAt_mod a (64 * l + z), eqAt_mod a z, ha]
    congr 1
    norm_num
  have h2 : (64 * l + z) / 2 ^ 6 = l := by norm_num; omega
  rw [eqAt_append, ha, h1, h2]

/-- **The power sum of the equality weights**: `Σ_{z < 2^n} eq(a, z)·x^z = Π_t (1 + a_t(1 + x^(2^t)))`. -/
theorem sum_eqAt_pow : ∀ (a : List E) (x : E),
    ∑ z ∈ range (2 ^ a.length), eqAt a z * x ^ z =
      ((List.range a.length).map fun t ↦ 1 + a.getD t 0 * (1 + x ^ 2 ^ t)).prod
  | [], x => by simp [eqAt]
  | r :: a, x => by
    rw [List.length_cons, sum_cube_succ]
    have h : ∀ w ∈ range (2 ^ a.length), eqAt (r :: a) (2 * w) * x ^ (2 * w) +
        eqAt (r :: a) (2 * w + 1) * x ^ (2 * w + 1) = (1 + r * (1 + x)) * (eqAt a w * (x ^ 2) ^ w) := by
      intro w _
      rw [eqAt_cons, eqAt_cons]
      have e1 : 2 * w % 2 = 0 := by omega
      have e2 : (2 * w + 1) % 2 = 1 := by omega
      have e3 : 2 * w / 2 = w := by omega
      have e4 : (2 * w + 1) / 2 = w := by omega
      simp only [e1, e2, e3, e4, zero_ne_one, ite_false, ite_true]
      rw [← pow_mul, pow_succ]
      ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_eqAt_pow a (x ^ 2)]
    simp only [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one]
    have hf : (fun t ↦ 1 + a.getD t 0 * (1 + (x ^ 2) ^ 2 ^ t)) =
        (fun t ↦ 1 + a.getD t 0 * (1 + x ^ 2 ^ t.succ)) := by
      funext t; rw [← pow_mul, pow_succ, mul_comm (2 ^ t) 2]
    rw [hf]

theorem firstWeights_length (words : List E) : (firstWeights words).length = keccakBits := by
  simp [firstWeights]

theorem firstWeights_getD (words : List E) {j : ℕ} (hj : j < 1600) :
    (firstWeights words).getD j 0 = words.getD (j / 64) 0 * gen ^ (j % 64) +
      if j < 144 then words.getD (25 + j / 16) 0 * gen ^ (j % 16) else 0 := by
  rw [firstWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some, show 16 * keccakPieces = 144 from rfl]
  rw [gen_pow_eq_eOfNat (Nat.mod_lt _ (by norm_num)),
    gen_pow_eq_eOfNat (lt_trans (Nat.mod_lt j (by norm_num : 16 > 0)) (by norm_num))]

/-- The equality weights of eleven coordinates, entry `j < 1600`. -/
theorem eqKernel11_getD (loc : List E) (hl : loc.length = 11) {j : ℕ} (hj : j < 1600) :
    (eqKernel loc).getD j 0 = eqAt (loc.take 6) (j % 64) * eqAt (loc.drop 6) (j / 64) := by
  rw [eqKernel_getD, hl, ite_eq_left (by omega)]
  conv_lhs => rw [← List.take_append_drop 6 loc, show j = 64 * (j / 64) + j % 64 by omega]
  exact eqAt_lz _ _ (by simp [hl]) (by omega) _

/-- `Π_{t < n} (1 + a_t (1 + g^(2^t)))` over the first `n` coordinates of `loc`. -/
def lowProd (loc : List E) (n : ℕ) : E :=
  ((List.range n).map fun t ↦ 1 + loc.getD t 0 * (1 + gen ^ 2 ^ t)).prod

/-- **The first claim's weight** at the local point `loc = a ++ b`: the lanes' part times the top two
slice coordinates' factors, plus the pieces' part, times the low four coordinates' product. -/
theorem firstWeight_eq (loc words : List E) (hl : loc.length = 11) :
    dot ((eqKernel loc).take keccakBits) (firstWeights words) =
      lowProd loc 4 * ((∑ l ∈ range 25, eqAt (loc.drop 6) l * words.getD l 0) *
          ((1 + loc.getD 4 0 * (1 + gen ^ 16)) * (1 + loc.getD 5 0 * (1 + gen ^ 32))) +
        ∑ i ∈ range 9, eqAt (loc.drop 6) (i / 4) * eqAt [loc.getD 4 0, loc.getD 5 0] (i % 4) *
          words.getD (25 + i) 0) := by
  have hw : (firstWeights words).length = keccakBits := firstWeights_length words
  rw [show keccakBits = (firstWeights words).length from hw.symm,
    dot_eqKernel loc _ (by rw [hw, hl]; decide), hw, show keccakBits = 1600 from rfl,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [firstWeights_getD words (Finset.mem_range.1 hj), mul_add],
    Finset.sum_add_distrib]
  have h6 : (loc.take 6).length = 6 := by simp [hl]
  have h4 : (loc.take 4).length = 4 := by simp [hl]
  have hsplit : loc = loc.take 4 ++ [loc.getD 4 0, loc.getD 5 0] ++ loc.drop 6 := by
    match loc, hl with
    | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl
  -- the equality weight of `64 l + 16 m + z`
  have heq : ∀ l m z, m < 4 → z < 16 → eqAt loc (64 * l + (16 * m + z)) =
      eqAt (loc.take 4) z * eqAt [loc.getD 4 0, loc.getD 5 0] m * eqAt (loc.drop 6) l := by
    intro l m z hm hz
    conv_lhs => rw [hsplit]
    rw [eqAt_append, eqAt_append, h4, List.length_append, h4, List.length_cons, List.length_cons,
      List.length_nil, eqAt_mod (loc.take 4), h4, eqAt_mod [loc.getD 4 0, loc.getD 5 0]]
    simp only [List.length_cons, List.length_nil]
    rw [show (64 * l + (16 * m + z)) % 2 ^ 4 = z by omega,
      show (64 * l + (16 * m + z)) / 2 ^ 4 % 2 ^ 2 = m by omega,
      show (64 * l + (16 * m + z)) / 2 ^ (4 + (0 + 1 + 1)) = l by omega]
  have hlow : ∑ z ∈ range 16, eqAt (loc.take 4) z * gen ^ z = lowProd loc 4 := by
    have := sum_eqAt_pow (loc.take 4) gen
    rw [h4] at this
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, this, lowProd]
    refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
    simp [List.getD_eq_getElem?_getD, List.mem_range.1 ht]
  have hlow6 : lowProd loc 6 = lowProd loc 4 *
      ((1 + loc.getD 4 0 * (1 + gen ^ 16)) * (1 + loc.getD 5 0 * (1 + gen ^ 32))) := by
    simp only [lowProd, List.range_succ, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num [mul_assoc]
  -- the lanes' part
  have hA : ∑ j ∈ range 1600, eqAt loc j * (words.getD (j / 64) 0 * gen ^ (j % 64)) =
      (∑ l ∈ range 25, eqAt (loc.drop 6) l * words.getD l 0) * lowProd loc 6 := by
    have := sum_eqAt_pow (loc.take 6) gen
    rw [h6] at this
    have h6' : lowProd loc 6 = ∑ z ∈ range 64, eqAt (loc.take 6) z * gen ^ z := by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, this, lowProd]
      refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
      simp [List.getD_eq_getElem?_getD, List.mem_range.1 ht]
    rw [h6', show 1600 = 25 * 64 from rfl, Finset.sum_range_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    have e : eqAt loc (64 * l + z) = eqAt (loc.take 6) z * eqAt (loc.drop 6) l := by
      conv_lhs => rw [← List.take_append_drop 6 loc]
      exact eqAt_lz _ _ h6 hz' _
    rw [e, show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
    ring
  -- the pieces' part
  have hB : ∑ j ∈ range 1600, eqAt loc j *
      (if j < 144 then words.getD (25 + j / 16) 0 * gen ^ (j % 16) else 0) =
      lowProd loc 4 * ∑ i ∈ range 9, eqAt (loc.drop 6) (i / 4) *
        eqAt [loc.getD 4 0, loc.getD 5 0] (i % 4) * words.getD (25 + i) 0 := by
    rw [show 1600 = 144 + 1456 from rfl, Finset.sum_range_add]
    have h0 : ∑ x ∈ range 1456, eqAt loc (144 + x) * (if 144 + x < 144 then
        words.getD (25 + (144 + x) / 16) 0 * gen ^ ((144 + x) % 16) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [ite_eq_right (by omega), mul_zero]
    rw [h0, add_zero, show 144 = 9 * 16 from rfl, Finset.sum_range_mul, ← hlow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [ite_eq_left (by omega), show (16 * i + z) / 16 = i by omega,
      show (16 * i + z) % 16 = z by omega,
      show 16 * i + z = 64 * (i / 4) + (16 * (i % 4) + z) by omega,
      heq _ _ _ (Nat.mod_lt _ (by norm_num)) hz']
    ring
  rw [hA, hB, hlow6]
  ring

/-- The lane table a layer writes: `eq(b, l) + β(eq(b, l + 4) + β eq(b, l + 3))`, the
column moved within the row. -/
def lanesOut (loc : List E) (beta : E) : List E :=
  (List.range 25).map fun l ↦ eqAt (loc.drop 6) l + beta * (eqAt (loc.drop 6)
    ((l % 5 + 4) % 5 + 5 * (l / 5)) + beta * eqAt (loc.drop 6) ((l % 5 + 3) % 5 + 5 * (l / 5)))

/-- **A layer's batched weights factor**: lane table times slice table. -/
theorem batch_factor (loc : List E) (hl : loc.length = 11) (beta : E) :
    ((List.range keccakBits).map fun j ↦ (eqKernel loc).getD j 0 + beta *
      ((eqKernel loc).getD (keccakAlong j 4) 0 + beta * (eqKernel loc).getD (keccakAlong j 3) 0)) =
      (List.range keccakBits).map fun j ↦
        (lanesOut loc beta).getD (j / 64) 0 * (eqKernel (loc.take 6)).getD (j % 64) 0 := by
  apply List.map_congr_left
  intro j hj
  have hj' : j < 1600 := List.mem_range.1 hj
  rw [eqKernel11_getD loc hl hj', eqKernel11_getD loc hl (keccakAlong_lt 4 hj'),
    eqKernel11_getD loc hl (keccakAlong_lt 3 hj'), keccakAlong_def, keccakAlong_def,
    eqKernel_getD, ite_eq_left (by simp [hl]; omega)]
  rw [lanesOut, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  have e1 : (64 * ((j / 64 % 5 + 4) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  have e2 : (64 * ((j / 64 % 5 + 4) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + 4) % 5 + 5 * (j / 64 / 5) := by omega
  have e3 : (64 * ((j / 64 % 5 + 3) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  have e4 : (64 * ((j / 64 % 5 + 3) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + 3) % 5 + 5 * (j / 64 / 5) := by omega
  rw [e1, e2, e3, e4]
  ring

end
end LeanVM.Guest.B1.VerifySub
