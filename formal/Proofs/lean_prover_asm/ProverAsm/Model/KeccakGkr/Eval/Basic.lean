module

public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Model.KeccakGkr.Layer.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Binary polynomials at the layer point

A number is a binary polynomial, bit `t` the coefficient of `x^t`, and the Keccak layer's model
evaluates it at the point `s` (`Layer.polyAt n p s`, the bits below `n`). This module proves the
evaluation a ring map on what the layer uses:

- `polyAt_xor`: a sum of polynomials (`xor`) is the sum of their values;
- `polyAt_clmul`: the statement's carry-less product `clmul 24` of two polynomials of degree
  below `24` is the product of their values;
- `polyAt_embedMask`, `polyAt_kappaBits`: a mask's embedding is the sum of the instance weights
  `keccakInstanceWeights s` of its instances, and `κ`'s is the sum of all sixteen;
- `polyEval_gPack`: the polynomial of `G`'s coefficients of a pack (`gPack`), at `s`, is the sum
  over the positions of the weight times χ's product at `s`.

The proofs read `polyAt` as a finite sum (`polyAt_eq_sum`) and use `E`'s characteristic two
(`x + x = 0`) for `xor`.
-/

namespace ProverAsm.Model.KeccakGkr.Eval

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (polyAt getD_ofFn_lt sumRange_eq)

@[expose] public section

/-! ## Loops as sums -/

/-- A loop adding `f t` for the `t < n` that pass `c` is the sum. -/
theorem foldl_range_ite (n : Nat) (c : Nat → Bool) (f : Nat → E) (x : E) :
    (List.range n).foldl (fun acc t ↦ if c t then acc + f t else acc) x =
      x + ∑ t ∈ Finset.range n, if c t then f t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    split <;> simp [add_assoc]

/-- **`polyAt` is a sum**: `Σ_{t < n, bit t of p} s^t`. -/
theorem polyAt_eq_sum (n p : Nat) (s : E) :
    polyAt n p s = ∑ t ∈ Finset.range n, if p.testBit t then s ^ t else 0 := by
  rw [polyAt, foldl_range_ite, zero_add]

/-- In characteristic two, a sum of two conditional terms is the term of their `xor`. -/
private theorem ite_xor (a b : Bool) (x : E) :
    (if (a ^^ b) = true then x else 0) = (if a = true then x else 0) + (if b = true then x else 0) := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

/-! ## Sums, shifts and bounds -/

/-- **A sum of polynomials** (`xor`) at `s` is the sum of their values. -/
theorem polyAt_xor (n a b : Nat) (s : E) : polyAt n (a ^^^ b) s = polyAt n a s + polyAt n b s := by
  simp only [polyAt_eq_sum, Nat.testBit_xor, ite_xor, Finset.sum_add_distrib]

theorem polyAt_zero_poly (n : Nat) (s : E) : polyAt n 0 s = 0 := by
  simp [polyAt_eq_sum]

/-- Bits from `n` up of a number below `2^n` add nothing. -/
theorem polyAt_of_lt {n p : Nat} (hp : p < 2 ^ n) (d : Nat) (s : E) :
    polyAt (n + d) p s = polyAt n p s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, polyAt_eq_sum, Finset.sum_range_succ, ← polyAt_eq_sum, ih,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide)
        (by omega)))]
    simp

/-- The constant term and the rest: `p = (p mod 2) + x·(p / 2)`. -/
theorem polyAt_succ (n p : Nat) (s : E) :
    polyAt (n + 1) p s = (if p % 2 = 1 then 1 else 0) + s * polyAt n (p / 2) s := by
  rw [polyAt_eq_sum, polyAt_eq_sum, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp [Nat.testBit_zero]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.testBit_succ]
    split <;> simp [pow_succ, mul_comm]

/-- A shift by one is a product by `x`. -/
theorem polyAt_shiftLeft_one (n p : Nat) (s : E) :
    polyAt (n + 1) (p <<< 1) s = s * polyAt n p s := by
  rw [polyAt_succ, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
  simp

/-- A shift by `k` is a product by `x^k`. -/
theorem polyAt_shiftLeft (n k p : Nat) (s : E) :
    polyAt (n + k) (p <<< k) s = s ^ k * polyAt n p s := by
  induction k generalizing n with
  | zero => rw [Nat.shiftLeft_zero, pow_zero, one_mul, Nat.add_zero]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, show p <<< (k + 1) = (p <<< k) <<< 1 by
      rw [Nat.shiftLeft_add], polyAt_shiftLeft_one, ih, pow_succ', mul_assoc]

/-- **Words side by side**: `a` below `2^k` in the low bits and `b` above, at `s`, is
`a + x^k·b`. -/
theorem polyAt_or_shiftLeft {k : Nat} (n : Nat) {a : Nat} (ha : a < 2 ^ k) (b : Nat) (s : E) :
    polyAt (k + n) (a ||| b <<< k) s = polyAt k a s + s ^ k * polyAt n b s := by
  have hdis : a ||| b <<< k = a ^^^ b <<< k := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases ht : k ≤ t
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) ht))]
      simp
    · simp [ht]
  rw [hdis, polyAt_xor, polyAt_of_lt ha, Nat.add_comm k n, polyAt_shiftLeft]

/-- A word cut to its low `n` bits is the same polynomial over `n` bits. -/
theorem polyAt_mod_two_pow (n p : Nat) (s : E) : polyAt n (p % 2 ^ n) s = polyAt n p s := by
  simp only [polyAt_eq_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp ht), Bool.true_and]

/-- The carry-less product of `a < 2^k` by `b < 2^m`, `m ≥ 1`, has degree below `k + m - 1`. -/
theorem clmul_lt (k : Nat) {m : Nat} (hm : 1 ≤ m) {a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ m) :
    clmul k a b < 2 ^ (k + m - 1) := by
  induction k generalizing a with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    have h1 : clmul k (a / 2) b < 2 ^ (k + m - 1) := ih (by rw [Nat.pow_succ] at ha; omega)
    have h2 : clmul k (a / 2) b <<< 1 < 2 ^ (k + 1 + m - 1) := by
      rw [Nat.shiftLeft_eq, Nat.pow_one, show k + 1 + m - 1 = (k + m - 1) + 1 by omega,
        Nat.pow_succ]
      omega
    have h3 : (if a % 2 = 1 then b else 0) < 2 ^ (k + 1 + m - 1) := by
      have : 2 ^ m ≤ 2 ^ (k + 1 + m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      split <;> omega
    rw [clmul]
    exact Nat.xor_lt_two_pow h3 h2

/-- The carry-less product at `s`, evaluated over `k + m` bits. -/
theorem polyAt_clmul_gen (k m : Nat) (a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ m) (s : E) :
    polyAt (k + m) (clmul k a b) s = polyAt k a s * polyAt m b s := by
  induction k generalizing a with
  | zero =>
    rw [clmul, polyAt_zero_poly, show a = 0 by simpa using ha, polyAt_zero_poly, zero_mul]
  | succ k ih =>
    rw [clmul, polyAt_xor, show k + 1 + m = (k + m) + 1 by omega, polyAt_shiftLeft_one,
      ih (a / 2) (by rw [Nat.pow_succ] at ha; omega), polyAt_succ k a]
    have hb' : polyAt (k + m + 1) b s = polyAt m b s := by
      rw [show k + m + 1 = m + (k + 1) by omega, polyAt_of_lt hb]
    by_cases h : a % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [hb']
      ring
    · simp only [h, ↓reduceIte]
      rw [polyAt_zero_poly]
      ring

/-- **The carry-less product of two polynomials of degree below `24`** at `s` is the product of
their values. -/
theorem polyAt_clmul {a b : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (s : E) :
    polyAt 47 (clmul 24 a b) s = polyAt 24 a s * polyAt 24 b s := by
  rw [← polyAt_clmul_gen 24 24 a b ha hb s, show 24 + 24 = 47 + 1 from rfl,
    polyAt_of_lt (clmul_lt 24 (by decide) ha hb) 1]

/-! ## Embeddings -/

/-- A loop `xor`ing `e t` for the `t` that pass `c`, at `s`. -/
theorem polyAt_foldl_xor (n N : Nat) (c : Nat → Bool) (e : Nat → Nat) (x : Nat) (s : E) :
    polyAt N ((List.range n).foldl (fun acc t ↦ if c t then acc ^^^ e t else acc) x) s =
      polyAt N x s + ∑ t ∈ Finset.range n, if c t then polyAt N (e t) s else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    split
    · rw [polyAt_xor, ih, add_assoc]
    · rw [ih, add_zero]

/-- The powers `1, s, …, s^(n - 1)`. -/
theorem getD_powers (s : E) {n b : Nat} (hb : b < n) : (powers s n).getD b 0 = s ^ b := by
  have key : ∀ (n b : Nat) (acc : E), b < n → (powersFrom acc s n).getD b 0 = acc * s ^ b := by
    intro n
    induction n with
    | zero => intro b acc hb; omega
    | succ n ih =>
      intro b acc hb
      cases b with
      | zero => simp [powersFrom]
      | succ b =>
        rw [powersFrom, List.getD_cons_succ, ih b _ (by omega), pow_succ', mul_assoc]
  rw [powers, key n b 1 hb, one_mul]

/-- The sum of the terms a filter keeps is a loop over the list. -/
theorem foldl_filterMap (l : List Nat) (c : Nat → Bool) (f : Nat → E) (x : E) :
    (l.filterMap fun b ↦ if c b then some (f b) else none).foldl (· + ·) x =
      l.foldl (fun acc b ↦ if c b then acc + f b else acc) x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    by_cases h : c b <;> simp [h, ih]

/-- **Instance `i`'s weight is its embedding at `s`.** -/
theorem getD_keccakInstanceWeights (s : E) {i : Nat} (hi : i < 16) :
    (keccakInstanceWeights s).getD i 0 = polyAt 24 (rmfeEmbed.getD i 0) s := by
  have hlen : rmfeEmbed.length = 16 := rfl
  rw [keccakInstanceWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.map_some, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi),
    Option.getD_some, sumE, foldl_filterMap, show embedBits = 24 from rfl, foldl_range_ite,
    zero_add, polyAt_eq_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [getD_powers s (Finset.mem_range.mp ht)]

/-- `embedByte off b` at `s`: the weights of the instances `off + t` at the set bits `t` of `b`. -/
theorem polyAt_embedByte (s : E) (off b : Nat) :
    polyAt 24 (embedByte off b) s =
      ∑ t ∈ Finset.range 8, if b.testBit t then polyAt 24 (rmfeEmbed.getD (off + t) 0) s else 0 := by
  rw [embedByte, polyAt_foldl_xor, polyAt_zero_poly, zero_add]

/-- **A mask's embedding at `s`** is the sum of the weights of its instances. -/
theorem polyAt_embedMask (m : Nat) (s : E) :
    polyAt 24 (embedMask m) s =
      ∑ i ∈ (Finset.range 16).filter (fun i ↦ m.testBit i), (keccakInstanceWeights s).getD i 0 := by
  have hlo : embedLow.getD (m % 256) 0 = embedByte 0 (m % 256) := by
    rw [embedLow, getD_ofFn_lt _ (Nat.mod_lt _ (by decide))]
  have hhi : embedHigh.getD (m / 256 % 256) 0 = embedByte 8 (m / 256 % 256) := by
    rw [embedHigh, getD_ofFn_lt _ (Nat.mod_lt _ (by decide))]
  have h16 : Finset.range 16 = Finset.range (8 + 8) := rfl
  rw [embedMask, polyAt_xor, hlo, hhi, polyAt_embedByte, polyAt_embedByte, Finset.sum_filter,
    h16, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht : t < 8 := Finset.mem_range.mp ht
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true ht,
      Bool.true_and, Nat.zero_add, getD_keccakInstanceWeights s (by omega)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht : t < 8 := Finset.mem_range.mp ht
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true ht,
      Bool.true_and, Nat.testBit_div_two_pow, getD_keccakInstanceWeights s (by omega),
      Nat.add_comm t 8]

/-- A sum of a list is the sum of its entries. -/
theorem sumE_eq_sum (l : List E) : sumE l = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  have key : ∀ (l : List E) (x : E), l.foldl (· + ·) x = x + ∑ i ∈ Finset.range l.length, l.getD i 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro x
      rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
      simp only [List.getD_cons_succ]
      rw [add_assoc, add_comm a]
  rw [sumE, key, zero_add]

/-- **`κ = emb(1, …, 1)` at `s`** is the sum of the instance weights. -/
theorem polyAt_kappaBits (s : E) : polyAt 24 kappaBits s = sumE (keccakInstanceWeights s) := by
  have hall : ∀ i ∈ Finset.range 16, (0xFFFF : Nat).testBit i = true := by
    intro i hi
    have : ∀ i : Fin 16, (0xFFFF : Nat).testBit i.val = true := by decide
    exact this ⟨i, Finset.mem_range.mp hi⟩
  rw [kappaBits, polyAt_embedMask, Finset.filter_true_of_mem hall, sumE_eq_sum,
    keccakInstanceWeights, List.length_map]
  rfl

/-! ## `G`'s coefficients -/

/-- A polynomial's value is the sum of its coefficients times the powers. -/
theorem polyEval_eq_sum (l : List E) (x : E) :
    polyEval l x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i := by
  induction l with
  | nil => simp [polyEval]
  | cons c l ih =>
    rw [show polyEval (c :: l) x = polyEval l x * x + c from rfl, ih, List.length_cons,
      Finset.sum_range_succ', Finset.sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero, mul_one, mul_assoc]

/-- The bits `f 0, …, f (n - 1)` packed: bit `t` is `f t`, and the number is below `2^n`. -/
theorem testBit_packBits (f : Nat → Bool) (n t : Nat) :
    (packBits f n).testBit t = (decide (t < n) && f t) := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits, Nat.testBit_or, ih]
    by_cases htn : t = n
    · subst htn
      split <;> simp [*, Nat.one_shiftLeft]
    · have : (if f n = true then 1 <<< n else 0).testBit t = false := by
        split
        · simp [Nat.one_shiftLeft, Ne.symm htn]
        · simp
      rw [this, Bool.or_false]
      by_cases h : t < n
      · simp [h, show t < n + 1 by omega]
      · simp [h, show ¬ t < n + 1 by omega]

theorem packBits_lt (f : Nat → Bool) (n : Nat) : packBits f n < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits]
    refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    split
    · rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact Nat.two_pow_pos _

/-- An entry of a byte table: the sum of the values at the byte's set bits. -/
theorem getD_byteSums (v : Nat → E) {b : Nat} (hb : b < 256) :
    (byteSums v).getD b 0 = ∑ t ∈ Finset.range 8, if b.testBit t then v t else 0 := by
  rw [byteSums, getD_ofFn_lt _ hb, foldl_range_ite, zero_add]

/-- Eight blocks of eight. -/
theorem sum_range_eight (n : Nat) (F : Nat → E) :
    ∑ q ∈ Finset.range n, ∑ t ∈ Finset.range 8, F (8 * q + t) = ∑ j ∈ Finset.range (8 * n), F j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by omega, Finset.sum_range_add]

/-- Coefficient `c < 47` of a pack's share of `G`: the weights of the positions whose χ product has
bit `c`. -/
theorem getD_gPack (w : Array E) (S : Array Nat) {c : Nat} (hc : c < 47) :
    (gPack (weightTabs w) S).getD c 0 =
      ∑ j ∈ Finset.range 1600, if (chiProduct (S.getD j 0) (S.getD (keccakAlong j 1) 0)
        (S.getD (keccakAlong j 2) 0)).testBit c then w.getD j 0 else 0 := by
  rw [gPack, getD_ofFn_lt _ hc]
  simp only
  rw [sumRange_eq, show 1600 = 8 * 200 from rfl, ← sum_range_eight]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq : q < 200 := Finset.mem_range.mp hq
  rw [weightTabs, getD_ofFn_lt _ hq]
  simp only
  rw [getD_byteSums _ (packBits_lt _ 8)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht : t < 8 := Finset.mem_range.mp ht
  rw [testBit_packBits, decide_eq_true ht, Bool.true_and,
    getD_ofFn_lt _ (show 8 * q + t < 1600 by omega)]

/-- **`G`'s coefficients of a pack at `s`**: the sum over the positions of the weight times χ's
product at `s`. -/
theorem polyEval_gPack (w : Array E) (S : Array Nat) (s : E) :
    polyEval (List.ofFn fun c : Fin 47 ↦ (gPack (weightTabs w) S).getD c 0) s =
      ∑ j ∈ Finset.range 1600, w.getD j 0 * polyAt 47 (chiProduct (S.getD j 0)
        (S.getD (keccakAlong j 1) 0) (S.getD (keccakAlong j 2) 0)) s := by
  rw [polyEval_eq_sum, List.length_ofFn]
  have hcoef : ∀ c ∈ Finset.range 47,
      (List.ofFn fun c : Fin 47 ↦ (gPack (weightTabs w) S).getD c 0).getD c 0 * s ^ c =
        ∑ j ∈ Finset.range 1600, w.getD j 0 * (if (chiProduct (S.getD j 0)
          (S.getD (keccakAlong j 1) 0) (S.getD (keccakAlong j 2) 0)).testBit c then s ^ c else 0) := by
    intro c hc
    have hc : c < 47 := Finset.mem_range.mp hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc, Option.getD_some,
      getD_gPack w S hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split <;> simp
  rw [Finset.sum_congr rfl hcoef, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, polyAt_eq_sum]

end

end ProverAsm.Model.KeccakGkr.Eval
