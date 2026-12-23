module

public import NativeVm.Field.Scalar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise

/-!
# The product by one scalar

`Scaled.fill r` tabulates the products by `r` (`field.rs`'s `Scaled`), and `Scaled.mul` reads one
entry per six bits of the other operand's limbs: it is the product by `r` (`Scaled.mul_fill`).
The argument is `F2`-linearity. A window's table holds `p·n` at every six-bit `n`, each bit
doubling it (`windowStep_fold`); table `j` of a limb starts from `r·x^(6j)` (`limbStep_fold`), and
the limb-`1` and limb-`2` tables from `r·y` and `r·y²`; a limb is the sum of its windows times
`x^(6j)` (`ofLane_windows`, from `ofBits_windows` on words). `eqKernelScaled` is then `eqKernel`
(`eqKernelScaled_eq`).

On words, `x·u` is `u` moved up a bit while it fits (`g_mul_ofBits`, `gpow_mul_ofBits`).
-/

@[expose] public section

open LeanVM.Parameters NativeVm.Model

namespace NativeVm.Field

/-- A lane is the word of its value. -/
theorem ofLane_eq_ofBits (c : UInt64) : K.ofLane c = K.ofBits c.toNat := by
  apply K.ext
  simp [K.toBitVec, K.ofBits]

/-- `x·u` for a word `u` below `2^63`: the word moved up a bit. -/
theorem g_mul_ofBits {u : Nat} (hu : u < 2 ^ 63) : g * K.ofBits u = K.ofBits (2 * u) := by
  have hu' : u < 2 ^ 64 := by omega
  have e : K.ofBits u = K.ofLane u.toUInt64 := by
    rw [ofLane_eq_ofBits, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hu']
  rw [e, ← ofLane_mulX, ofLane_eq_ofBits]
  congr 1
  have h63 : u.toUInt64 >>> 63 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hu']
    norm_num
    omega
  rw [mulX, h63]
  simp only [UInt64.sub_zero, UInt64.zero_and, UInt64.xor_zero, UInt64.toNat_shiftLeft]
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hu']
  norm_num [Nat.shiftLeft_eq]
  omega

/-- `x^k·v` for a word `v` with `2^k·v` below `2^64`: the word moved up `k` bits. -/
theorem gpow_mul_ofBits : ∀ (k : Nat) {v : Nat}, 2 ^ k * v < 2 ^ 64 →
    g ^ k * K.ofBits v = K.ofBits (2 ^ k * v)
  | 0, v, _ => by rw [pow_zero, one_mul, pow_zero, one_mul]
  | k + 1, v, hv => by
    have hk : 2 ^ k * v < 2 ^ 63 := by
      have : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by ring
      omega
    rw [pow_succ', mul_assoc, gpow_mul_ofBits k (by omega), g_mul_ofBits hk, ← mul_assoc,
      ← pow_succ']

/-- `x^k` is the word `2^k`. -/
theorem ofBits_two_pow (k : Nat) (hk : k < 64) : K.ofBits (2 ^ k) = g ^ k := by
  have := gpow_mul_ofBits k (v := 1) (by rw [mul_one]; exact Nat.pow_lt_pow_right (by norm_num) hk)
  rw [K.ofBits_one, mul_one, mul_one] at this
  exact this.symm

/-- Bits below `2^s` and bits from `2^s` on are disjoint: their sum is their exclusive or. -/
theorem ofBits_add_two_pow_mul {s a b : Nat} (ha : a < 2 ^ s) :
    K.ofBits (a + 2 ^ s * b) = K.ofBits a + K.ofBits (2 ^ s * b) := by
  rw [← K.ofBits_xor]
  congr 1
  rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt ha b]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hj : s ≤ j
  · have : a.testBit j = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by norm_num) hj))
    simp [this]
  · simp [show ¬ (j ≥ s) by omega]

/-- A word is the sum of its six-bit windows, window `j` times `x^(6j)`. -/
theorem ofBits_windows : ∀ (k c : Nat), c < 2 ^ 64 →
    K.ofBits c = ∑ j ∈ Finset.range k, g ^ (6 * j) * K.ofBits (c / 2 ^ (6 * j) % 64) +
      g ^ (6 * k) * K.ofBits (c / 2 ^ (6 * k))
  | 0, c, _ => by simp
  | k + 1, c, hc => by
    rw [ofBits_windows k c hc, Finset.sum_range_succ, add_assoc]
    congr 1
    have hdiv : c / 2 ^ (6 * k) = c / 2 ^ (6 * k) % 64 + 2 ^ 6 * (c / 2 ^ (6 * (k + 1))) := by
      rw [show 6 * (k + 1) = 6 * k + 6 by ring, pow_add, ← Nat.div_div_eq_div_mul]
      omega
    have hlt : 2 ^ 6 * (c / 2 ^ (6 * (k + 1))) < 2 ^ 64 := by
      have : c / 2 ^ (6 * (k + 1)) ≤ c / 2 ^ 6 :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      have : 2 ^ 6 * (c / 2 ^ 6) ≤ c := Nat.mul_div_le c _
      omega
    conv_lhs => rw [hdiv, ofBits_add_two_pow_mul (by omega), mul_add,
      ← gpow_mul_ofBits 6 hlt, ← mul_assoc, ← pow_add]
    rw [show 6 * k + 6 = 6 * (k + 1) by ring]

end NativeVm.Field

namespace NativeVm.Model

open NativeVm.Field NativeVm.Equiv.EW

namespace Scaled

/-! ## The tables -/

private theorem getD_append_left {α : Type} {xs ys : Array α} {i : Nat} (h : i < xs.size) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left h]

private theorem getD_append_right {α : Type} {xs ys : Array α} {i : Nat} (h : xs.size ≤ i) (d : α) :
    (xs ++ ys).getD i d = ys.getD (i - xs.size) d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_right h]

private theorem getD_push_lt {α : Type} {xs : Array α} {x : α} {i : Nat} (h : i < xs.size) (d : α) :
    (xs.push x).getD i d = xs.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]

private theorem getD_push_size {α : Type} {xs : Array α} {x : α} (d : α) :
    (xs.push x).getD xs.size d = x := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]

/-- One bit of `window`: the table doubled, its new half `power` further; the power times `x`. -/
def windowStep (acc : Array EW × EW) : Array EW × EW :=
  (acc.1 ++ acc.1.map (· + acc.2), acc.2.timesX)

theorem window_eq (p : EW) :
    window p = (List.range scaledWindow).foldl (fun acc _ ↦ windowStep acc) (#[0], p) := rfl

/-- After `k` bits, a window's table holds `p·n` at every `n < 2^k`, and the power is `p·x^k`. -/
theorem windowStep_fold (p : EW) (k : Nat) (hk : k < 64) :
    let acc := (List.range k).foldl (fun acc _ ↦ windowStep acc) (#[0], p)
    acc.1.size = 2 ^ k ∧ acc.2.toE = p.toE * ofK (g ^ k) ∧
      ∀ n < 2 ^ k, (acc.1.getD n 0).toE = p.toE * ofK (K.ofBits n) := by
  induction k with
  | zero =>
    refine ⟨rfl, by simp, fun n hn ↦ ?_⟩
    obtain rfl : n = 0 := by simpa using hn
    show (0 : EW).toE = _
    rw [toE_zero, K.ofBits_zero, ofK_zero, mul_zero]
  | succ k ih =>
    obtain ⟨hs, hp, ht⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun acc _ ↦ windowStep acc) (#[0], p) = acc at hs hp ht
    refine ⟨by simp [windowStep, hs, pow_succ]; ring,
      by rw [windowStep, toE_timesX, hp, pow_succ, ofK_mul]; ring, fun n hn ↦ ?_⟩
    simp only [windowStep]
    by_cases hlo : n < 2 ^ k
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega),
        ← Array.getD_eq_getD_getElem?, ht n hlo]
    · have hm : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hn; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega), hs,
        Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some,
        Option.getD_some, toE_add, Array.getElem_eq_getD 0, ht _ hm, hp,
        ← mul_add, ← ofK_add, ← ofBits_two_pow k (by omega), add_comm,
        ← K.ofBits_two_pow_add hm]
      congr 3
      omega

/-- A window from `q`: the table holds `q·n` at every `n < 64`, and the next power is `q·x^6`. -/
theorem window_spec (q : EW) :
    (window q).1.size = 64 ∧ (window q).2.toE = q.toE * ofK (g ^ 6) ∧
      ∀ n < 64, ((window q).1.getD n 0).toE = q.toE * ofK (K.ofBits n) :=
  windowStep_fold q 6 (by norm_num)

/-- One window of `limb`: its table pushed, the power moved to the next window's. -/
def limbStep (acc : Array (Array EW) × EW) : Array (Array EW) × EW :=
  (acc.1.push (window acc.2).1, (window acc.2).2)

theorem limb_eq (p : EW) :
    limb p = ((List.range scaledWindows).foldl (fun acc _ ↦ limbStep acc) (#[], p)).1 := rfl

/-- After `k` windows, table `i` holds `p·x^(6i)·n` at every `n < 64`, and the power is
`p·x^(6k)`. -/
theorem limbStep_fold (p : EW) (k : Nat) :
    let acc := (List.range k).foldl (fun acc _ ↦ limbStep acc) (#[], p)
    acc.1.size = k ∧ acc.2.toE = p.toE * ofK (g ^ (6 * k)) ∧
      ∀ i < k, ∀ n < 64, ((acc.1.getD i #[]).getD n 0).toE =
        p.toE * ofK (g ^ (6 * i) * K.ofBits n) := by
  induction k with
  | zero => exact ⟨rfl, by simp, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨hs, hp, ht⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun acc _ ↦ limbStep acc) (#[], p) = acc at hs hp ht
    obtain ⟨-, hwp, hwt⟩ := window_spec acc.2
    refine ⟨by simp [limbStep, hs],
      by rw [limbStep, hwp, hp, mul_assoc, ← ofK_mul, ← pow_add]; ring_nf,
      fun i hi n hn ↦ ?_⟩
    simp only [limbStep]
    by_cases hlo : i < k
    · rw [getD_push_lt (by omega), ht i hlo n hn]
    · have hik : i = acc.1.size := by omega
      rw [hik, getD_push_size, hwt n hn, hp, hs, mul_assoc, ← ofK_mul]

/-- A limb's tables: table `j` holds `p·x^(6j)·n` at every `n < 64`. -/
theorem limb_spec (p : EW) :
    (limb p).size = scaledWindows ∧ ∀ j < scaledWindows, ∀ n < 64,
      (((limb p).getD j #[]).getD n 0).toE = p.toE * ofK (g ^ (6 * j) * K.ofBits n) := by
  obtain ⟨hs, -, ht⟩ := limbStep_fold p scaledWindows
  exact ⟨hs, ht⟩

/-- A limb's window `j` is its bits `6j` to `6j + 5`. -/
theorem windowOf_eq (c : UInt64) {j : Nat} (hj : j < scaledWindows) :
    windowOf c j = c.toNat / 2 ^ (6 * j) % 64 := by
  have h6 : 6 * j < 64 := by unfold scaledWindows at hj; omega
  simp only [windowOf, scaledWindow, UInt64.toNat_mod, UInt64.toNat_shiftRight, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : 6 * j < 2 ^ 64), Nat.mod_eq_of_lt h6]
  rfl

theorem windowOf_lt (c : UInt64) (j : Nat) : windowOf c j < 64 := by
  simp only [windowOf, UInt64.toNat_mod]
  exact Nat.mod_lt _ (by native_decide)

/-- The sum of the three limbs' entries over `k` windows. -/
private theorem toE_foldl_add (A B C : Nat → EW) (k : Nat) :
    ((List.range k).foldl (fun product j ↦ product + A j + B j + C j) 0).toE =
      ∑ j ∈ Finset.range k, ((A j).toE + (B j).toE + (C j).toE) := by
  induction k with
  | zero => exact toE_zero
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toE_add, toE_add,
      toE_add, ih, Finset.sum_range_succ]
    simp only [add_assoc]

/-- A limb is the sum of its windows, window `j` times `x^(6j)`. -/
theorem ofLane_windows (c : UInt64) :
    K.ofLane c = ∑ j ∈ Finset.range scaledWindows, g ^ (6 * j) * K.ofBits (windowOf c j) := by
  rw [ofLane_eq_ofBits, ofBits_windows scaledWindows c.toNat c.toNat_lt]
  rw [Nat.div_eq_of_lt (by have := c.toNat_lt; unfold scaledWindows; omega), K.ofBits_zero,
    mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [windowOf_eq c (Finset.mem_range.mp hj)]

private theorem ofK_sum (f : Nat → K) (k : Nat) :
    ofK (∑ j ∈ Finset.range k, f j) = ∑ j ∈ Finset.range k, ofK (f j) := by
  induction k with
  | zero => simp [ofK_zero]
  | succ k ih => rw [Finset.sum_range_succ, ofK_add, ih, Finset.sum_range_succ]

/-- **`Scaled.mul` of `Scaled.fill r` is the product by `r`.** -/
theorem mul_fill (r a : EW) : (fill r).mul a = r * a := by
  apply toE_injective
  obtain ⟨hs0, ht0⟩ := limb_spec r
  obtain ⟨hs1, ht1⟩ := limb_spec r.timesY
  obtain ⟨-, ht2⟩ := limb_spec r.timesY.timesY
  have hs01 : (limb r ++ limb r.timesY).size = 2 * scaledWindows := by
    rw [Array.size_append, hs0, hs1, two_mul]
  have h0 : ∀ j < scaledWindows, (((fill r).tables.getD j #[]).getD (windowOf a.c0 j) 0).toE =
      r.toE * ofK (g ^ (6 * j) * K.ofBits (windowOf a.c0 j)) := fun j hj ↦ by
    dsimp only [fill]
    rw [getD_append_left (by omega), getD_append_left (by omega), ht0 j hj _ (windowOf_lt _ _)]
  have h1 : ∀ j < scaledWindows,
      (((fill r).tables.getD (scaledWindows + j) #[]).getD (windowOf a.c1 j) 0).toE =
        r.toE * y * ofK (g ^ (6 * j) * K.ofBits (windowOf a.c1 j)) := fun j hj ↦ by
    dsimp only [fill]
    rw [getD_append_left (by omega), getD_append_right (by omega), hs0, Nat.add_sub_cancel_left,
      ht1 j hj _ (windowOf_lt _ _), toE_timesY]
  have h2 : ∀ j < scaledWindows,
      (((fill r).tables.getD (2 * scaledWindows + j) #[]).getD (windowOf a.c2 j) 0).toE =
        r.toE * y ^ 2 * ofK (g ^ (6 * j) * K.ofBits (windowOf a.c2 j)) := fun j hj ↦ by
    dsimp only [fill]
    rw [getD_append_right (by omega), hs01, Nat.add_sub_cancel_left,
      ht2 j hj _ (windowOf_lt _ _), toE_timesY, toE_timesY,
      mul_assoc r.toE y y, ← pow_two]
  rw [mul, toE_foldl_add, toE_mul,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [h0 j (Finset.mem_range.mp hj), h1 j (Finset.mem_range.mp hj),
        h2 j (Finset.mem_range.mp hj)],
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← ofK_sum, ← ofK_sum, ← ofK_sum, ← ofLane_windows, ← ofLane_windows,
    ← ofLane_windows]
  simp only [EW.toE, ofLimbs_eq]
  ring

end Scaled

/-- **`eqKernelScaled` is `eqKernel`.** -/
theorem eqKernelScaled_eq (point : Array EW) : eqKernelScaled point = eqKernel point := by
  have hstep : (fun out r ↦
      let s := Scaled.fill r
      out.map (fun lo ↦ lo + s.mul lo) ++ out.map s.mul) =
      fun (out : Array EW) r ↦ out.map (· * (1 + r)) ++ out.map (· * r) := by
    funext out r
    dsimp only
    congr 1 <;> (apply Array.map_congr_left; intro lo _; apply toE_injective)
    · rw [toE_add, Scaled.mul_fill, toE_mul, toE_mul, toE_add, toE_one]; ring
    · rw [Scaled.mul_fill, toE_mul, toE_mul]; ring
  have hsplit : point = point.extract 0 (min point.size scaledLog) ++
      point.extract (min point.size scaledLog) point.size := by
    simp
  unfold eqKernelScaled eqKernel
  rw [hstep]
  conv_rhs => rw [hsplit, Array.foldl_append]


end NativeVm.Model
