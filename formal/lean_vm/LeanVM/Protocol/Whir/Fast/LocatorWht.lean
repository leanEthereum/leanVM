/-
  LeanVM.Protocol.Whir.Fast.LocatorWht

  The locator's values on the subspace by two multiplicative Walsh–Hadamard transforms, in
  `O(N·2^N)` operations.
-/

module

public import LeanVM.Protocol.Whir.Fast.NovelPoly
public import LeanVM.Protocol.Whir.Fast.Wht
import Mathlib.LinearAlgebra.Lagrange
import LeanVM.ToMathlib.Array

/-!
# The locator's values by the Walsh–Hadamard transform

On `U_N` (`x_p = K.ofBits p`, `N < 64`) the sum of two points is a point, `x_p + x_t = x_{p ⊕ t}`
(`K.ofBits_xor`), so for columns `T ⊆ [0, 2^N)` the products

  `F(p) = ∏_{t ∈ T, t ≠ p} x_{p ⊕ t}`

are a convolution over `⊕` in `K^×`: `F(p) = L(x_p)` off `T` and `F(p) = L'(x_p)` on `T`, for
`L = ∏_{t ∈ T} (X − x_t)`. The transform of `Fast/Wht.lean` computes `F` without a discrete
logarithm (`locWht`, `locWht_spec`):

* `rootDom`: the roots `y_q = x_q^(2^(64−N))`, by doubling from the `N` basis words' (`spanArr`;
  `q ↦ y_q` is additive, a power of the Frobenius);
* `mulWht N (domPairs N)`: the transform `H` of `h`, `h(q) = y_q` and `h(0) = 1`, on pairs
  `(a, b)` read as `a/b` (`pairVal`), so that no stage inverts;
* `cntWht N`: the transform of `T`'s indicator (`indList`, by halving `T` on its bits), on pairs
  of counts `(e, o)` read as `e − o` (`cntVal`): `A(k) = Σ_{t ∈ T} ±1`;
* `mulWht N` of the entries `H(k)^A(k)` (`powPair`, `|A(k)| ≤ |T|`): by `wht_conv`,
  `∏_{t ∈ T} h(p ⊕ t)^(2^N)`, where `h(u)^(2^N) = x_u^(2^64) = x_u` for `u ≠ 0` and `1` at
  `u = 0`: `F(p)`, one inverse a point.

Every step is `O(N·2^N)` sums or products in `K` (and `O(N·|T|)` bit tests, `2^N` powers of at most
`log₂|T| + 1` bits), against the `O(log²|T|·|T|)` products through the transform of a product tree
of the `|T|` factors.
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters Polynomial Finset

@[expose] public section

/-! ## The computation -/

/-- `T`'s indicator on `2^N` positions: `T` halved on bit `N − 1`, then on the lower bits. Position
`p` holds whether some `t ∈ T` has the low bits `p` (`getD_indList`). -/
def indList : ℕ → List ℕ → List Bool
  | 0, [] => [false]
  | 0, _ :: _ => [true]
  | N + 1, T =>
    indList N (T.filter fun t ↦ !t.testBit N) ++ indList N (T.filter fun t ↦ t.testBit N)

/-- Stage `s` of the counting transform on `2^m` pairs `(e, o)`, read as `e − o`: positions `p` and
`p + 2^s` (bit `s` of `p` clear) map `(a, b)` to `a + b` and `a − b`. -/
def cntStage (m s : ℕ) (v : Array (ℕ × ℕ)) : Array (ℕ × ℕ) :=
  Array.ofFn (n := 2 ^ m) fun p ↦
    if p.val.testBit s then
      let a := v.getD (p.val - 2 ^ s) (0, 0)
      let b := v.getD p.val (0, 0)
      (a.1 + b.2, a.2 + b.1)
    else
      let a := v.getD p.val (0, 0)
      let b := v.getD (p.val + 2 ^ s) (0, 0)
      (a.1 + b.1, a.2 + b.2)

/-- The counting transform: stages `0, …, m − 1`. -/
def cntWht (m : ℕ) (v : Array (ℕ × ℕ)) : Array (ℕ × ℕ) :=
  (List.range m).foldl (fun b s ↦ cntStage m s b) v

/-- Stage `s` of the multiplicative transform on `2^m` pairs `(a₁, a₂)`, read as `a₁/a₂`: positions
`p` and `p + 2^s` (bit `s` of `p` clear) map `(a, b)` to `a·b` and `a/b`. -/
def mulStage (m s : ℕ) (v : Array (K × K)) : Array (K × K) :=
  Array.ofFn (n := 2 ^ m) fun p ↦
    if p.val.testBit s then
      let a := v.getD (p.val - 2 ^ s) (1, 1)
      let b := v.getD p.val (1, 1)
      (a.1 * b.2, a.2 * b.1)
    else
      let a := v.getD p.val (1, 1)
      let b := v.getD (p.val + 2 ^ s) (1, 1)
      (a.1 * b.1, a.2 * b.2)

/-- The multiplicative transform: stages `0, …, m − 1`. -/
def mulWht (m : ℕ) (v : Array (K × K)) : Array (K × K) :=
  (List.range m).foldl (fun b s ↦ mulStage m s b) v

/-- The basis words' roots `x_{2^b}^(2^(64−N))`, `b < N`. -/
def rootRow (N : ℕ) : Array K := Array.ofFn (n := N) fun b ↦ K.ofBits (2 ^ b.val) ^ 2 ^ (64 - N)

/-- The first transform's input: `(y_q, 1)`, and `(1, 1)` at `q = 0`. -/
def domPairs (N : ℕ) : Array (K × K) :=
  let y := spanArr (rootRow N) 0 N
  Array.ofFn (n := 2 ^ N) fun q ↦ if q.val = 0 then (1, 1) else (y.getD q.val 0, 1)

/-- `a^(e − o)` on a pair read as a quotient. -/
def powPair (a : K × K) (e o : ℕ) : K × K :=
  if o ≤ e then (a.1 ^ (e - o), a.2 ^ (e - o)) else (a.2 ^ (o - e), a.1 ^ (o - e))

/-- The counting transform's input: `T`'s indicator as pairs `(1, 0)` and `(0, 0)`. -/
def cntIn (N : ℕ) (ind : Array Bool) : Array (ℕ × ℕ) :=
  Array.ofFn (n := 2 ^ N) fun j ↦ if ind.getD j.val false then (1, 0) else (0, 0)

/-- The second transform's input: `H(k)^(e_k − o_k)`. -/
def powIn (N : ℕ) (H : Array (K × K)) (c : Array (ℕ × ℕ)) : Array (K × K) :=
  Array.ofFn (n := 2 ^ N) fun k ↦
    let ec := c.getD k.val (0, 0)
    powPair (H.getD k.val (1, 1)) ec.1 ec.2

/-- Pairs read as quotients, one inverse each. -/
def quotients (N : ℕ) (Q : Array (K × K)) : Array K :=
  Array.ofFn (n := 2 ^ N) fun p ↦
    let q := Q.getD p.val (1, 1)
    q.1 * q.2⁻¹

/-- **The locator's values by the transform**: `T`'s indicator on `U_N`, and at every `p < 2^N` the
product `∏_{t ∈ T, t ≠ p} (x_p − x_t)` (`locWht_spec`). -/
def locWht (N : ℕ) (T : List ℕ) : Array Bool × Array K :=
  let ind := (indList N T).toArray
  let c := cntWht N (cntIn N ind)
  let H := mulWht N (domPairs N)
  (ind, quotients N (mulWht N (powIn N H c)))

/-! ## The indicator -/

theorem length_indList : ∀ (N : ℕ) (T : List ℕ), (indList N T).length = 2 ^ N
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | N + 1, T => by rw [indList, List.length_append, length_indList, length_indList, pow_succ,
      mul_two]

/-- The low bits of `t` past bit `N`. -/
theorem mod_two_pow_succ_eq (t N : ℕ) :
    t % 2 ^ (N + 1) = t % 2 ^ N + if t.testBit N then 2 ^ N else 0 := by
  have h2 : t.testBit N = decide (t / 2 ^ N % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [Nat.mod_pow_succ, h2]
  have : t / 2 ^ N % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize t / 2 ^ N % 2 = d at this ⊢
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp

/-- **The indicator**: position `p < 2^N` holds whether some `t ∈ T` has the low bits `p`. -/
theorem getD_indList : ∀ (N : ℕ) (T : List ℕ) {p : ℕ}, p < 2 ^ N →
    (indList N T).getD p false = decide (∃ t ∈ T, t % 2 ^ N = p)
  | 0, T, p, hp => by
    obtain rfl : p = 0 := by simpa using hp
    cases T with
    | nil => simp [indList]
    | cons a T => simp [indList, Nat.mod_one]
  | N + 1, T, p, hp => by
    rw [indList]
    have hl := length_indList N (T.filter fun t ↦ !t.testBit N)
    have hX := Nat.two_pow_pos N
    by_cases hpN : p < 2 ^ N
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hpN), getD_indList N _ hpN,
        decide_eq_decide]
      constructor
      · rintro ⟨t, ht, htp⟩
        obtain ⟨htT, hbit⟩ := List.mem_filter.mp ht
        refine ⟨t, htT, ?_⟩
        have hb : t.testBit N = false := by simpa using hbit
        simp [mod_two_pow_succ_eq, hb, htp]
      · rintro ⟨t, htT, htp⟩
        have hb : t.testBit N = false := by
          by_contra hb
          rw [mod_two_pow_succ_eq, ite_eq_left (by simpa using hb)] at htp
          omega
        refine ⟨t, List.mem_filter.mpr ⟨htT, by simp [hb]⟩, ?_⟩
        simpa [mod_two_pow_succ_eq, hb] using htp
    · have hp' : p - 2 ^ N < 2 ^ N := by rw [pow_succ] at hp; omega
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, getD_indList N _ hp',
        decide_eq_decide]
      constructor
      · rintro ⟨t, ht, htp⟩
        obtain ⟨htT, hbit⟩ := List.mem_filter.mp ht
        refine ⟨t, htT, ?_⟩
        rw [mod_two_pow_succ_eq, ite_eq_left hbit]
        omega
      · rintro ⟨t, htT, htp⟩
        have hb : t.testBit N = true := by
          by_contra hb
          rw [mod_two_pow_succ_eq, ite_eq_right hb] at htp
          have := Nat.mod_lt t hX
          omega
        refine ⟨t, List.mem_filter.mpr ⟨htT, hb⟩, ?_⟩
        rw [mod_two_pow_succ_eq, ite_eq_left hb] at htp
        omega

theorem getD_indArr {N : ℕ} {T : List ℕ} (hTN : ∀ t ∈ T, t < 2 ^ N) {p : ℕ} (hp : p < 2 ^ N) :
    (indList N T).toArray.getD p false = decide (p ∈ T) := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    getD_indList N T hp, decide_eq_decide]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [Nat.mod_eq_of_lt (hTN t ht)]
  · intro h
    exact ⟨p, h, Nat.mod_eq_of_lt hp⟩

/-! ## Reading the pairs -/

/-- A pair of counts read as a difference, in `Multiplicative ℤ`. -/
def cntVal (c : ℕ × ℕ) : Multiplicative ℤ := Multiplicative.ofAdd ((c.1 : ℤ) - c.2)

/-- A pair of `K` read as a quotient. -/
def pairVal (c : K × K) : K := c.1 * c.2⁻¹

/-- Positions `p` and `p + 2^s` (bit `s` of `p` clear) are both below `2^m`. -/
theorem add_two_pow_lt {m s p : ℕ} (hp : p < 2 ^ m) (hs : s < m) (hb : p.testBit s = false) :
    p + 2 ^ s < 2 ^ m := by
  have hX := Nat.two_pow_pos s
  have hdec := Nat.div_add_mod p (2 ^ s)
  have hr := Nat.mod_lt p hX
  have hbit : p.testBit s = decide (p / 2 ^ s % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have hd : p / 2 ^ s % 2 = 0 := by
    rw [hbit] at hb
    have := Nat.mod_lt (p / 2 ^ s) (by norm_num : 0 < 2)
    generalize p / 2 ^ s % 2 = d at hb this ⊢
    simp at hb
    omega
  have hm : 2 ^ m = 2 ^ s * 2 ^ (m - s) := by rw [← pow_add]; congr 1; omega
  have hY : 2 ^ (m - s) = 2 * 2 ^ (m - s - 1) := by rw [← pow_succ']; congr 1; omega
  have ha : p / 2 ^ s < 2 ^ (m - s) := by
    rw [Nat.div_lt_iff_lt_mul hX, mul_comm, ← hm]
    exact hp
  have h2 : p / 2 ^ s + 2 ≤ 2 ^ (m - s) := by
    rw [hY] at ha ⊢
    generalize p / 2 ^ s = a at hd ha
    generalize 2 ^ (m - s - 1) = Y at ha
    omega
  calc p + 2 ^ s = 2 ^ s * (p / 2 ^ s) + p % 2 ^ s + 2 ^ s := by rw [hdec]
    _ < 2 ^ s * (p / 2 ^ s) + 2 ^ s + 2 ^ s := by omega
    _ = 2 ^ s * (p / 2 ^ s + 2) := by ring
    _ ≤ 2 ^ s * 2 ^ (m - s) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ m := hm.symm

theorem cntVal_cntStage {m s : ℕ} (v : Array (ℕ × ℕ)) {p : ℕ} (hp : p < 2 ^ m) :
    cntVal ((cntStage m s v).getD p (0, 0)) =
      whStage s (fun j ↦ cntVal (v.getD j (0, 0))) p := by
  rw [cntStage, Array.getD_ofFn _ hp, whStage]
  dsimp only
  split_ifs
  · simp only [cntVal, ← ofAdd_neg, ← ofAdd_add]
    congr 1
    push_cast
    ring
  · simp only [cntVal, ← ofAdd_add]
    congr 1
    push_cast
    ring

theorem pairVal_mulStage {m s : ℕ} (v : Array (K × K)) {p : ℕ} (hp : p < 2 ^ m) :
    pairVal ((mulStage m s v).getD p (1, 1)) =
      if p.testBit s then pairVal (v.getD (p - 2 ^ s) (1, 1)) * (pairVal (v.getD p (1, 1)))⁻¹
      else pairVal (v.getD p (1, 1)) * pairVal (v.getD (p + 2 ^ s) (1, 1)) := by
  rw [mulStage, Array.getD_ofFn _ hp]
  dsimp only
  split_ifs
  · simp only [pairVal, mul_inv, inv_inv]
    ring
  · simp only [pairVal, mul_inv]
    ring

/-- **The counting transform is the transform in `Multiplicative ℤ`.** -/
theorem cntVal_cntWht {m : ℕ} (v : Array (ℕ × ℕ)) :
    ∀ s ≤ m, ∀ p < 2 ^ m, cntVal (((List.range s).foldl (fun b s ↦ cntStage m s b) v).getD p
      (0, 0)) = wht s (fun j ↦ cntVal (v.getD j (0, 0))) p
  | 0, _, p, _ => rfl
  | s + 1, hs, p, hp => by
    have ih := cntVal_cntWht (m := m) v s (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, cntVal_cntStage _ hp,
      wht_succ, whStage, whStage]
    split_ifs with hb
    · rw [ih _ (lt_of_le_of_lt (Nat.sub_le p _) hp), ih _ hp]
    · rw [ih _ hp, ih _ (add_two_pow_lt hp (by omega) (Bool.eq_false_iff.mpr hb))]

/-- **The multiplicative transform is the transform in `K^×`**, on pairs read as quotients of
units. -/
theorem pairVal_mulWht {m : ℕ} (v : Array (K × K)) (g : ℕ → Kˣ)
    (hg : ∀ j < 2 ^ m, pairVal (v.getD j (1, 1)) = g j) :
    ∀ s ≤ m, ∀ p < 2 ^ m, pairVal (((List.range s).foldl (fun b s ↦ mulStage m s b) v).getD p
      (1, 1)) = (wht s g p : Kˣ)
  | 0, _, p, hp => hg p hp
  | s + 1, hs, p, hp => by
    have ih := pairVal_mulWht (m := m) v g hg s (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pairVal_mulStage _ hp,
      wht_succ, whStage]
    split_ifs with hb
    · rw [ih _ (lt_of_le_of_lt (Nat.sub_le p _) hp), ih _ hp, Units.val_mul,
        Units.val_inv_eq_inv_val]
    · rw [ih _ hp, ih _ (add_two_pow_lt hp (by omega) (Bool.eq_false_iff.mpr hb)), Units.val_mul]

theorem pairVal_powPair (a : K × K) (e o : ℕ) :
    pairVal (powPair a e o) = pairVal a ^ ((e : ℤ) - o) := by
  unfold powPair pairVal
  split_ifs with h
  · rw [← Nat.cast_sub h, zpow_natCast, mul_pow, inv_pow]
  · rw [show (e : ℤ) - o = -((o - e : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      mul_pow, inv_pow, mul_inv, inv_inv, mul_comm]

/-! ## The values -/

/-- The roots: `(rootDom N)[q] = x_q^(2^(64−N))`. -/
theorem getD_spanArr_rootRow {N q : ℕ} (hq : q < 2 ^ N) :
    (spanArr (rootRow N) 0 N).getD q 0 = K.ofBits q ^ 2 ^ (64 - N) := by
  rw [spanArr_getD _ _ _ hq, K.ofBits_eq_sum hq, sum_pow_char_pow]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [zero_add, rootRow, Array.getD_ofFn _ (mem_range.mp hb)]
  split_ifs
  · rfl
  · rw [zero_pow (pow_ne_zero _ two_ne_zero)]

/-- Every `a : K` has `a^(2^64) = a`. -/
theorem K.pow_two_pow_64 (a : K) : a ^ 2 ^ 64 = a := by
  let := Fintype.ofFinite K
  have h := FiniteField.pow_card a
  simp only [BF64.card_bf64] at h
  exact h

theorem K.ofBits_ne_zero {q : ℕ} (hq : q < 2 ^ 64) (h0 : q ≠ 0) : K.ofBits q ≠ 0 := by
  intro h
  rw [← K.ofBits_zero] at h
  exact h0 (K.ofBits_injOn hq (by simp) h)

/-- The first transform's input, a unit: `y_q`, `1` at `q = 0` and past `2^N`. -/
noncomputable def domUnit (N q : ℕ) : Kˣ :=
  if h : q ≠ 0 ∧ q < 2 ^ N ∧ N < 64 then
    Units.mk0 (K.ofBits q ^ 2 ^ (64 - N)) (pow_ne_zero _ (K.ofBits_ne_zero
      (h.2.1.trans_le (Nat.pow_le_pow_right two_pos h.2.2.le)) h.1))
  else 1

theorem pairVal_domPairs {N : ℕ} (hN : N < 64) {q : ℕ} (hq : q < 2 ^ N) :
    pairVal ((domPairs N).getD q (1, 1)) = domUnit N q := by
  rw [domPairs, Array.getD_ofFn _ hq, domUnit]
  dsimp only
  by_cases h0 : q = 0
  · rw [ite_eq_left h0, dite_eq_right (by tauto)]
    simp [pairVal]
  · rw [ite_eq_right h0, dite_eq_left ⟨h0, hq, hN⟩, getD_spanArr_rootRow hq]
    simp [pairVal]

/-- `h(u)^(2^N)`: `x_u` for `u ≠ 0`, `1` at `0`. -/
theorem domUnit_pow {N : ℕ} (hN : N < 64) {u : ℕ} (hu : u < 2 ^ N) :
    ((domUnit N u ^ (2 ^ N : ℤ) : Kˣ) : K) = if u = 0 then 1 else K.ofBits u := by
  rw [show (2 ^ N : ℤ) = ((2 ^ N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    Units.val_pow_eq_pow_val, domUnit]
  split_ifs with h h0 h0
  · exact absurd h0 h.1
  · rw [Units.val_mk0, ← pow_mul, ← pow_add, Nat.sub_add_cancel hN.le, K.pow_two_pow_64]
  · simp
  · exact absurd ⟨h0, hu, hN⟩ h

/-! ## The counts' sizes -/

/-- A counting stage at most doubles the counts. -/
theorem cntStage_getD_le {m s B : ℕ} (v : Array (ℕ × ℕ))
    (hv : ∀ j, (v.getD j (0, 0)).1 ≤ B ∧ (v.getD j (0, 0)).2 ≤ B) (j : ℕ) :
    ((cntStage m s v).getD j (0, 0)).1 ≤ 2 * B ∧ ((cntStage m s v).getD j (0, 0)).2 ≤ 2 * B := by
  by_cases hj : j < 2 ^ m
  · rw [cntStage, Array.getD_ofFn _ hj]
    dsimp only
    split_ifs
    · have h1 := hv (j - 2 ^ s)
      have h2 := hv j
      constructor <;> dsimp only <;> omega
    · have h1 := hv j
      have h2 := hv (j + 2 ^ s)
      constructor <;> dsimp only <;> omega
  · have hs : (cntStage m s v).size ≤ j := by rw [cntStage, Array.size_ofFn]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hs]
    simp

/-- **After `s` counting stages on counts at most `1`, the counts are at most `2^s`.** -/
theorem cntFold_getD_le {m : ℕ} (v : Array (ℕ × ℕ))
    (hv : ∀ j, (v.getD j (0, 0)).1 ≤ 1 ∧ (v.getD j (0, 0)).2 ≤ 1) :
    ∀ s j, (((List.range s).foldl (fun b s ↦ cntStage m s b) v).getD j (0, 0)).1 ≤ 2 ^ s ∧
      (((List.range s).foldl (fun b s ↦ cntStage m s b) v).getD j (0, 0)).2 ≤ 2 ^ s
  | 0, j => by simpa using hv j
  | s + 1, j => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ, mul_comm]
    exact cntStage_getD_le _ (cntFold_getD_le v hv s) j

theorem cntIn_getD_le (N : ℕ) (ind : Array Bool) (j : ℕ) :
    ((cntIn N ind).getD j (0, 0)).1 ≤ 1 ∧ ((cntIn N ind).getD j (0, 0)).2 ≤ 1 := by
  by_cases hj : j < 2 ^ N
  · rw [cntIn, Array.getD_ofFn _ hj]
    dsimp only
    split_ifs <;> simp
  · have hs : (cntIn N ind).size ≤ j := by rw [cntIn, Array.size_ofFn]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hs]
    simp

/-! ## The counts -/

/-- **The counts**: `e_k − o_k = Σ_{t ∈ T} whSign N k t`. -/
theorem cnt_cntWht {N : ℕ} {T : List ℕ} (hTN : ∀ t ∈ T, t < 2 ^ N) {k : ℕ} (hk : k < 2 ^ N) :
    (((cntWht N (cntIn N (indList N T).toArray)).getD k (0, 0)).1 : ℤ) -
      ((cntWht N (cntIn N (indList N T).toArray)).getD k (0, 0)).2 =
      ∑ t ∈ T.toFinset, whSign N k t := by
  classical
  have h := cntVal_cntWht (cntIn N (indList N T).toArray) N le_rfl k hk
  rw [show (List.range N).foldl (fun b s ↦ cntStage N s b) (cntIn N (indList N T).toArray) =
    cntWht N (cntIn N (indList N T).toArray) from rfl, wht_eq_of_lt _ hk] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_prod] at h2
  simp only [cntVal, toAdd_ofAdd, toAdd_zpow] at h2
  rw [h2]
  have hin : ∀ j ∈ range (2 ^ N), whSign N k j •
      (((cntIn N (indList N T).toArray).getD j (0, 0)).1 - ((cntIn N (indList N T).toArray).getD j
        (0, 0)).2 : ℤ) = if j ∈ T.toFinset then whSign N k j else 0 := by
    intro j hj
    rw [cntIn, Array.getD_ofFn _ (mem_range.mp hj), getD_indArr hTN (mem_range.mp hj)]
    by_cases hjT : j ∈ T <;> simp [hjT]
  rw [sum_congr rfl hin, sum_ite_mem, inter_eq_right.mpr fun t ht ↦
    mem_range.mpr (hTN t (List.mem_toFinset.mp ht))]

/-! ## The locator's values -/

/-- **The locator's values by the transform**: on `U_N`, `N < 64`, for columns `T` below `2^N`, the
indicator of `T` and `∏_{t ∈ T, t ≠ p} (x_p − x_t)`. -/
theorem locWht_spec {N : ℕ} (hN : N < 64) {T : List ℕ} (hTN : ∀ t ∈ T, t < 2 ^ N) {p : ℕ}
    (hp : p < 2 ^ N) :
    (locWht N T).1.getD p false = decide (p ∈ T) ∧
      (locWht N T).2.getD p 0 = ∏ t ∈ T.toFinset.erase p, (K.ofBits p - K.ofBits t) := by
  classical
  refine ⟨getD_indArr hTN hp, ?_⟩
  set H := mulWht N (domPairs N)
  set c := cntWht N (cntIn N (indList N T).toArray)
  set g : ℕ → Kˣ := fun k ↦ wht N (domUnit N) k ^ ∑ t ∈ T.toFinset, whSign N k t
  have hH : ∀ k < 2 ^ N, pairVal (H.getD k (1, 1)) = wht N (domUnit N) k := fun k hk ↦
    pairVal_mulWht (domPairs N) (domUnit N) (fun j hj ↦ pairVal_domPairs hN hj) N le_rfl k hk
  have hg : ∀ k < 2 ^ N, pairVal ((powIn N H c).getD k (1, 1)) = g k := fun k hk ↦ by
    rw [powIn, Array.getD_ofFn _ hk]
    dsimp only
    rw [pairVal_powPair, hH k hk, cnt_cntWht hTN hk, Units.val_zpow_eq_zpow_val]
  have hQ := pairVal_mulWht (powIn N H c) g hg N le_rfl p hp
  have hconv := wht_conv (domUnit N) T.toFinset (fun t ht ↦ hTN t (List.mem_toFinset.mp ht)) hp
  have h1 : (locWht N T).2.getD p 0 = pairVal ((mulWht N (powIn N H c)).getD p (1, 1)) := by
    simp only [locWht, quotients]
    rw [Array.getD_ofFn _ hp]
    rfl
  rw [h1, show mulWht N (powIn N H c) = (List.range N).foldl (fun b s ↦ mulStage N s b)
    (powIn N H c) from rfl, hQ, hconv, Units.coe_prod]
  have hf : ∀ t ∈ T.toFinset, ((domUnit N (p ^^^ t) ^ (2 ^ N : ℤ) : Kˣ) : K) =
      if p ^^^ t = 0 then 1 else K.ofBits (p ^^^ t) := fun t ht ↦
    domUnit_pow hN (Nat.xor_lt_two_pow hp (hTN t (List.mem_toFinset.mp ht)))
  rw [prod_congr rfl hf]
  by_cases hpT : p ∈ T.toFinset
  · rw [← prod_erase_mul _ _ hpT, Nat.xor_self, ite_eq_left rfl, mul_one]
    refine prod_congr rfl fun t ht ↦ ?_
    have htp : t ≠ p := ne_of_mem_erase ht
    rw [ite_eq_right (fun h ↦ htp (nat_xor_eq_zero.mp h).symm), K.ofBits_xor, CharTwo.sub_eq_add]
  · rw [erase_eq_of_notMem hpT]
    refine prod_congr rfl fun t ht ↦ ?_
    have htp : t ≠ p := fun h ↦ hpT (h ▸ ht)
    rw [ite_eq_right (fun h ↦ htp (nat_xor_eq_zero.mp h).symm), K.ofBits_xor, CharTwo.sub_eq_add]

end

end LeanVM.Protocol.Whir.Fast
