module

public import ProverAsm.Model.Whir.StackOpen.Factors
public import Mathlib.Tactic.Ring

/-!
# The factor tables are the products of their factors

`extendTable_getD`: `extend_table` appends, at `out.size + y`, the product `fprod fs y` of the
factors at the bits of `y`; `table_getD` for a table alone. `fprod_append` splits a product at a
bit, `eqTable_getD` reads the specification's equality table as the product of its point's
`eq` factors, and `fprod_pointFactors` reads a claim's factors as the equality table of its point
on its aligned slice, zero off it (`sliceVal`). `addSlice_getD` reads the specification's
scatter.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

theorem getD_setIfInBounds (a : Array E) (i p : Nat) (x : E) :
    (a.setIfInBounds i x).getD p 0 = if i = p ∧ i < a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = p
  · subst h
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [h]

theorem getD_append (a b : Array E) (p : Nat) :
    (a ++ b).getD p 0 = if p < a.size then a.getD p 0 else b.getD (p - a.size) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

theorem getD_replicate (n p : Nat) : (Array.replicate n (0 : E)).getD p 0 = 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem getD_of_size_le (a : Array E) (p : Nat) (h : a.size ≤ p) : a.getD p 0 = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem getD_map_mul (a : Array E) (c : E) (y : Nat) : (a.map (· * c)).getD y 0 = a.getD y 0 * c := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[y]? <;> simp

/-! ## Products of factors -/

/-- **A product splits at a bit**: the first factors at the low bits, the rest at the high ones. -/
theorem fprod_append : ∀ (a b : List Factor) (y : Nat),
    fprod (a ++ b) y = fprod a (y % 2 ^ a.length) * fprod b (y / 2 ^ a.length)
  | [], b, y => by simp [fprod]
  | f :: a, b, y => by
    simp only [List.cons_append, fprod, List.length_cons, fprod_append a b (y / 2)]
    have h1 : y % 2 ^ (a.length + 1) % 2 = y % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero _))
    have h2 : y % 2 ^ (a.length + 1) / 2 = y / 2 % 2 ^ a.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : y / 2 ^ (a.length + 1) = y / 2 / 2 ^ a.length := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [h1, h2, h3, mul_assoc]

theorem fprod_single (f : Factor) (b : Nat) (hb : b < 2) :
    fprod [f] b = f.eval (b == 1) := by
  match b, hb with
  | 0, _ => simp [fprod]
  | 1, _ => simp [fprod]

/-- A product with one more factor, the new factor at bit `fs.length`. -/
theorem fprod_concat (fs : List Factor) (f : Factor) (y : Nat) (hy : y < 2 ^ (fs.length + 1)) :
    fprod (fs ++ [f]) y =
      if y < 2 ^ fs.length then fprod fs y * f.eval false
      else fprod fs (y - 2 ^ fs.length) * f.eval true := by
  rw [fprod_append]
  have hp : 0 < 2 ^ fs.length := Nat.two_pow_pos _
  have h2 : y < 2 * 2 ^ fs.length := by rwa [pow_succ'] at hy
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, fprod_single _ _ (by norm_num)]
    rfl
  · rename_i h
    have hd : y / 2 ^ fs.length = 1 := by
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd, fprod_single _ _ (by norm_num), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl

/-! ## `extend_table` -/

/-- The buffer after `j` entries of one factor's loop on the table at `start..`, `len` long. -/
def extendPartial (start len j : Nat) (out : Array E) (f : Factor) (p : Nat) : E :=
  if p < start then out.getD p 0
  else if p < start + len then (if p - start < j then out.getD p 0 * f.eval false else out.getD p 0)
  else if p < start + 2 * len then
    (if p - start - len < j then out.getD (p - len) 0 * f.eval true else 0)
  else 0

theorem extendPartial_succ_of_ne (s L j : Nat) (out : Array E) (f : Factor) (p : Nat)
    (h1 : p ≠ s + j) (h2 : p ≠ s + j + L) :
    extendPartial s L (j + 1) out f p = extendPartial s L j out f p := by
  simp only [extendPartial]
  split_ifs <;> first | with_reducible rfl | omega

theorem extendPartial_low (s L j : Nat) (out : Array E) (f : Factor) (hj : j < L) :
    extendPartial s L (j + 1) out f (s + j) = out.getD (s + j) 0 * f.eval false := by
  simp only [extendPartial, show ¬ s + j < s by omega, show s + j < s + L by omega,
    show s + j - s < j + 1 by omega, ↓reduceIte]

theorem extendPartial_high (s L j : Nat) (out : Array E) (f : Factor) (hj : j < L) :
    extendPartial s L (j + 1) out f (s + j + L) = out.getD (s + j) 0 * f.eval true := by
  simp only [extendPartial, show ¬ s + j + L < s by omega, show ¬ s + j + L < s + L by omega,
    show s + j + L < s + 2 * L by omega, show s + j + L - s - L < j + 1 by omega,
    Nat.add_sub_cancel, ↓reduceIte]

theorem extendFactor_loop (start : Nat) (out : Array E) (f : Factor) (hs : start ≤ out.size) :
    ∀ j ≤ out.size - start,
    let A := (List.range j).foldl (extendBody start (out.size - start) f)
      (out ++ Array.replicate (out.size - start) 0)
    A.size = out.size + (out.size - start) ∧
      ∀ p, A.getD p 0 = extendPartial start (out.size - start) j out f p
  | 0, _ => by
    refine ⟨by simp, fun p ↦ ?_⟩
    simp only [List.range_zero, List.foldl_nil, extendPartial, getD_append, getD_replicate]
    split_ifs <;> first | with_reducible rfl | omega
  | j + 1, hj => by
    obtain ⟨hsz, hget⟩ := extendFactor_loop start out f hs j (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range j).foldl _ _ = A at hsz hget
    generalize hL : out.size - start = L at hsz hget hj
    have hv : A.getD (start + j) 0 = out.getD (start + j) 0 := by
      rw [hget]; simp only [extendPartial]; split_ifs <;> first | with_reducible rfl | omega
    have hlo := extendPartial_low start L j out f (by omega)
    have hhi := extendPartial_high start L j out f (by omega)
    have hne := extendPartial_succ_of_ne start L j out f
    cases f with
    | eq q =>
      refine ⟨by simp [extendBody, hsz], fun p ↦ ?_⟩
      simp only [extendBody, getD_setIfInBounds, Array.size_setIfInBounds, hv]
      by_cases h1 : p = start + j
      · subst h1
        simp only [show start + j < A.size by omega, and_self, ↓reduceIte, hlo, Factor.eval,
          Bool.false_eq_true]
        ring
      by_cases h2 : p = start + j + L
      · subst h2
        simp only [show start + j ≠ start + j + L by omega, show start + j + L < A.size by omega,
          false_and, and_self, ↓reduceIte, hhi, Factor.eval]
      simp only [Ne.symm h1, Ne.symm h2, false_and, ↓reduceIte, hget, hne p h1 h2]
    | fixed b =>
      cases b with
      | true =>
        refine ⟨by simp [extendBody, hsz], fun p ↦ ?_⟩
        simp only [extendBody, getD_setIfInBounds, Array.size_setIfInBounds, hv]
        by_cases h1 : p = start + j
        · subst h1
          simp only [show start + j < A.size by omega, and_self, ↓reduceIte, hlo, Factor.eval,
            Bool.false_eq_true, mul_zero]
        by_cases h2 : p = start + j + L
        · subst h2
          simp only [show start + j ≠ start + j + L by omega, show start + j + L < A.size by omega,
            false_and, and_self, ↓reduceIte, hhi, Factor.eval, mul_one]
        simp only [Ne.symm h1, Ne.symm h2, false_and, ↓reduceIte, hget, hne p h1 h2]
      | false =>
        refine ⟨hsz, fun p ↦ ?_⟩
        simp only [extendBody]
        by_cases h1 : p = start + j
        · subst h1
          rw [hv, hlo]; simp [Factor.eval]
        by_cases h2 : p = start + j + L
        · subst h2
          rw [hget, hhi]
          simp only [extendPartial, show ¬ start + j + L < start by omega,
            show ¬ start + j + L < start + L by omega, show start + j + L < start + 2 * L by omega,
            show ¬ start + j + L - start - L < j by omega, ↓reduceIte, Factor.eval]
          simp
        rw [hget, hne p h1 h2]

theorem extendFactor_getD (s : Nat) (A : Array E) (f : Factor) (hs : s ≤ A.size) :
    (extendFactor s A f).size = A.size + (A.size - s) ∧
      ∀ p, (extendFactor s A f).getD p 0 = extendPartial s (A.size - s) (A.size - s) A f p :=
  extendFactor_loop s A f hs _ le_rfl

private theorem extendTable_foldl (out : Array E) : ∀ (fs pre : List Factor) (A : Array E),
    A.size = out.size + 2 ^ pre.length → (∀ p < out.size, A.getD p 0 = out.getD p 0) →
    (∀ y < 2 ^ pre.length, A.getD (out.size + y) 0 = fprod pre y) →
    (fs.foldl (extendFactor out.size) A).size = out.size + 2 ^ (pre ++ fs).length ∧
      (∀ p < out.size, (fs.foldl (extendFactor out.size) A).getD p 0 = out.getD p 0) ∧
      ∀ y < 2 ^ (pre ++ fs).length,
        (fs.foldl (extendFactor out.size) A).getD (out.size + y) 0 = fprod (pre ++ fs) y
  | [], pre, A, h1, h2, h3 => by
    simp only [List.append_nil, List.foldl_nil]; exact ⟨h1, h2, h3⟩
  | f :: fs, pre, A, h1, h2, h3 => by
    have hk : 0 < 2 ^ pre.length := Nat.two_pow_pos _
    obtain ⟨hsz, hget⟩ := extendFactor_getD out.size A f (by omega)
    have hl : A.size - out.size = 2 ^ pre.length := by omega
    rw [hl] at hsz hget
    have key := extendTable_foldl out fs (pre ++ [f]) (extendFactor out.size A f) ?_ ?_ ?_
    · simpa only [List.foldl_cons, List.append_assoc, List.cons_append, List.nil_append] using key
    · rw [hsz, h1]; simp only [List.length_append, List.length_singleton, pow_succ]; omega
    · intro p hp
      rw [hget]; simp only [extendPartial, hp, ↓reduceIte, h2 p hp]
    · intro y hy
      have hy' : y < 2 ^ (pre.length + 1) := by simpa using hy
      have h2k : y < 2 * 2 ^ pre.length := by rwa [pow_succ'] at hy'
      rw [hget, fprod_concat _ _ _ hy']
      simp only [extendPartial]
      split_ifs <;> first
        | omega
        | rw [h3 y (by omega)]
        | rw [show out.size + y - 2 ^ pre.length = out.size + (y - 2 ^ pre.length) by omega,
            h3 _ (by omega)]

/-- **`extend_table` appends the product table**: the buffer is kept, and entry `out.size + y`
is `fprod fs y`. -/
theorem extendTable_getD (out : Array E) (fs : List Factor) :
    (extendTable out fs).size = out.size + 2 ^ fs.length ∧
      (∀ p < out.size, (extendTable out fs).getD p 0 = out.getD p 0) ∧
      ∀ y < 2 ^ fs.length, (extendTable out fs).getD (out.size + y) 0 = fprod fs y := by
  have h := extendTable_foldl out fs [] (out.push 1) (by simp) (fun p hp ↦ by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, show p ≠ out.size by omega])
    (fun y hy ↦ by
      have : y = 0 := by simpa using hy
      subst this; simp [Array.getD_eq_getD_getElem?, fprod])
  simpa [extendTable] using h

theorem size_table (fs : List Factor) : (table fs).size = 2 ^ fs.length := by
  have h := (extendTable_getD #[] fs).1
  simp only [Array.size_empty, Nat.zero_add] at h
  exact h

/-- **A factor table's entry is the product of its factors.** -/
theorem table_getD (fs : List Factor) (y : Nat) (hy : y < 2 ^ fs.length) :
    (table fs).getD y 0 = fprod fs y := by
  have h := (extendTable_getD #[] fs).2.2 y hy
  simp only [Array.size_empty, Nat.zero_add] at h
  exact h

/-! ## The specification's equality table -/

private theorem eqTable_foldl : ∀ (pt pre : List E) (A : Array E), A.size = 2 ^ pre.length →
    (∀ y < 2 ^ pre.length, A.getD y 0 = fprod (pre.map .eq) y) →
    (pt.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) A).size =
        2 ^ (pre ++ pt).length ∧
      ∀ y < 2 ^ (pre ++ pt).length,
        (pt.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) A).getD y 0 =
          fprod ((pre ++ pt).map .eq) y
  | [], pre, A, h1, h2 => by
    simp only [List.append_nil, List.foldl_nil]; exact ⟨h1, h2⟩
  | r :: pt, pre, A, h1, h2 => by
    have key := eqTable_foldl pt (pre ++ [r]) (A.map (· * (1 + r)) ++ A.map (· * r)) ?_ ?_
    · simpa only [List.foldl_cons, List.append_assoc, List.cons_append, List.nil_append] using key
    · simp [h1, pow_succ]; ring
    · intro y hy
      have hy' : y < 2 ^ ((pre.map Factor.eq).length + 1) := by simpa using hy
      rw [List.map_append, List.map_singleton, fprod_concat _ _ _ hy', getD_append]
      simp only [List.length_map, Array.size_map, h1, Factor.eval, Bool.false_eq_true, ↓reduceIte]
      have h2k : y < 2 * 2 ^ pre.length := by simpa [pow_succ'] using hy'
      split_ifs <;> first
        | omega
        | rw [getD_map_mul, h2 y (by omega)]
        | rw [getD_map_mul, h2 _ (by omega)]

/-- **The equality table's entry is the product of its point's `eq` factors.** -/
theorem eqTable_getD (pt : List E) (y : Nat) (hy : y < 2 ^ pt.length) :
    (eqTable pt).getD y 0 = fprod (pt.map .eq) y := by
  have h := eqTable_foldl pt [] #[1] (by simp) (fun y hy ↦ by
    have : y = 0 := by simpa using hy
    subst this; simp [fprod])
  simpa [eqTable] using h.2 y (by simpa using hy)

theorem size_eqTable (pt : List E) : (eqTable pt).size = 2 ^ pt.length := by
  have h := eqTable_foldl pt [] #[1] (by simp) (fun y hy ↦ by
    have : y = 0 := by simpa using hy
    subst this; simp [fprod])
  simpa [eqTable] using h.1

/-! ## A claim's factors -/

/-- A claim's weight on the stack: the equality table of its point on its aligned slice at
`offset`, zero off it. -/
def sliceVal (point : List E) (offset y : Nat) : E :=
  if y / 2 ^ point.length = offset / 2 ^ point.length then
    (eqTable point).getD (y % 2 ^ point.length) 0
  else 0

theorem pointFactors_eq (point : List E) (offset bits : Nat) (h : point.length ≤ bits) :
    pointFactors point offset bits = point.map .eq ++
      (List.range (bits - point.length)).map fun i ↦ .fixed (offset.testBit (point.length + i)) := by
  rw [pointFactors, show bits = point.length + (bits - point.length) by omega, List.range_add,
    List.map_append, List.map_map, Nat.add_sub_cancel_left]
  congr 1
  · apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem (by simpa using h1)]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [List.getElem?_eq_none (by omega)]

/-- The product of fixed bits `s, s + 1, …`: one where `z`'s bits are `offset`'s from `s`. -/
theorem fprod_fixed (offset : Nat) : ∀ (n s z : Nat),
    fprod ((List.range n).map fun i ↦ .fixed (offset.testBit (s + i))) z =
      if ∀ i < n, z.testBit i = offset.testBit (s + i) then 1 else 0
  | 0, s, z => by simp [fprod]
  | n + 1, s, z => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, fprod]
    have hfun : ((fun i ↦ Factor.fixed (offset.testBit (s + i))) ∘ Nat.succ) =
        fun i ↦ Factor.fixed (offset.testBit (s + 1 + i)) := by
      funext i; simp only [Function.comp_apply]; congr 2; omega
    rw [hfun, fprod_fixed offset n (s + 1) (z / 2)]
    simp only [Factor.eval, Nat.add_zero]
    have hz : (z % 2 == 1) = z.testBit 0 := by
      rw [Nat.testBit_zero]; cases Nat.mod_two_eq_zero_or_one z <;> simp_all
    rw [hz]
    by_cases h0 : z.testBit 0 = offset.testBit s
    · simp only [h0, ↓reduceIte, one_mul]
      congr 1
      apply propext
      constructor
      · intro hall i hi
        cases i with
        | zero => simpa using h0
        | succ i =>
          have := hall i (by omega)
          rwa [Nat.testBit_div_two, show s + 1 + i = s + (i + 1) by omega] at this
      · intro hall i hi
        rw [Nat.testBit_div_two, show s + 1 + i = s + (i + 1) by omega]
        exact hall (i + 1) (by omega)
    · simp only [h0, ↓reduceIte, zero_mul]
      rw [ite_eq_right]
      intro hall
      exact h0 (by simpa using hall 0 (by omega))

/-- **A claim's factors are its slice**: on `bits` bits, a point placed at an offset below
`2^bits` aligned to its size. -/
theorem fprod_pointFactors (point : List E) (offset bits y : Nat) (hl : point.length ≤ bits)
    (ho : offset < 2 ^ bits) (hy : y < 2 ^ bits) :
    fprod (pointFactors point offset bits) y = sliceVal point offset y := by
  rw [pointFactors_eq _ _ _ hl, fprod_append, List.length_map, fprod_fixed, sliceVal,
    ← eqTable_getD _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hiff : (∀ i < bits - point.length, (y / 2 ^ point.length).testBit i =
      offset.testBit (point.length + i)) ↔ y / 2 ^ point.length = offset / 2 ^ point.length := by
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i < bits - point.length
      · have := hall i hi
        rw [Nat.testBit_div_two_pow] at this
        rw [this, Nat.add_comm]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num)
            (by omega))), Nat.testBit_lt_two_pow (lt_of_lt_of_le ho (Nat.pow_le_pow_right
            (by norm_num) (by omega)))]
    · intro heq i _
      rw [heq, Nat.testBit_div_two_pow, Nat.add_comm]
  by_cases h : y / 2 ^ point.length = offset / 2 ^ point.length
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun hh ↦ h (hiff.1 hh)), ite_eq_right h, mul_zero]

/-! ## The specification's scatter -/

theorem getD_modify (a : Array E) (i p : Nat) (f : E → E) :
    (a.modify i f).getD p 0 = if i = p ∧ i < a.size then f (a.getD p 0) else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = p
  · subst h
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [h]

theorem size_addSlice (off : Nat) (vals : Array E) (s : E) :
    ∀ (n : Nat) (acc : Array E), (addSlice off vals s n acc).size = acc.size
  | 0, _ => rfl
  | n + 1, acc => by rw [addSlice, size_addSlice, Array.size_modify]

/-- **`addSlice` adds `s·vals[y - off]` at the positions `off ≤ y < off + n`.** -/
theorem addSlice_getD (off : Nat) (vals : Array E) (s : E) :
    ∀ (n : Nat) (acc : Array E) (y : Nat), (addSlice off vals s n acc).getD y 0 =
      acc.getD y 0 + if off ≤ y ∧ y < off + n ∧ y < acc.size then s * vals.getD (y - off) 0 else 0
  | 0, acc, y => by
    rw [addSlice, ite_eq_right (by omega), add_zero]
  | n + 1, acc, y => by
    rw [addSlice, addSlice_getD, getD_modify, Array.size_modify]
    by_cases hy : y = off + n
    · subst hy
      by_cases hs : off + n < acc.size
      · simp only [hs, and_self, ↓reduceIte, Nat.add_sub_cancel_left, le_add_iff_nonneg_right,
          zero_le, Nat.lt_irrefl, and_false, add_zero, show off + n < off + (n + 1) by omega,
          and_true]
      · simp [hs]
    · have h1 : ¬ (off + n = y ∧ off + n < acc.size) := fun h ↦ hy h.1.symm
      rw [ite_eq_right h1]
      by_cases hin : off ≤ y ∧ y < off + n ∧ y < acc.size
      · rw [ite_eq_left hin, ite_eq_left ⟨hin.1, by omega, hin.2.2⟩]
      · rw [ite_eq_right hin, ite_eq_right (fun h ↦ hin ⟨h.1, by omega, h.2.2⟩)]

end ProverAsm.Model.Whir.StackOpen

end
