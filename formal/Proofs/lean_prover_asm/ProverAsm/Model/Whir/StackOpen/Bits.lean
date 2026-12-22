module

public import ProverAsm.Model.Whir.StackOpen.Terms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Ring

/-!
# The bits of `E`, and the ring switch's map is `F_2`-linear

`eBit w` is additive (`eBit_add`), so it is a map of groups into `ZMod 2` (`eBitHom`), and a value
is the sum of the coordinate basis elements of its set bits (`sum_bits`). Squaring is additive in
characteristic two, so the specification's `ringPhi` is a map of groups (`ringPhiHom`).
`RingWeight.apply` with the weights `c·Φ(basis_w)` is `c·Φ` (`apply_eq`), and the ring terms of a
row, `Σ_w c·Φ(basis_w·s)·bit_w(e)`, are `c·Φ(e·s)` (`sum_ring_terms`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Sums as loops -/

theorem sumRange_eq_sum (n : Nat) (f : Nat → E) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Nat.fold_succ, ← sumRange, ih, Finset.sum_range_succ]

theorem foldl_range_add (n : Nat) (f : Nat → E) (a : E) :
    (List.range n).foldl (fun acc w ↦ acc + f w) a = a + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp [add_assoc]

theorem ofK_zero' : ofK 0 = 0 := by rw [ofK_def, E.zero_def]

/-! ## Bits -/

theorem limbAt_add (a b : E) (j : Nat) : limbAt (a + b) j = limbAt a j + limbAt b j := by
  unfold limbAt; split_ifs <;> simp

theorem eBit_add (a b : E) (w : Nat) : eBit (a + b) w = (eBit a w ^^ eBit b w) := by
  simp only [eBit, limbAt_add, K.lane_add, UInt64.toNat_xor, Nat.testBit_xor]

theorem eBit_zero (w : Nat) : eBit 0 w = false := by
  simp only [eBit, limbAt]; split_ifs <;> simp

/-- Bit `w` of a value, in `ZMod 2`. -/
def eBitHom (w : Nat) : E →+ ZMod 2 where
  toFun v := if eBit v w then 1 else 0
  map_zero' := by simp [eBit_zero]
  map_add' a b := by
    rw [eBit_add]
    cases eBit a w <;> cases eBit b w <;> decide

theorem eBitHom_apply (w : Nat) (v : E) : eBitHom w v = if eBit v w then 1 else 0 := rfl

theorem limbAt_coordinateBasis (w j : Nat) (hj : j < 3) :
    limbAt (coordinateBasis w) j = if w / 64 = j then K.ofBits (2 ^ (w % 64)) else 0 := by
  unfold limbAt coordinateBasis
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp

theorem eBit_coordinateBasis (w w' : Nat) (hw' : w' < degreeE) :
    eBit (coordinateBasis w) w' = decide (w = w') := by
  unfold degreeE at hw'
  rw [eBit, limbAt_coordinateBasis _ _ (by omega)]
  split_ifs with h
  · have hk : w % 64 < 64 := Nat.mod_lt _ (by norm_num)
    have hlane : (K.ofBits (2 ^ (w % 64))).lane.toNat = 2 ^ (w % 64) := by
      simp only [K.ofBits]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hk)
    rw [hlane, Nat.testBit_two_pow, decide_eq_decide]
    omega
  · have : w ≠ w' := fun h' ↦ h (by rw [h'])
    simp [this]

/-- Two values with the same bits are equal. -/
theorem eq_of_eBit (a b : E) (h : ∀ w < degreeE, eBit a w = eBit b w) : a = b := by
  have hK : ∀ (x y : K), (∀ i < 64, x.lane.toNat.testBit i = y.lane.toNat.testBit i) → x = y := by
    intro x y hxy
    apply K.ext
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← K.testBit_lane_toNat, ← K.testBit_lane_toNat]
    exact hxy i hi
  unfold degreeE at h
  apply E.ext_c
  · apply hK; intro i hi; simpa [eBit, limbAt, show i / 64 = 0 by omega, Nat.mod_eq_of_lt hi] using h i (by omega)
  · apply hK; intro i hi
    have := h (64 + i) (by omega)
    simpa [eBit, limbAt, show (64 + i) / 64 = 1 by omega, show (64 + i) % 64 = i by omega] using this
  · apply hK; intro i hi
    have := h (128 + i) (by omega)
    simpa [eBit, limbAt, show (128 + i) / 64 = 2 by omega, show (128 + i) % 64 = i by omega] using this

/-- **A value is the sum of the coordinate basis elements of its set bits.** -/
theorem sum_bits (v : E) :
    ∑ w ∈ Finset.range degreeE, (if eBit v w then coordinateBasis w else 0) = v := by
  apply eq_of_eBit
  intro w' hw'
  have hsum : ∑ w ∈ Finset.range degreeE, eBitHom w' (if eBit v w then coordinateBasis w else 0) =
      eBitHom w' v := by
    rw [Finset.sum_eq_single w']
    · by_cases hb : eBit v w' <;> simp [hb, eBitHom_apply, eBit_coordinateBasis w' w' hw', eBit_zero]
    · intro w _ hne
      by_cases hb : eBit v w
      · simp [hb, eBitHom_apply, eBit_coordinateBasis w w' hw', hne]
      · simp [hb, eBitHom_apply, eBit_zero]
    · intro h; exact absurd (Finset.mem_range.2 hw') h
  have key : eBitHom w' (∑ w ∈ Finset.range degreeE, if eBit v w then coordinateBasis w else 0) =
      eBitHom w' v := by
    rw [map_sum]; exact hsum
  rw [eBitHom_apply, eBitHom_apply] at key
  cases h1 : eBit (∑ w ∈ Finset.range degreeE, if eBit v w then coordinateBasis w else 0) w' <;>
    cases h2 : eBit v w' <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at key <;>
    first | rfl | exact absurd key (by decide)

/-! ## `Φ` is `F_2`-linear -/

theorem mul_self_add (a b : E) : (a + b) * (a + b) = a * a + b * b := by
  have := add_pow_char (p := 2) a b
  simpa [sq] using this

private theorem psi_foldl_add (g : List E) : ∀ (a1 b1 a2 b2 : E),
    g.foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2)) (a1 + a2, b1 + b2) =
      ((g.foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2)) (a1, b1)).1 +
        (g.foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2)) (a2, b2)).1,
       (g.foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2)) (a1, b1)).2 +
        (g.foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2)) (a2, b2)).2) := by
  induction g with
  | nil => intros; rfl
  | cons gB g ih =>
    intro a1 b1 a2 b2
    simp only [List.foldl_cons]
    rw [show (a1 + a2 + gB * (b1 + b2), (b1 + b2) * (b1 + b2)) =
      ((a1 + gB * b1) + (a2 + gB * b2), b1 * b1 + b2 * b2) by rw [mul_self_add]; congr 1; ring]
    exact ih _ _ _ _

theorem ringPsi_add (u v : E) (g : List E) : ringPsi (u + v) g = ringPsi u g + ringPsi v g := by
  unfold ringPsi
  rw [show ((0 : E), u + v) = (0 + 0, u + v) by rw [add_zero], psi_foldl_add]

theorem repeat_sq_add (n : Nat) (a b : E) :
    Nat.repeat (fun v : E ↦ v * v) n (a + b) =
      Nat.repeat (fun v : E ↦ v * v) n a + Nat.repeat (fun v : E ↦ v * v) n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, mul_self_add]

private theorem phi_foldl_add (f : List E) : ∀ (a1 b1 a2 b2 : E),
    f.foldl (fun (acc : E × E) fP ↦ (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2))
      (a1 + a2, b1 + b2) =
      ((f.foldl (fun (acc : E × E) fP ↦ (acc.1 + fP * acc.2,
          Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (a1, b1)).1 +
        (f.foldl (fun (acc : E × E) fP ↦ (acc.1 + fP * acc.2,
          Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (a2, b2)).1,
       (f.foldl (fun (acc : E × E) fP ↦ (acc.1 + fP * acc.2,
          Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (a1, b1)).2 +
        (f.foldl (fun (acc : E × E) fP ↦ (acc.1 + fP * acc.2,
          Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (a2, b2)).2) := by
  induction f with
  | nil => intros; rfl
  | cons fP f ih =>
    intro a1 b1 a2 b2
    simp only [List.foldl_cons]
    rw [show (a1 + a2 + fP * (b1 + b2), Nat.repeat (fun v : E ↦ v * v) ringMapWidth (b1 + b2)) =
      ((a1 + fP * b1) + (a2 + fP * b2), Nat.repeat (fun v : E ↦ v * v) ringMapWidth b1 +
        Nat.repeat (fun v : E ↦ v * v) ringMapWidth b2) by rw [repeat_sq_add]; congr 1; ring]
    exact ih _ _ _ _

/-- The ring switch's map `Φ`, a map of groups. -/
def ringPhiHom (f g : List E) : E →+ E :=
  AddMonoidHom.mk' (ringPhi f g) fun u v ↦ by
    unfold ringPhi
    rw [ringPsi_add, show ((0 : E), ringPsi u g + ringPsi v g) = (0 + 0, ringPsi u g + ringPsi v g)
      by rw [add_zero], phi_foldl_add]

theorem ringPhiHom_apply (f g : List E) (v : E) : ringPhiHom f g v = ringPhi f g v := rfl

theorem ringPhi_zero (f g : List E) : ringPhi f g 0 = 0 := map_zero (ringPhiHom f g)

/-! ## The ring terms -/

/-- `RingWeight::apply` sums the weights of the set bits. -/
theorem apply_eq_sum (rw : RingWeight) (v : E) :
    rw.apply v = ∑ w ∈ Finset.range degreeE, (if eBit v w then rw.weights.getD w 0 else 0) := by
  unfold RingWeight.apply
  have h : ∀ (n : Nat) (a : E), (List.range n).foldl
      (fun acc w ↦ if eBit v w then acc + rw.weights.getD w 0 else acc) a =
      (List.range n).foldl (fun acc w ↦ acc + if eBit v w then rw.weights.getD w 0 else 0) a := by
    intro n a
    congr 1
    funext acc w
    split <;> simp
  rw [h, foldl_range_add, zero_add]

/-- **A ring weight of weights `c·Φ(basis_w)` applies `c·Φ`.** -/
theorem apply_eq (rw : RingWeight) (c : E) (f g : List E)
    (hw : ∀ w < degreeE, rw.weights.getD w 0 = c * ringPhi f g (coordinateBasis w)) (v : E) :
    rw.apply v = c * ringPhi f g v := by
  rw [apply_eq_sum]
  conv_rhs => rw [← sum_bits v, ← ringPhiHom_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw'
  rw [hw w (Finset.mem_range.1 hw')]
  split <;> simp [ringPhiHom_apply, ringPhi_zero]

/-- **A ring claim's terms of a row**: `Σ_w c·Φ(basis_w·s)·bit_w(e) = c·Φ(e·s)`. -/
theorem sum_ring_terms (c s e : E) (f g : List E) :
    ∑ w ∈ Finset.range degreeE, c * ringPhi f g (coordinateBasis w * s) *
        (if eBit e w then 1 else 0) = c * ringPhi f g (e * s) := by
  conv_rhs => rw [← sum_bits e, Finset.sum_mul, ← ringPhiHom_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp [ringPhiHom_apply, ringPhi_zero]

end ProverAsm.Model.Whir.StackOpen

end
