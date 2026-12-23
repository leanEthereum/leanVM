module

public import ProverAsm.Model.KeccakGkr.Layer.Model
import Mathlib.Tactic.IntervalCases

/-!
# The ternary points of a group

`kernels.rs`'s `extend_group` extends a group's sixteen values, a function on `{0, 1}^SKIP`, to
the points of `{0, 1, ∞}^SKIP` with a coordinate at infinity, along each variable the value at
infinity the sum (`xor`) of the values at `0` and `1`. `mixed_points` gives the ternary index of
each output, and `ternary` the index of a binary point.

This module states what those values are: `extendGroup v` at output `i` is `ternaryValue v` at
`mixedPoints[i]`, `ternaryValue v` at a binary point is `v`, and the mixed points with the binary
points are each ternary index once.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

@[expose] public section

/-- The value at ternary point `p` of the extension of `v`, a function on `{0, 1}^n` (bit `k` of
the argument is variable `k`), to `{0, 1, ∞}^n`: digit `k` of `p` in base `3` is variable `k`'s
point, `0` and `1` fixing it, `2` (infinity) the sum (`xor`) of both. -/
def ternaryExtension : Nat → (Nat → Nat) → Nat → Nat
  | 0, v, _ => v 0
  | n + 1, v, p =>
    let at0 := ternaryExtension n (fun b ↦ v (2 * b)) (p / 3)
    let at1 := ternaryExtension n (fun b ↦ v (2 * b + 1)) (p / 3)
    match p % 3 with
    | 0 => at0
    | 1 => at1
    | _ => at0 ^^^ at1

/-- A group's value at ternary point `p`: the extension of its sixteen values to
`{0, 1, ∞}^SKIP`. -/
def ternaryValue (v : Nat → Nat) (p : Nat) : Nat := ternaryExtension skipVars v p

/-- `extendGroup`'s output `i` is the group's value at the mixed point `mixedPoints[i]`. -/
theorem extendGroup_getD (v : Nat → Nat) :
    ∀ i < mixedCount, (extendGroup v).getD i 0 = ternaryValue v (mixedPoints.getD i 0) := by
  intro i hi
  simp only [extendGroup, mixedPoints, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi,
    dite_true, Option.getD_some]
  simp only [mixedCount] at hi
  -- Each output is an `xor` of `v`'s values, the same as the point's up to order.
  interval_cases i <;>
    simp [ternaryValue, ternaryExtension, skipVars, highPoints, lowMixed] <;> ac_rfl

/-- At a binary point, a group's value is its value. -/
theorem ternaryValue_ternary (v : Nat → Nat) :
    ∀ b < groupPacks, ternaryValue v (ternary b) = v b := by
  intro b hb
  simp only [groupPacks] at hb
  interval_cases b <;> rfl

/-- The mixed points and the binary points are each ternary index `0..80` once. -/
theorem mixedPoints_ternary_perm :
    (mixedPoints.toList ++ (List.range groupPacks).map ternary).Perm (List.range ternaryPoints) := by
  decide

end

end ProverAsm.Model.KeccakGkr.Layer
