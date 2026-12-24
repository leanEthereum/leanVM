module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverAsm.FieldE.Equiv
public import Common.FieldLaws
import Mathlib.Algebra.CharP.Two

/-!
# The committed value from the accumulators (the model's side)

At `.LBB220_286` (`c1590`) the code holds `accM c`, the XOR of the steps' unreduced products
`eq[t] · sums[t][0]`; `add_scalar`'s argument is its reduction (`1613`–`1638`, the table
`.LCPI220_0`). `reduce_accM`: that reduction is the model's committed value `cvM c`
(`AtInstance::value`), given `sums`' `2 n` entries (`AtI.sumsLen`).

- `toE_ofE`: `ofE` and `F192.toE` invert each other;
- `toE_reduce_foldl`: the reduction of an XOR fold is the sum of the reductions;
- `foldl_range_mul`: a fold over `k · w` steps is the fold over `k` blocks of `w`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open LeanVM.Parameters

public section

/-- `ofE`, then `F192.toE`, is the identity. -/
theorem toE_ofE (x : E) : (ofE x).toE = x := rfl

/-- The zero `F192Unreduced` reduces to `0`. -/
theorem toE_reduce_zero : (⟨0, 0, 0⟩ : F192Unreduced).reduce.toE = 0 := by
  have h := ProverAsm.FieldE.toE_reduce_xor ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  have hz : (F192Unreduced.xor ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) = ⟨0, 0, 0⟩ := by
    simp [F192Unreduced.xor]
  rw [hz, CharTwo.add_self_eq_zero] at h
  exact h

/-- **The reduction of an XOR fold** is the sum of the reductions, in order. -/
theorem toE_reduce_foldl (f : Nat → F192Unreduced) :
    ∀ (l : List Nat) (u : F192Unreduced),
      (l.foldl (fun u t ↦ u.xor (f t)) u).reduce.toE =
        l.foldl (fun acc t ↦ acc + (f t).reduce.toE) u.reduce.toE
  | [], _ => rfl
  | t :: l, u => by
    rw [List.foldl_cons, List.foldl_cons, toE_reduce_foldl f l,
      ProverAsm.FieldE.toE_reduce_xor]

/-- **A fold over `k · w` steps by blocks**: block `c`'s steps `c · w + i`, `i < w`. -/
theorem foldl_range_mul {β : Type} (g : β → Nat → β) (w : Nat) :
    ∀ (k : Nat) (b : β), (List.range (k * w)).foldl g b =
      (List.range k).foldl (fun acc c ↦ (List.range w).foldl (fun acc i ↦ g acc (c * w + i)) acc) b
  | 0, _ => by simp
  | k + 1, b => by
    rw [Nat.succ_mul, List.range_add, List.foldl_append, foldl_range_mul g w k, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]

/-- **The accumulators reduce to the committed value**: with `sums`' `2 n` entries, the
reduction of `accM c` is `cvM c`. -/
theorem reduce_accM (c : Call) (hs : (atM c).sums.size = 2 * nM c) :
    (accM c).reduce.toE = cvM c := by
  have hn : (atM c).sums.size / 2 = nM c := by omega
  -- a step's reduced product is `E`'s product
  have hstep : ∀ a b : E, (mulUnreduced (ofE a) (ofE b)).reduce.toE = a * b := fun a b ↦
    ProverAsm.FieldE.toE_mul (ofE a) (ofE b)
  rw [accM, toE_reduce_foldl, toE_reduce_zero, cvM, ProverAsm.Model.KeccakGkr.AtInstance.value,
    hn, valueSteps, foldl_range_mul]
  simp only [hstep]

end

end ProverX64V3Clmul.KeccakGkr.Prove
