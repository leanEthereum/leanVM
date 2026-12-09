/-
  LeanVM.Guest.B1.Shift.Products

  The shift sumcheck's products, as `shift_round` carries them from round to round: the equality
  and successor multilinears.
-/

module

public import Statement.Verifier.Multilinear
import LeanVM.ToMathlib.List
import LeanVM.Guest.Value.Bits
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# The shift products

`shift_round` (`guests/lean_ethereum.py`) carries three words in its record, `eq`, `below` and
`next`, from `1`, `1` and `0`; a round at the challenge `r` and the coordinate `c` of the table's
point multiplies `eq` by `r·c + (1 + r)(1 + c)`, `below` by `r·(1 + c)`, and makes `next` into
`next·eq_k + below·(1 + r)·c` (`shiftProds`). After the rounds `rs` at the point `cs`, `eq` is
`eqEval cs rs` and `next` is `nextEval rs cs` (`shiftProds_eval`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- A round's equality factor, in the guest's form. -/
def shiftEqStep (r c : E) : E := r * c + (1 + r) * (1 + c)

/-- One round of the products `(eq, below, next)` at the challenge `r` and the coordinate `c`. -/
def shiftStep (r c : E) (p : E × E × E) : E × E × E :=
  (p.1 * shiftEqStep r c, p.2.1 * r * (1 + c), p.2.2 * shiftEqStep r c + p.2.1 * (1 + r) * c)

/-- The products after the rounds `rs` at the coordinates `cs`, from `p`. -/
def shiftProds : List E → List E → E × E × E → E × E × E
  | r :: rs, c :: cs, p => shiftProds rs cs (shiftStep r c p)
  | _, _, p => p

/-- `Π r_k (1 + c_k)`: the products' `below`. -/
def shiftBelow (rs cs : List E) : E := (List.zipWith (fun r c ↦ r * (1 + c)) rs cs).prod

theorem shiftEqStep_eq (r c : E) : shiftEqStep r c = 1 + c + r := by
  have : shiftEqStep r c = 1 + c + r + (r * c + r * c) := by unfold shiftEqStep; ring
  rw [this, Value.e_add_self, add_zero]

theorem eqEval_cons' (x z : E) (a b : List E) :
    eqEval (x :: a) (z :: b) = (1 + x + z) * eqEval a b := by
  simp only [eqEval, List.zipWith_cons_cons, List.foldl_mul_eq_mul_prod, List.prod_cons, one_mul]

theorem eqEval_comm' (a b : List E) : eqEval a b = eqEval b a := by
  unfold eqEval
  rw [List.zipWith_comm]
  congr 2
  funext x z
  ring

/-- The successor multilinear peels its first coordinate. -/
theorem nextEval_cons' (x0 t0 : E) (xs ts : List E) :
    nextEval (x0 :: xs) (t0 :: ts) =
      (1 + x0) * t0 * eqEval xs ts + x0 * (1 + t0) * nextEval xs ts := by
  have hs : ∀ l : List E, sumE l = l.sum := fun l ↦ by
    unfold sumE
    rw [List.sum_eq_foldl]
  unfold nextEval
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, hs, hs,
    List.sum_cons, ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [List.take_zero, List.zipWith_nil_left, List.foldl_nil, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero, one_mul]
  · refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    simp only [Function.comp_apply, List.take_succ_cons, List.zipWith_cons_cons,
      List.getD_cons_succ, List.drop_succ_cons, List.foldl_mul_eq_mul_prod, List.prod_cons,
      Nat.succ_eq_add_one]
    ring

/-- **The products after rounds**: from `(e, b, n)`, the rounds `rs` at `cs` give
`(e·eqEval cs rs, b·shiftBelow rs cs, n·eqEval cs rs + b·nextEval rs cs)`. -/
theorem shiftProds_eq : ∀ (rs cs : List E) (e b n : E), rs.length = cs.length →
    shiftProds rs cs (e, b, n) =
      (e * eqEval cs rs, b * shiftBelow rs cs, n * eqEval cs rs + b * nextEval rs cs)
  | [], [], e, b, n, _ => by
    simp [shiftProds, shiftBelow, eqEval, nextEval, sumE]
  | r :: rs, c :: cs, e, b, n, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [shiftProds, shiftStep]
    rw [shiftProds_eq rs cs _ _ _ h, eqEval_cons', nextEval_cons', shiftEqStep_eq, eqEval_comm' rs cs]
    simp only [shiftBelow, List.zipWith_cons_cons, List.prod_cons, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h

/-- **From the record's first products** `(1, 1, 0)`: `eq` is `eqEval cs rs`, `next` is
`nextEval rs cs`. -/
theorem shiftProds_eval (rs cs : List E) (h : rs.length = cs.length) :
    (shiftProds rs cs (1, 1, 0)).1 = eqEval cs rs ∧
      (shiftProds rs cs (1, 1, 0)).2.2 = nextEval rs cs := by
  rw [shiftProds_eq rs cs 1 1 0 h]
  simp

/-- The products after the rounds `rs ++ [r]` are those after `rs`, then one round. -/
theorem shiftProds_snoc : ∀ (rs cs : List E) (r c : E) (p : E × E × E), rs.length = cs.length →
    shiftProds (rs ++ [r]) (cs ++ [c]) p = shiftStep r c (shiftProds rs cs p)
  | [], [], r, c, p, _ => rfl
  | r0 :: rs, c0 :: cs, r, c, p, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, shiftProds]
    exact shiftProds_snoc rs cs r c _ h
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h

end
end LeanVM.Guest.B1
