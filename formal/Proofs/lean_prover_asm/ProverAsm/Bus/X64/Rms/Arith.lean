module

public import ProverAsm.Bus.X64.Products.Closure.KitFacts
public import ProverAsm.Model.Gkr.Products.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# `round_message_scalar`'s window: the arithmetic of a pair

`quartic_summand` (`quarticSummand`) of one pair multiplies eight products and sums six unreduced
products into the four accumulators. Its atoms (`RD`): the pair's eight scalars (`v k`, scalar
`8 · pair + k`: `v c` the first row's child `c`, `v (4 + c)` the second's), the low `eq` factor
(`w`), and the eight products (`p n`), each of two XORs of atoms (`ops`):

| `n` | product | Rust |
| --- | --- | --- |
| 0 | `w · v0` | `a0` |
| 1 | `w · (v0 + v4)` | `d0` |
| 2 | `v2 · v3` | `right0` |
| 3 | `(v2 + v6) · (v3 + v7)` | `right2` |
| 4 | `a0 · v1` | `left0` |
| 5 | `d0 · (v1 + v5)` | `left2` |
| 6 | `(a0 + d0) · v5` | `left_at_one` |
| 7 | `v6 · v7` | `right_at_one` |

A scalar is the same in every lane (`Arith.lane` is `0`). `formula k`: the unreduced products
accumulator `k` adds; `summand_eq`: `quarticSummand` is `formula`'s products, summed.
-/

namespace ProverAsm.Bus.X64.Rms

open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- An atom of a pair's summand. -/
inductive RD where
  | w
  | v (k : Nat)
  | p (n : Nat)
  deriving DecidableEq, Repr

/-- A product's operands. -/
def ops : Nat → List RD × List RD
  | 0 => ([.w], [.v 0])
  | 1 => ([.w], [.v 0, .v 4])
  | 2 => ([.v 2], [.v 3])
  | 3 => ([.v 2, .v 6], [.v 3, .v 7])
  | 4 => ([.p 0], [.v 1])
  | 5 => ([.p 1], [.v 1, .v 5])
  | 6 => ([.p 0, .p 1], [.v 5])
  | _ => ([.v 6], [.v 7])

/-- An atom's value, the pair's scalars `x` and the low factor `e`. -/
def atVal (x : Nat → E) (e : E) : RD → E
  | .w => e
  | .v k => x k
  | .p n =>
    let a0 := e * x 0
    let d0 := e * (x 0 + x 4)
    match n with
    | 0 => a0
    | 1 => d0
    | 2 => x 2 * x 3
    | 3 => (x 2 + x 6) * (x 3 + x 7)
    | 4 => a0 * x 1
    | 5 => d0 * (x 1 + x 5)
    | 6 => (a0 + d0) * x 5
    | _ => x 6 * x 7

/-- The arithmetic of a pair: the scalars loaded from region `rowR` (scalar `k`'s limb `m` at
`24 k + 8 m`), the low factor from region `wR`. -/
def arith (rowR wR : Nat) (x : Nat → E) (e : E) : Arith RD where
  val a _ := atVal x e a
  ops a := match a with
    | .p n => if n < 8 then some (ops n) else none
    | _ => none
  load r off := if r = rowR ∧ off < 192 ∧ off % 8 = 0 then some (.v (off / 24), off % 24 / 8, 0)
    else if r = wR ∧ off < 24 ∧ off % 8 = 0 then some (.w, off / 8, 0) else none
  lane _ _ := 0

theorem arith_ok (rowR wR : Nat) (x : Nat → E) (e : E) : (arith rowR wR x e).Ok := by
  intro P X Y h i
  cases P with
  | w => cases h
  | v k => cases h
  | p n =>
    simp only [arith] at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      rw [show X = (ops n).1 by rw [h], show Y = (ops n).2 by rw [h]]
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | omega | simp [ops, Arith.sum, arith, atVal, add_mul, mul_add]
    · cases h

/-- The products accumulator `k` adds: `left0 = p4`, `left2 = p5`, `left1 = p6 + p4 + p5`, the
`right`s `p2`, `p3`, `p7 + p2 + p3`. -/
def formula : Nat → List (List RD × List RD)
  | 0 => [([.p 4], [.p 2]), ([.p 6], [.p 7])]
  | 1 => [([.p 4, .p 5], [.p 2, .p 3]), ([.p 4], [.p 2]), ([.p 5], [.p 3]),
      ([.p 6, .p 4, .p 5], [.p 7, .p 2, .p 3])]
  | 2 => [([.p 6, .p 4], [.p 7, .p 2]), ([.p 6, .p 4, .p 5], [.p 7, .p 2, .p 3]), ([.p 5], [.p 3])]
  | _ => [([.p 5], [.p 3])]

/-- Accumulator `k`'s increment: over its pairs, the products. -/
def incr (R : Arith RD) (k : Nat) : E := ((formula k).map fun xy => R.sum xy.1 0 * R.sum xy.2 0).sum

/-- The pair's scalars: scalar `8 · pair + k` of `values`. -/
def pairX (values : Array E) (pair : Nat) (k : Nat) : E := values.getD (8 * pair + k) 0

/-- **A pair's summand is `formula`'s products.** -/
theorem summand_eq (rowR wR : Nat) (values : Array E) (pair : Nat) (e : E) (k : Fin 4) :
    quarticSummand (LayerState.lines values pair fun c ↦ values.getD (8 * pair + 4 + c) 0) e k =
      incr (arith rowR wR (pairX values pair) e) k.val := by
  have h4 : ∀ c, values.getD (8 * pair + 4 + c) 0 = pairX values pair (4 + c) := fun c => by
    simp only [pairX, Nat.add_assoc]
  fin_cases k <;>
    simp [quarticSummand, LayerState.lines, h4, incr, formula, Arith.sum, arith, atVal, pairX] <;> ring2

end

end ProverAsm.Bus.X64.Rms
