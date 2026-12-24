module

public import ProverAsm.Bus.X64.Products.Closure.KitAcc
public import ProverAsm.Model.Gkr.Vertical.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# `vertical::message`'s task: the arithmetic of `add_message`

`add_message` (`Vertical.addMessage`) on one half `h` of a group (lanes `4 h … 4 h + 3`) multiplies
eight `F192x4` products and sums six `mul_sum`s into the four `Sum4` accumulators. Its atoms
(`At`): vector `j` of the group (`grp j h`), the low `eq` factor (`eq h`, an `F192x8` of `lo8`, which
the code loads from region `eqR`), and the eight products (`prd p h`), each of two XORs of atoms
(`prdOps`):

| `p` | product | Rust |
| --- | --- | --- |
| 0 | `eq · g0` | `a0` |
| 1 | `eq · (g0 + g4)` | `d0` |
| 2 | `a0 · g1` | `left0` |
| 3 | `d0 · (g1 + g5)` | `left2` |
| 4 | `(a0 + d0) · g5` | `left1` without `left0 + left2` |
| 5 | `g2 · g3` | `right0` |
| 6 | `(g2 + g6) · (g3 + g7)` | `right2` |
| 7 | `g6 · g7` | `right1` without `right0 + right2` |

`formula h k`: the `mul_sum`s accumulator `k` adds; `addMessage_eq`: `addMessage` is the
accumulators plus `mulSumVal`.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- An atom of `add_message`. -/
inductive At where
  | grp (j h : Nat)
  | eq (h : Nat)
  | prd (p h : Nat)
  deriving DecidableEq, Repr

/-- A product's operands. -/
def prdOps (p h : Nat) : List At × List At :=
  match p with
  | 0 => ([.eq h], [.grp 0 h])
  | 1 => ([.eq h], [.grp 0 h, .grp 4 h])
  | 2 => ([.prd 0 h], [.grp 1 h])
  | 3 => ([.prd 1 h], [.grp 1 h, .grp 5 h])
  | 4 => ([.prd 0 h, .prd 1 h], [.grp 5 h])
  | 5 => ([.grp 2 h], [.grp 3 h])
  | 6 => ([.grp 2 h, .grp 6 h], [.grp 3 h, .grp 7 h])
  | _ => ([.grp 6 h], [.grp 7 h])

/-- Lane `4 h + i` of an `F192x8`, zero past it. -/
def lane8 (x : Fin 8 → E) (h i : Nat) : E := if hl : 4 * h + i < 8 then x ⟨4 * h + i, hl⟩ else 0

/-- Lane `i` of vector `j` of half `h` of the group `G`. -/
def gv (G : Vertical.Group) (j h i : Nat) : E := if hj : j < 8 then lane8 (G ⟨j, hj⟩) h i else 0

/-- Lane `i` of an atom, the group `G` and the `eq` factors `e`. -/
def atVal (G : Vertical.Group) (e : Fin 8 → E) : At → Nat → E
  | .grp j h, i => gv G j h i
  | .eq h, i => lane8 e h i
  | .prd p h, i =>
    let a0 := lane8 e h i * gv G 0 h i
    let d0 := lane8 e h i * (gv G 0 h i + gv G 4 h i)
    match p with
    | 0 => a0
    | 1 => d0
    | 2 => a0 * gv G 1 h i
    | 3 => d0 * (gv G 1 h i + gv G 5 h i)
    | 4 => (a0 + d0) * gv G 5 h i
    | 5 => gv G 2 h i * gv G 3 h i
    | 6 => (gv G 2 h i + gv G 6 h i) * (gv G 3 h i + gv G 7 h i)
    | _ => gv G 6 h i * gv G 7 h i

/-- The arithmetic of `add_message` on the group `G` and the `eq` factors `e`, the `eq` factors
loaded from region `eqR` (an `F192x8`: lane `4 h + i`'s limb `m` at `96 h + 32 m + 8 i`). -/
def arith (eqR : Nat) (G : Vertical.Group) (e : Fin 8 → E) : Arith At where
  val := atVal G e
  ops := fun a => match a with
    | .prd p h => some (prdOps p h)
    | _ => none
  load := fun r off => if r = eqR ∧ off < 192 ∧ off % 8 = 0 then
      some (.eq (off / 96), off % 96 / 32, off % 32 / 8) else none

theorem arith_ok (eqR : Nat) (G : Vertical.Group) (e : Fin 8 → E) : (arith eqR G e).Ok := by
  intro P X Y h i
  cases P with
  | grp j h => cases h
  | eq h => cases h
  | prd p hh =>
    simp only [arith, Option.some.injEq] at h
    rw [show X = (prdOps p hh).1 by rw [h], show Y = (prdOps p hh).2 by rw [h]]
    rcases p with _ | _ | _ | _ | _ | _ | _ | _ | p <;>
      simp [prdOps, Arith.sum, arith, atVal, add_mul, mul_add]

/-- The `mul_sum`s of half `h`: `left0 = a0 g1`, `left2`, `left1 = (a0 + d0) g5 + left0 + left2`,
the `right`s likewise. -/
def L0 (h : Nat) : List At := [.prd 2 h]
def L2 (h : Nat) : List At := [.prd 3 h]
def L1 (h : Nat) : List At := [.prd 4 h, .prd 2 h, .prd 3 h]
def R0 (h : Nat) : List At := [.prd 5 h]
def R2 (h : Nat) : List At := [.prd 6 h]
def R1 (h : Nat) : List At := [.prd 7 h, .prd 5 h, .prd 6 h]

/-- The `mul_sum`s accumulator `k` adds (`acc[k] ^= …`). -/
def formula (h k : Nat) : List (List At × List At) :=
  let c0 := (L0 h, R0 h)
  let c4 := (L2 h, R2 h)
  let middle := (L1 h, R1 h)
  let atOne := (L0 h ++ L1 h ++ L2 h, R0 h ++ R1 h ++ R2 h)
  let crossEven := (L0 h ++ L2 h, R0 h ++ R2 h)
  let crossHigh := (L1 h ++ L2 h, R1 h ++ R2 h)
  match k with
  | 0 => [c0, atOne]
  | 1 => [crossEven, c0, c4, middle]
  | 2 => [crossHigh, middle, c4]
  | _ => [c4]

/-- Half `hh` of a group, and of the `eq` factors. -/
def halfG (G : Vertical.Group) (hh : Fin 2) : Fin 8 → Fin 4 → E := fun j ↦ Vertical.halves (G j) hh

/-- **`add_message` is the accumulators plus `formula`'s products.** -/
theorem addMessage_eq (eqR : Nat) (G : Vertical.Group) (e : Fin 8 → E) (hh : Fin 2) (acc : Msg) (k : Fin 4) :
    Vertical.addMessage (halfG G hh) (Vertical.halves e hh) acc k =
      acc k + mulSumVal (arith eqR G e) (formula hh.val) k.val := by
  have hg : ∀ (j : Fin 8) (i : Fin 4), halfG G hh j i = gv G j hh i := by
    intro j i
    simp only [halfG, Vertical.halves, gv, j.isLt, dite_true, lane8]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  have he : ∀ i : Fin 4, Vertical.halves e hh i = lane8 e hh i := by
    intro i
    simp only [Vertical.halves, lane8]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  fin_cases k <;>
    simp [Vertical.addMessage, Vertical.mulSum, Vertical.vmul, hg, he, mulSumVal, formula, L0, L1, L2, R0, R1,
      R2, Arith.sum, arith, atVal, List.range, List.range.loop] <;> ring

end

end ProverAsm.Bus.X64.Products.VMessage
