module

public import ProverAsm.Model.Gkr.Vertical.Model
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ReduceModChar

/-!
# A pair's message term

`addMessage` on a half group is, lane by lane, the pair's round polynomial's message `msg4` scaled
by the lane's weight (`addMessage_eq`): the lane's own terms (`laneMsg`) are the product of its four
lines' coefficients, the `eq` weight folded into child 0's line (`laneMsg_eq`). A pair is its eight
entries, the low row's four children then the high row's (`pairMsg`), and a pair of a table is its
pair `b` (`msg4_lineProd`). A pair of identity rows has the zero message (`pairMsg_ones`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover

/-- A pair's message: `msg4` of the product of its four lines, entries `0..4` the low row's
children and `4..8` the high row's. -/
def pairMsg (w : Fin 8 → E) : Msg := msg4 (lineProd 2 (Array.ofFn w) 0)

/-- One lane of `addMessage`: its terms, from the pair's entries `g` and the weight `eq`. -/
def laneMsg (g : Fin 8 → E) (eq : E) : Msg :=
  let a0 := eq * g 0
  let d0 := eq * (g 0 + g 4)
  let left0 := a0 * g 1
  let left2 := d0 * (g 1 + g 5)
  let left1 := (a0 + d0) * g 5 + left0 + left2
  let right0 := g 2 * g 3
  let right2 := (g 2 + g 6) * (g 3 + g 7)
  let right1 := g 6 * g 7 + right0 + right2
  let c0 := left0 * right0
  let c4 := left2 * right2
  let middle := left1 * right1
  let atOne := (left0 + left1 + left2) * (right0 + right1 + right2)
  let crossEven := (left0 + left2) * (right0 + right2)
  let crossHigh := (left1 + left2) * (right1 + right2)
  ![c0 + atOne, crossEven + c0 + c4 + middle, crossHigh + middle + c4, c4]

/-- **`addMessage` adds its four lanes' terms.** -/
theorem addMessage_eq (g : Fin 8 → F192x4) (eq : F192x4) (acc : Msg) :
    addMessage g eq acc = acc + ∑ p : Fin 4, laneMsg (fun j ↦ g j p) (eq p) := by
  simp only [addMessage, memo_eq, vmul_eq]
  funext i
  simp only [Pi.add_apply, laneMsg, Fin.sum_univ_four]
  fin_cases i <;> simp [mulSum] <;> abel

/-- The four lines' product of a pair, as coefficients. -/
theorem lineProd_pair (w : Fin 8 → E) :
    lineProd 2 (Array.ofFn w) 0 =
      let x := fun c : Fin 4 ↦ w ⟨c.1, by omega⟩
      let s := fun c : Fin 4 ↦ w ⟨c.1, by omega⟩ + w ⟨c.1 + 4, by omega⟩
      mulLine (x 3) (s 3) (mulLine (x 2) (s 2) (mulLine (x 1) (s 1) (mulLine (x 0) (s 0) [1]))) := by
  simp [lineProd, Nat.fold_succ, Array.getD_eq_getD_getElem?]

/-- **A lane's terms are its pair's message scaled by its weight.** -/
theorem laneMsg_eq (w : Fin 8 → E) (e : E) : laneMsg w e = e • pairMsg w := by
  have := instCharPE
  funext i
  simp only [pairMsg, lineProd_pair, mulLine, scaleCoeffs, addCoeffs, List.map_cons, List.map_nil]
  fin_cases i <;> simp [laneMsg, msg4] <;> ring_nf <;> reduce_mod_char!

/-- Pair `b` of a table is the pair of its eight entries from `8b`. -/
theorem msg4_lineProd (T : Array E) (b : Nat) :
    msg4 (lineProd 2 T b) = pairMsg fun j ↦ T.getD (8 * b + j.1) 0 := by
  simp [pairMsg, lineProd, Nat.fold_succ, Array.getD_eq_getD_getElem?]
  ring_nf

/-- **A pair of identity rows has the zero message.** -/
theorem pairMsg_ones : pairMsg (fun _ ↦ 1) = 0 := by
  have := instCharPE
  funext i
  simp only [pairMsg, lineProd_pair, mulLine, scaleCoeffs, addCoeffs, List.map_cons, List.map_nil]
  fin_cases i <;> simp [msg4] <;> ring_nf <;> reduce_mod_char!

end ProverAsm.Model.Gkr.Vertical

end
