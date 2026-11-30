/-
  Rv64mc.Proof.Bus.GkrW.GDefs

  The state of `verify_gkr_grand_products` with values after the products' check passed (instruction 287, pc 574),
  where the children's part (which ends in it) and the values' part (which starts from it) meet.

  * `afterChecked`: `afterChildren` past its `whenChecked` line, which is the identity when the check passes or the
    transcript does not check (`afterChildren_run`, `restL_afterChildren`).
  * `GInvF`: `GkrT.GInv` with three children, the grind slot `0`, the children's contents `cs` (each header at
    `q + 24 j` an `ESl`), the challenges `x`, the transcript at `tj`, and `G` the rest of the layer from there, the
    count root in `(x27, x26)` (reloaded from `sp + 0x10`, `sp + 0x20` at instructions 279 and 280).

  ## Main definitions

  * `afterChecked`, `GInvF`

  ## Main results

  * `afterChildren_run`, `restL_afterChildren`
-/

import Rv64mc.Proof.Bus.GkrW.Layer
import Rv64mc.Proof.Bus.GkrT.Products
import Rv64mc.Proof.Multilinear.ShuntEvalW.Defs

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Model

/-- `afterChildren` without its `whenChecked` line: the second grind, the samples, the values. -/
def afterChecked (layer : ℕ) (x : List E) (children : List (List E)) : TM (List E × List E) := do
  TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (stepOf layer <<< (if layer == stepOf layer then 1 else 0))))
  let y ← TM.samples (stepOf layer)
  let values ← TM.ofOption (children.mapM fun child ↦ multilinearEvalRust child y)
  Pure.pure (values, y ++ x)

/-- **`afterChildren` is `afterChecked`** from a state where the products' check passes or is not made. -/
theorem afterChildren_run {layer : ℕ} {cb cl : E} {x : List E} {cs : List (List E)} {tj : TState}
    (h : tj.checked = true → cl = polyEvalRust (cs.map fun c ↦ c.foldl (· * ·) 1) cb) :
    (afterChildren layer cb cl x cs).run tj = (afterChecked layer x cs).run tj := by
  have hw : (TM.whenChecked (TM.require (cl = polyEvalRust (cs.map fun c ↦ c.foldl (· * ·) 1) cb))).run tj =
      some ((), tj) := by
    cases hc : tj.checked
    · simp only [TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind, hc]; rfl
    · simp only [TM.whenChecked, TM.checked, StateT.run, bind, StateT.bind, hc, Option.bind_some, ite_true]
      show TM.require _ tj = _
      simp only [TM.require, h hc, ite_true]
  unfold afterChildren
  simp only [StateT.run, bind, StateT.bind] at hw ⊢
  rw [hw]
  rfl

/-- **The rest of the layer from `afterChildren`** is `afterChecked`'s, the check passing or not made. -/
theorem restL_afterChildren {layer : ℕ} {cb cl : E} {x : List E} {cs : List (List E)} {tj : TState}
    (h : tj.checked = true → cl = polyEvalRust (cs.map fun c ↦ c.foldl (· * ·) 1) cb) :
    RestL layer (afterChildren layer cb cl x cs) tj = RestL layer (afterChecked layer x cs) tj := by
  simp only [RestL, StateT.run, bind, StateT.bind]
  have := afterChildren_run (layer := layer) (x := x) h
  simp only [StateT.run] at this
  rw [this]

/-- **After the products' check with values** (instruction 287): `GkrT.GInv` with three children at `q = x20`; the
    grind slot `sp + 0x38` still `0`; the children's contents `cs` (three, the header at `q + 24 j` holding the `j`th,
    `ESl`), the challenges `x` at the pointer `sp + 0x58` with length `x25`, the transcript at `tj` (`TrW`), and `G`
    the rest of the run from the second grind on (`afterChecked`), the count root in `(x27, x26)` (`cntR`). -/
def GInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : TState) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  GkrT.GInv env ret top regs m layer 3 R M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧ ∃ cs x tj,
    G t regs = finR (cntR R) (RestL layer.toNat (afterChecked layer.toNat x cs) tj) ∧ TrW env t regs M tj ∧
      cs.length = 3 ∧
      (∀ j (h : j < cs.length), Multilinear.ShuntEvalW.ESl env M (R .x20 + BitVec.ofNat 64 (24 * j)) cs[j]) ∧
      SliceArgs EListAt M (M.getMem (top + 18446744073709551288#64)) (R .x25) (x.map Model.limbs)

end Rv64mc.Proof.Bus.GkrW
