/-
  LeanVM.Guest.B1.Main.LoopLeanPcs

  `main`'s loops that mark a slot of the leanPCS region: `main_loop5`, the raw leanPCS statement's, and
  `main_loop9`, the merge's. Their bodies, one family (`SlotLoop`), and their checks by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.B1.Digest.Chain
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.main_loop5
import LeanVM.Guest.Data.ValNames.main_loop9

/-!
# The loops that mark a leanPCS slot

`main_loop5` (the raw leanPCS statement) and `main_loop9` (the merge) share their body, the guest's
`leanPcsOwnSlot`. At the counter `x = g^j` it pops the offset `SLOT_CELLS · s` of a slot `s` (`off_hint`, from the
stream `hint`), checks it at most `pc_last_g`, the region's last slot's, stores `0` in the fourth and fifth cells of
the slot `pc_table · g^(SLOT_CELLS s)` and the mark `marks · x` in its sixth, calls `callee` on the slot and some of
its parameters, then calls itself on `x · g` while `x · g ≠ bound`.

A loop of the family (`SlotLoop`) has the parameters `x, bound, pc_last_g, marks`, `extra` more, `pc_table, tabs`,
then the values of `SlotLoop.pre` in order (`SlotLoop.loc`). Each loop's body is the family's at its record
(`lp_body`, `mg_body`, by the kernel), and its atoms are checked by evaluation for the soundness proofs (`slotOk`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Guest.B1.Digest

@[expose] public section

/-- **A loop that marks a leanPCS slot**: its function, its callee, the stream of its offsets, its count of
parameters between the marks and the table, the callee's arguments, and their words from the slot's
pointer and the loop's parameters' words (`cw`, `cw_eq`). -/
structure SlotLoop where
  f : FnId
  callee : FnId
  hint : String
  extra : ℕ
  cargs : List V
  cw : E → List E → List E
  cw_eq : ∀ σ : Val, cargs.map σ = cw (σ (.n (extra + 6 + 4))) ((List.range (extra + 6)).map fun i ↦ σ (.n i))

namespace SlotLoop

variable (L : SlotLoop)

/-- The loop's parameters: `x, bound, pc_last_g, marks`, `extra` more, `pc_table, tabs`. -/
abbrev np : ℕ := L.extra + 6

/-- The parameter `pc_table`. -/
abbrev pct : V := .n (L.extra + 4)

/-- The `i`-th value after the parameters: `off_hint`, the range check's three, `slot`, `pad3`, `pad4`, `mark`,
the guard's three (`s6#0` to `s6#2`), the next counter's two (`s6#3`, `s6#4`). -/
abbrev loc (i : ℕ) : V := .n (L.np + i)

/-- **The loop's statements before its tail call**: the slot's offset, its range check, the slot, its zero
cells and its mark, the callee's call, the guard and the next counter. -/
def pre : List Stmt := [
    .atom (.hint (.witness L.hint (.stack [L.loc 0]))),
    .atom (.rangeCheck (L.loc 0) (L.loc 1) (L.loc 2) (L.loc 3) (.n 2)),
    .atom (.mul (L.loc 4) L.pct (L.loc 0)),
    .atom (.const (L.loc 5) (word 0 0)),
    .atom (.load (L.loc 5) (L.loc 4) 3),
    .atom (.const (L.loc 6) (word 0 0)),
    .atom (.load (L.loc 6) (L.loc 4) 4),
    .atom (.mul (L.loc 7) (.n 3) (.n 0)),
    .atom (.load (L.loc 7) (L.loc 4) claimCells),
    .call L.callee L.cargs [],
    .atom (.const (L.loc 8) (word 2 0)),
    .atom (.mul (L.loc 9) (.n 0) (L.loc 8)),
    .atom (.add (L.loc 10) (L.loc 9) (.n 1)),
    .atom (.const (L.loc 11) (word 2 0)),
    .atom (.mul (L.loc 12) (.n 0) (L.loc 11))]

/-- The arguments of the loop's tail call: the next counter, then its other parameters. -/
def tailArgs : List V := L.loc 12 :: (List.range (L.np - 1)).map fun i ↦ .n (i + 1)

/-- The loop's tail call, taken while the guard is nonzero. -/
def tail : Stmt := .callIf (L.loc 10) L.f L.tailArgs

/-- The counter's successor and the guard, checked by evaluation (`slotFrom_popsS`). -/
def chk : Bool :=
  L.pre.all Digest.Stmt.flat && genMulOk (atomsIn L.pre) (L.loc 12) (.n 0) &&
    genMulOk (atomsIn L.pre) (L.loc 9) (.n 0) && (atomsIn L.pre).any (isAddAt (L.loc 10) (L.loc 9) (.n 1))

end SlotLoop

/-- **A loop's body checked by evaluation**, for the soundness proofs (`slot_stepC`): its loop shape and
parameters, the offset's range check, the slot, its zero cells, its mark and the callee's call. -/
def slotOk (L : SlotLoop) (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn L.f &&
  decide (fn.params.length = L.np) &&
  decide (rcOf A (L.loc 0) = some (.n 2)) &&
  isMul A (L.loc 4) L.pct (L.loc 0) &&
  A.any (isConstAt (L.loc 5) 0 0) &&
  isLoad A (L.loc 5) (L.loc 4) 3 &&
  A.any (isConstAt (L.loc 6) 0 0) &&
  isLoad A (L.loc 6) (L.loc 4) 4 &&
  isMul A (L.loc 7) (.n 3) (.n 0) &&
  isLoad A (L.loc 7) (L.loc 4) claimCells &&
  hasCall P L.callee L.cargs []

/-! ## `main_loop5`: the raw leanPCS statement -/

/-- **`main_loop5`**: the raw leanPCS statement's check `verify_lean_pcs_statement(slot, tabs)`. -/
def lpLoop : SlotLoop where
  f := fn_idx% «main_loop5»
  callee := fn_idx% «verify_lean_pcs_statement»
  hint := "lean_pcs_raw_index"
  extra := 0
  cargs := [.n (val% «main_loop5» "slot"), .n (val% «main_loop5» "tabs")]
  cw sl ws := [sl, ws.getD 5 0]
  cw_eq _ := rfl

kernel_rfl lp_body : Fn.body fn% «main_loop5» = lpLoop.pre ++ [lpLoop.tail, .ret []]

theorem lp_params : (fn% «main_loop5»).params = (List.range lpLoop.np).map V.n := by decide +kernel

theorem lp_idx : coreProgram.find? lpLoop.f = some fn% «main_loop5» :=
  find% «main_loop5»

theorem lp_ok : slotOk lpLoop fn% «main_loop5» = true := by decide +kernel

theorem lp_chk : lpLoop.chk = true := by decide +kernel

/-! ## `main_loop9`: the merge -/

/-- **`main_loop9`**: the merge `merge_lean_pcs_statements(slot, pc_table, pc_last_g, child_marks_g, tabs)`, its
one more parameter `child_marks_g` the children's first mark over `MARK`. -/
def mgLoop : SlotLoop where
  f := fn_idx% «main_loop9»
  callee := fn_idx% «merge_lean_pcs_statements»
  hint := "lean_pcs_merge_index"
  extra := 1
  cargs := [.n (val% «main_loop9» "slot"), .n (val% «main_loop9» "pc_table"), .n (val% «main_loop9» "pc_last_g"),
    .n (val% «main_loop9» "child_marks_g"), .n (val% «main_loop9» "tabs")]
  cw sl ws := [sl, ws.getD 5 0, ws.getD 2 0, ws.getD 4 0, ws.getD 6 0]
  cw_eq _ := rfl

kernel_rfl mg_body : Fn.body fn% «main_loop9» = mgLoop.pre ++ [mgLoop.tail, .ret []]

theorem mg_params : (fn% «main_loop9»).params = (List.range mgLoop.np).map V.n := by decide +kernel

theorem mg_idx : coreProgram.find? mgLoop.f = some fn% «main_loop9» :=
  find% «main_loop9»

theorem mg_ok : slotOk mgLoop fn% «main_loop9» = true := by decide +kernel

theorem mg_chk : mgLoop.chk = true := by decide +kernel

end
end LeanVM.Guest.B1.Main
