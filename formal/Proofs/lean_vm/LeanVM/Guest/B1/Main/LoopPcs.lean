/-
  LeanVM.Guest.B1.Main.LoopPcs

  B1 for `main_loop5`, the raw leanPCS statements' loop: its body checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.main_loop5

/-!
# `main_loop5`: the raw leanPCS statements

Statement `j`: an offset `s` at most the leanPCS region's last slot's, the slot `pc_table · g^s`, zero in its
fourth and fifth cells, the mark `pc_marks · g^j` in its last cell, its check
`verify_lean_pcs_statement(slot, tabs)` returning `n_claims`, and the next cell of the chain of the claims
opened, `pcs_opened[j + 1] = pcs_opened[j] · n_claims`: `lpOk`, by evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Guest.B1.Digest

@[expose] public section

def lpOk (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn fn_idx% «main_loop5» &&
  decide (fn.params.length = 7) &&
  decide (rcOf A (.n (val% «main_loop5» "off_hint")) = some (.n (val% «main_loop5» "pc_last_g"))) &&
  isMul A (.n (val% «main_loop5» "slot")) (.n (val% «main_loop5» "pc_table")) (.n (val% «main_loop5» "off_hint")) &&
  A.any (isConstAt (.n (val% «main_loop5» "pad3")) 0 0) &&
  isLoad A (.n (val% «main_loop5» "pad3")) (.n (val% «main_loop5» "slot")) 3 &&
  A.any (isConstAt (.n (val% «main_loop5» "pad4")) 0 0) &&
  isLoad A (.n (val% «main_loop5» "pad4")) (.n (val% «main_loop5» "slot")) 4 &&
  isMul A (.n (val% «main_loop5» "mark")) (.n (val% «main_loop5» "pc_marks")) (.n (val% «main_loop5» "xp")) &&
  isLoad A (.n (val% «main_loop5» "mark")) (.n (val% «main_loop5» "slot")) claimCells &&
  hasCall P fn_idx% «verify_lean_pcs_statement» [.n (val% «main_loop5» "slot"), .n (val% «main_loop5» "tabs")]
    [.n (val% «main_loop5» "n_claims")] &&
  isMul A (.n (val% «main_loop5» "s4#0")) (.n (val% «main_loop5» "pcs_opened")) (.n (val% «main_loop5» "xp")) &&
  isLoad A (.n (val% «main_loop5» "s4#1")) (.n (val% «main_loop5» "s4#0")) 0 &&
  isMul A (.n (val% «main_loop5» "s4#2")) (.n (val% «main_loop5» "s4#1")) (.n (val% «main_loop5» "n_claims")) &&
  isMul A (.n (val% «main_loop5» "s4#3")) (.n (val% «main_loop5» "pcs_opened")) (.n (val% «main_loop5» "xp")) &&
  isLoad A (.n (val% «main_loop5» "s4#2")) (.n (val% «main_loop5» "s4#3")) 1

theorem lp_ok : lpOk fn% «main_loop5» = true := by decide +kernel

theorem lp_idx : coreProgram.find? fn_idx% «main_loop5» = some fn% «main_loop5» :=
  find% «main_loop5»

end
end LeanVM.Guest.B1.Main
