/-
  LeanVM.Guest.B1.Main.LoopPcs

  B1 for `main_loop5`, the raw leanPCS statements' loop: its body checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop5

/-!
# `main_loop5`: the raw leanPCS statements

Statement `j`: a slot `s` below the leanPCS region, `pc_cover[g^s] = n_raw_x · n_raw_s · g^j`, its
check `verify_lean_pcs_statement(pc_table · g^(3s), tabs)` returning `n_claims`, and the next cell
of the chain of the claims opened, `pcs_opened[j + 1] = pcs_opened[j] · n_claims`: `lpOk`, by
evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.B1.Digest

@[expose] public section

def lpOk (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn fn_idx% «main_loop5» &&
  decide (fn.params.length = 9) &&
  rcBoundOk A (.n (val% «main_loop5» "off_hint")) (.n (val% «main_loop5» "pc_slots_g")) &&
  isMul A (.n (val% «main_loop5» "s2#0")) (.n (val% «main_loop5» "n_raw_x_g")) (.n (val% «main_loop5» "n_raw_s_g")) &&
  isMul A (.n (val% «main_loop5» "s2#1")) (.n (val% «main_loop5» "s2#0")) (.n (val% «main_loop5» "xp")) &&
  isMul A (.n (val% «main_loop5» "s2#2")) (.n (val% «main_loop5» "pc_cover")) (.n (val% «main_loop5» "off_hint")) &&
  isLoad A (.n (val% «main_loop5» "s2#1")) (.n (val% «main_loop5» "s2#2")) 0 &&
  monoIs A (.n (val% «main_loop5» "n_claims~3")) (.n (val% «main_loop5» "pc_table")) (.n (val% «main_loop5» "off_hint")) pcsCells &&
  hasCall P fn_idx% «verify_lean_pcs_statement» [.n (val% «main_loop5» "n_claims~3"), .n (val% «main_loop5» "tabs")]
    [.n (val% «main_loop5» "n_claims")] &&
  isMul A (.n (val% «main_loop5» "s4#0")) (.n (val% «main_loop5» "pcs_opened")) (.n (val% «main_loop5» "xp")) &&
  isLoad A (.n (val% «main_loop5» "s4#1")) (.n (val% «main_loop5» "s4#0")) 0 &&
  isMul A (.n (val% «main_loop5» "s4#2")) (.n (val% «main_loop5» "s4#1")) (.n (val% «main_loop5» "n_claims")) &&
  isMul A (.n (val% «main_loop5» "s4#3")) (.n (val% «main_loop5» "pcs_opened")) (.n (val% «main_loop5» "xp")) &&
  isLoad A (.n (val% «main_loop5» "s4#2")) (.n (val% «main_loop5» "s4#3")) 1

theorem lp_ok : lpOk (coreProgram.getD idx% «main_loop5» default) = true := by decide +kernel

theorem lp_idx : coreProgram.find? fn_idx% «main_loop5» = some (coreProgram.getD idx% «main_loop5» default) :=
  find_of_idx

end
end LeanVM.Guest.B1.Main
