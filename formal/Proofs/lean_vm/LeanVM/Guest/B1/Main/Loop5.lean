/-
  LeanVM.Guest.B1.Main.Loop5

  B1 for `main_loop5`, the children's proofs' loop: its body checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop5

/-!
# `main_loop5`: the children's proofs

Child `c`, its statement's digest read back from `child_pi · c^2` (where `main_loop4` stored it),
its proof checked against it (`verify_sub`), its fresh claim at `child_fresh · c^24`: `l6Ok`, by
evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.B1.Digest

@[expose] public section

def l6Ok (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn fn_idx% «main_loop5» &&
  decide (fn.params.length = 7) &&
  monoIs A (.n (val% «main_loop5» "s1#0")) (.n (val% «main_loop5» "child_pi")) (.n (val% «main_loop5» "xc")) 2 &&
  isLoad A (.n (val% «main_loop5» "s1#1")) (.n (val% «main_loop5» "s1#0")) 0 &&
  monoIs A (.n (val% «main_loop5» "s1#2")) (.n (val% «main_loop5» "child_pi")) (.n (val% «main_loop5» "xc")) 2 &&
  isLoad A (.n (val% «main_loop5» "s1#3")) (.n (val% «main_loop5» "s1#2")) 1 &&
  monoIs A (.n (val% «main_loop5» "s1#9")) (.n (val% «main_loop5» "child_fresh")) (.n (val% «main_loop5» "xc")) 24 &&
  hasCall P fn_idx% «verify_sub» [.n (val% «main_loop5» "s1#1"), .n (val% «main_loop5» "s1#3"), .n (val% «main_loop5» "iv_0"), .n (val% «main_loop5» "iv_1"), .n (val% «main_loop5» "g_squares"), .n (val% «main_loop5» "s1#9")] []

theorem l6_ok : l6Ok (coreProgram.getD idx% «main_loop5» default) = true := by decide +kernel

theorem l6_idx : coreProgram.find? fn_idx% «main_loop5» = some (coreProgram.getD idx% «main_loop5» default) :=
  find_of_idx

end
end LeanVM.Guest.B1.Main
