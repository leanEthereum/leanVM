/-
  LeanVM.Guest.B1.Main.Loop4

  B1 for `main_loop4`, the children's loop: its body checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# `main_loop4`: the children

Child `c`, its two counts addresses of the memory (`assert_gpow`), its DA digest hinted at
`da_digests · c^2`, its claim lists rebuilt (`child_claim_list_digest`), its statement's digest
and its proof checked (`verify_sub`): `l5Ok`, by evaluation.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

def l5Ok (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn fn_idx% «main_loop4» &&
  decide (fn.params.length = 16) &&
  isMul A (.n (val% «main_loop4» "base~0")) (.n (val% «main_loop4» "written")) (.n (val% «main_loop4» "xc")) &&
  isLoad A (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "base~0")) 0 &&
  isTouch A (.n (val% «main_loop4» "s5#0")) (.n (val% «main_loop4» "child_meta[0]")) &&
  isTouch A (.n (val% «main_loop4» "s6#0")) (.n (val% «main_loop4» "child_meta[1]")) &&
  isMul A (.n (val% «main_loop4» "nsub_g")) (.n (val% «main_loop4» "child_meta[0]")) (.n (val% «main_loop4» "child_meta[1]")) &&
  hasCall P fn_idx% «child_claim_list_digest» [.n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "base"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "child_meta[0]")] [.n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1")] &&
  isMul A (.n (val% «main_loop4» "cs_0~2")) (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "child_meta[0]")) &&
  hasCall P fn_idx% «child_claim_list_digest» [.n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "cs_0~2"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_meta[1]")] [.n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1")] &&
  monoIs A (.n (val% «main_loop4» "carried")) (.n (val% «main_loop4» "child_carried")) (.n (val% «main_loop4» "xc")) 24 &&
  monoIs A (.n (val% «main_loop4» "child_da")) (.n (val% «main_loop4» "da_digests")) (.n (val% «main_loop4» "xc")) 2 &&
  isLoad A (.n (val% «main_loop4» "pi_0~2")) (.n (val% «main_loop4» "child_da")) 0 &&
  isLoad A (.n (val% «main_loop4» "pi_0~3")) (.n (val% «main_loop4» "child_da")) 1 &&
  hasCall P fn_idx% «statement_digest» [.n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1"), .n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1"), .n (val% «main_loop4» "pi_0~2"), .n (val% «main_loop4» "pi_0~3"), .n (val% «main_loop4» "carried")]
    [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1")] &&
  monoIs A (.n (val% «main_loop4» "s16#0")) (.n (val% «main_loop4» "child_pi")) (.n (val% «main_loop4» "xc")) 2 &&
  isLoad A (.n (val% «main_loop4» "pi_0")) (.n (val% «main_loop4» "s16#0")) 0 &&
  monoIs A (.n (val% «main_loop4» "s17#0")) (.n (val% «main_loop4» "child_pi")) (.n (val% «main_loop4» "xc")) 2 &&
  isLoad A (.n (val% «main_loop4» "pi_1")) (.n (val% «main_loop4» "s17#0")) 1 &&
  monoIs A (.n (val% «main_loop4» "s18#5")) (.n (val% «main_loop4» "child_fresh")) (.n (val% «main_loop4» "xc")) 24 &&
  hasCall P fn_idx% «verify_sub» [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1"), .n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "s18#5")] [] &&
  isMul A (.n (val% «main_loop4» "s19#0")) (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "nsub_g")) &&
  isMul A (.n (val% «main_loop4» "s19#1")) (.n (val% «main_loop4» "written")) (.n (val% «main_loop4» "xc")) &&
  isLoad A (.n (val% «main_loop4» "s19#0")) (.n (val% «main_loop4» "s19#1")) 1

theorem l5_ok : l5Ok (coreProgram.getD idx% «main_loop4» default) = true := by decide +kernel

theorem l5_idx : coreProgram.find? fn_idx% «main_loop4» = some (coreProgram.getD idx% «main_loop4» default) :=
  find_of_idx

end
end LeanVM.Guest.B1.Main
