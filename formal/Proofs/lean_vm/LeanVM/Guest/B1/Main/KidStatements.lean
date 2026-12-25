/-
  LeanVM.Guest.B1.Main.KidStatements

  B1 for `main_loop7`, the children's statements' loop: its body checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.KernelLit
import LeanVM.Guest.Data.ValNames.main_loop7

/-!
# `main_loop7`: the children's statements

Child `c`, its three counts addresses of the memory (`assert_gpow`), its DA digest hinted at
`da_digests · c^2`, its three lists rebuilt (`child_claim_list_digest`), its statement's digest stored at `child_pi · c^2`: `kidStOk`, by evaluation. `main_loop8` checks its proof (`KidProofs`). `kidStPre`, `kidStTail`, `kidSt_body`: its body.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

def kidStOk (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn fn_idx% «main_loop7» &&
  decide (fn.params.length = 17) &&
  isMul A (.n (val% «main_loop7» "base~0")) (.n (val% «main_loop7» "written")) (.n (val% «main_loop7» "xc")) &&
  isLoad A (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "base~0")) 0 &&
  isTouch A (.n (val% «main_loop7» "s6#0")) (.n (val% «main_loop7» "child_meta[0]")) &&
  isTouch A (.n (val% «main_loop7» "s7#0")) (.n (val% «main_loop7» "child_meta[1]")) &&
  isTouch A (.n (val% «main_loop7» "s8#0")) (.n (val% «main_loop7» "child_meta[2]")) &&
  isMul A (.n (val% «main_loop7» "nsub_g~0")) (.n (val% «main_loop7» "child_meta[0]")) (.n (val% «main_loop7» "child_meta[1]")) &&
  isMul A (.n (val% «main_loop7» "nsub_g")) (.n (val% «main_loop7» "nsub_g~0")) (.n (val% «main_loop7» "child_meta[2]")) &&
  hasCall P fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "lx_table"), .n (val% «main_loop7» "cover"), .n (val% «main_loop7» "base"), .n (val% «main_loop7» "lx_slots_g"), .n (val% «main_loop7» "child_meta[0]")] [.n (val% «main_loop7» "cx_0"), .n (val% «main_loop7» "cx_1")] &&
  isMul A (.n (val% «main_loop7» "cs_0~2")) (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "child_meta[0]")) &&
  hasCall P fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "lean_sphincs_table"), .n (val% «main_loop7» "sp_cover"), .n (val% «main_loop7» "cs_0~2"), .n (val% «main_loop7» "lean_sphincs_slots_g"), .n (val% «main_loop7» "child_meta[1]")] [.n (val% «main_loop7» "cs_0"), .n (val% «main_loop7» "cs_1")] &&
  isMul A (.n (val% «main_loop7» "cp_0~2")) (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "child_meta[0]")) &&
  isMul A (.n (val% «main_loop7» "cp_0~3")) (.n (val% «main_loop7» "cp_0~2")) (.n (val% «main_loop7» "child_meta[1]")) &&
  hasCall P fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "pc_table"), .n (val% «main_loop7» "pc_cover"), .n (val% «main_loop7» "cp_0~3"), .n (val% «main_loop7» "pc_slots_g"), .n (val% «main_loop7» "child_meta[2]")] [.n (val% «main_loop7» "cp_0"), .n (val% «main_loop7» "cp_1")] &&
  monoIs A (.n (val% «main_loop7» "carried")) (.n (val% «main_loop7» "child_carried")) (.n (val% «main_loop7» "xc")) 24 &&
  monoIs A (.n (val% «main_loop7» "child_da")) (.n (val% «main_loop7» "da_digests")) (.n (val% «main_loop7» "xc")) 2 &&
  isLoad A (.n (val% «main_loop7» "pi_0~2")) (.n (val% «main_loop7» "child_da")) 0 &&
  isLoad A (.n (val% «main_loop7» "pi_0~3")) (.n (val% «main_loop7» "child_da")) 1 &&
  hasCall P fn_idx% «statement_digest» [.n (val% «main_loop7» "iv_0"), .n (val% «main_loop7» "iv_1"), .n (val% «main_loop7» "cx_0"), .n (val% «main_loop7» "cx_1"), .n (val% «main_loop7» "cs_0"), .n (val% «main_loop7» "cs_1"), .n (val% «main_loop7» "cp_0"), .n (val% «main_loop7» "cp_1"), .n (val% «main_loop7» "pi_0~2"), .n (val% «main_loop7» "pi_0~3"), .n (val% «main_loop7» "carried")]
    [.n (val% «main_loop7» "pi_0"), .n (val% «main_loop7» "pi_1")] &&
  monoIs A (.n (val% «main_loop7» "s19#0")) (.n (val% «main_loop7» "child_pi")) (.n (val% «main_loop7» "xc")) 2 &&
  isLoad A (.n (val% «main_loop7» "pi_0")) (.n (val% «main_loop7» "s19#0")) 0 &&
  monoIs A (.n (val% «main_loop7» "s20#0")) (.n (val% «main_loop7» "child_pi")) (.n (val% «main_loop7» "xc")) 2 &&
  isLoad A (.n (val% «main_loop7» "pi_1")) (.n (val% «main_loop7» "s20#0")) 1 &&
  isMul A (.n (val% «main_loop7» "s21#0")) (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "nsub_g")) &&
  isMul A (.n (val% «main_loop7» "s21#1")) (.n (val% «main_loop7» "written")) (.n (val% «main_loop7» "xc")) &&
  isLoad A (.n (val% «main_loop7» "s21#0")) (.n (val% «main_loop7» "s21#1")) 1

theorem kidSt_ok : kidStOk fn% «main_loop7» = true := by decide +kernel

theorem kidSt_idx : coreProgram.find? fn_idx% «main_loop7» = some fn% «main_loop7» :=
  find% «main_loop7»

/-- `main_loop7`'s statements before its tail call. -/
def kidStPre : List Stmt := [
    .atom (.mul (.n (val% «main_loop7» "base~0")) (.n (val% «main_loop7» "written")) (.n (val% «main_loop7» "xc"))),
    .atom (.load (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "base~0")) 0),
    .atom (.hint (.witness "child_meta" (.stack [.n (val% «main_loop7» "child_meta[0]"), .n (val% «main_loop7» "child_meta[1]"), .n (val% «main_loop7» "child_meta[2]")]))),
    .atom (.touch (.n (val% «main_loop7» "s6#0")) (.n (val% «main_loop7» "child_meta[0]"))),
    .atom (.touch (.n (val% «main_loop7» "s7#0")) (.n (val% «main_loop7» "child_meta[1]"))),
    .atom (.touch (.n (val% «main_loop7» "s8#0")) (.n (val% «main_loop7» "child_meta[2]"))),
    .atom (.mul (.n (val% «main_loop7» "nsub_g~0")) (.n (val% «main_loop7» "child_meta[0]")) (.n (val% «main_loop7» "child_meta[1]"))),
    .atom (.mul (.n (val% «main_loop7» "nsub_g")) (.n (val% «main_loop7» "nsub_g~0")) (.n (val% «main_loop7» "child_meta[2]"))),
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "lx_table"), .n (val% «main_loop7» "cover"), .n (val% «main_loop7» "base"), .n (val% «main_loop7» "lx_slots_g"), .n (val% «main_loop7» "child_meta[0]")] [.n (val% «main_loop7» "cx_0"), .n (val% «main_loop7» "cx_1")],
    .atom (.mul (.n (val% «main_loop7» "cs_0~2")) (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "child_meta[0]"))),
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "lean_sphincs_table"), .n (val% «main_loop7» "sp_cover"), .n (val% «main_loop7» "cs_0~2"), .n (val% «main_loop7» "lean_sphincs_slots_g"), .n (val% «main_loop7» "child_meta[1]")] [.n (val% «main_loop7» "cs_0"), .n (val% «main_loop7» "cs_1")],
    .atom (.mul (.n (val% «main_loop7» "cp_0~2")) (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "child_meta[0]"))),
    .atom (.mul (.n (val% «main_loop7» "cp_0~3")) (.n (val% «main_loop7» "cp_0~2")) (.n (val% «main_loop7» "child_meta[1]"))),
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "pc_table"), .n (val% «main_loop7» "pc_cover"), .n (val% «main_loop7» "cp_0~3"), .n (val% «main_loop7» "pc_slots_g"), .n (val% «main_loop7» "child_meta[2]")] [.n (val% «main_loop7» "cp_0"), .n (val% «main_loop7» "cp_1")],
    .atom (.mul (.n (val% «main_loop7» "carried~0")) (.n (val% «main_loop7» "xc")) (.n (val% «main_loop7» "xc"))),
    .atom (.mul (.n (val% «main_loop7» "carried~1")) (.n (val% «main_loop7» "carried~0")) (.n (val% «main_loop7» "xc"))),
    .atom (.mul (.n (val% «main_loop7» "carried~2")) (.n (val% «main_loop7» "carried~1")) (.n (val% «main_loop7» "carried~1"))),
    .atom (.mul (.n (val% «main_loop7» "carried~3")) (.n (val% «main_loop7» "carried~2")) (.n (val% «main_loop7» "carried~2"))),
    .atom (.mul (.n (val% «main_loop7» "carried~4")) (.n (val% «main_loop7» "carried~3")) (.n (val% «main_loop7» "carried~3"))),
    .atom (.mul (.n (val% «main_loop7» "carried")) (.n (val% «main_loop7» "child_carried")) (.n (val% «main_loop7» "carried~4"))),
    .atom (.hint (.witness "child_defer" (.heap (.n (val% «main_loop7» "carried")) 0 24))),
    .atom (.mul (.n (val% «main_loop7» "child_da~0")) (.n (val% «main_loop7» "xc")) (.n (val% «main_loop7» "xc"))),
    .atom (.mul (.n (val% «main_loop7» "child_da")) (.n (val% «main_loop7» "da_digests")) (.n (val% «main_loop7» "child_da~0"))),
    .atom (.hint (.witness "child_da" (.heap (.n (val% «main_loop7» "child_da")) 0 2))),
    .atom (.load (.n (val% «main_loop7» "pi_0~2")) (.n (val% «main_loop7» "child_da")) 0),
    .atom (.load (.n (val% «main_loop7» "pi_0~3")) (.n (val% «main_loop7» "child_da")) 1),
    .call fn_idx% «statement_digest» [.n (val% «main_loop7» "iv_0"), .n (val% «main_loop7» "iv_1"), .n (val% «main_loop7» "cx_0"), .n (val% «main_loop7» "cx_1"), .n (val% «main_loop7» "cs_0"), .n (val% «main_loop7» "cs_1"), .n (val% «main_loop7» "cp_0"), .n (val% «main_loop7» "cp_1"), .n (val% «main_loop7» "pi_0~2"), .n (val% «main_loop7» "pi_0~3"), .n (val% «main_loop7» "carried")]
      [.n (val% «main_loop7» "pi_0"), .n (val% «main_loop7» "pi_1")],
    .atom (.mul (.n (val% «main_loop7» "pi")) (.n (val% «main_loop7» "xc")) (.n (val% «main_loop7» "xc"))),
    .atom (.mul (.n (val% «main_loop7» "s19#0")) (.n (val% «main_loop7» "child_pi")) (.n (val% «main_loop7» "pi"))),
    .atom (.load (.n (val% «main_loop7» "pi_0")) (.n (val% «main_loop7» "s19#0")) 0),
    .atom (.mul (.n (val% «main_loop7» "s20#0")) (.n (val% «main_loop7» "child_pi")) (.n (val% «main_loop7» "pi"))),
    .atom (.load (.n (val% «main_loop7» "pi_1")) (.n (val% «main_loop7» "s20#0")) 1),
    .atom (.mul (.n (val% «main_loop7» "s21#0")) (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "nsub_g"))),
    .atom (.mul (.n (val% «main_loop7» "s21#1")) (.n (val% «main_loop7» "written")) (.n (val% «main_loop7» "xc"))),
    .atom (.load (.n (val% «main_loop7» "s21#0")) (.n (val% «main_loop7» "s21#1")) 1),
    .atom (.const (.n (val% «main_loop7» "s23#0")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop7» "s23#1")) (.n (val% «main_loop7» "xc")) (.n (val% «main_loop7» "s23#0"))),
    .atom (.add (.n (val% «main_loop7» "s23#2")) (.n (val% «main_loop7» "s23#1")) (.n (val% «main_loop7» "bound"))),
    .atom (.const (.n (val% «main_loop7» "s23#3")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop7» "s23#4")) (.n (val% «main_loop7» "xc")) (.n (val% «main_loop7» "s23#3")))]

/-- `main_loop7`'s tail call. -/
def kidStTail : Stmt :=
  .callIf (.n (val% «main_loop7» "s23#2")) fn_idx% «main_loop7»
    [.n (val% «main_loop7» "s23#4"), .n (val% «main_loop7» "bound"), .n (val% «main_loop7» "written"), .n (val% «main_loop7» "lx_table"), .n (val% «main_loop7» "cover"), .n (val% «main_loop7» "lx_slots_g"), .n (val% «main_loop7» "lean_sphincs_table"), .n (val% «main_loop7» "sp_cover"), .n (val% «main_loop7» "lean_sphincs_slots_g"), .n (val% «main_loop7» "pc_table"), .n (val% «main_loop7» "pc_cover"), .n (val% «main_loop7» "pc_slots_g"), .n (val% «main_loop7» "child_carried"), .n (val% «main_loop7» "da_digests"), .n (val% «main_loop7» "iv_0"), .n (val% «main_loop7» "iv_1"), .n (val% «main_loop7» "child_pi")]

kernel_rfl kidSt_body :
    Fn.body fn% «main_loop7» = kidStPre ++ [kidStTail, .ret []]

end
end LeanVM.Guest.B1.Main
