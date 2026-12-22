/-
  LeanVM.Guest.B1.Main.Loop4

  B1 for `main_loop6`, the children's statements' loop: its body checked by evaluation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.KernelLit
import LeanVM.Guest.Data.ValNames.main_loop6

/-!
# `main_loop6`: the children's statements

Child `c`, its three counts addresses of the memory (`assert_gpow`), its DA digest hinted at
`da_digests · c^2`, its three lists rebuilt (`child_claim_list_digest`, a leanPCS statement three cells an
entry), its statement's digest stored at `child_pi · c^2`: `l5Ok`, by evaluation. `main_loop7` checks its proof (`Loop5`). `l5Pre`,
`l5Tail`, `l5_body`: its body.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

def l5Ok (fn : Fn) : Bool :=
  let P := loopPre fn
  let A := atomsIn P
  loopShapeF fn fn_idx% «main_loop6» &&
  decide (fn.params.length = 17) &&
  isMul A (.n (val% «main_loop6» "base~0")) (.n (val% «main_loop6» "written")) (.n (val% «main_loop6» "xc")) &&
  isLoad A (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "base~0")) 0 &&
  isTouch A (.n (val% «main_loop6» "s6#0")) (.n (val% «main_loop6» "child_meta[0]")) &&
  isTouch A (.n (val% «main_loop6» "s7#0")) (.n (val% «main_loop6» "child_meta[1]")) &&
  isTouch A (.n (val% «main_loop6» "s8#0")) (.n (val% «main_loop6» "child_meta[2]")) &&
  isMul A (.n (val% «main_loop6» "nsub_g~0")) (.n (val% «main_loop6» "child_meta[0]")) (.n (val% «main_loop6» "child_meta[1]")) &&
  isMul A (.n (val% «main_loop6» "nsub_g")) (.n (val% «main_loop6» "nsub_g~0")) (.n (val% «main_loop6» "child_meta[2]")) &&
  hasCall P listFns5.childDigest [.n (val% «main_loop6» "lx_table"), .n (val% «main_loop6» "cover"), .n (val% «main_loop6» "base"), .n (val% «main_loop6» "lx_slots_g"), .n (val% «main_loop6» "child_meta[0]")] [.n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1")] &&
  isMul A (.n (val% «main_loop6» "cs_0~2")) (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "child_meta[0]")) &&
  hasCall P listFns5.childDigest [.n (val% «main_loop6» "lean_sphincs_table"), .n (val% «main_loop6» "sp_cover"), .n (val% «main_loop6» "cs_0~2"), .n (val% «main_loop6» "lean_sphincs_slots_g"), .n (val% «main_loop6» "child_meta[1]")] [.n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1")] &&
  isMul A (.n (val% «main_loop6» "cp_0~2")) (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "child_meta[0]")) &&
  isMul A (.n (val% «main_loop6» "cp_0~3")) (.n (val% «main_loop6» "cp_0~2")) (.n (val% «main_loop6» "child_meta[1]")) &&
  hasCall P listFns3.childDigest [.n (val% «main_loop6» "pc_table"), .n (val% «main_loop6» "pc_cover"), .n (val% «main_loop6» "cp_0~3"), .n (val% «main_loop6» "pc_slots_g"), .n (val% «main_loop6» "child_meta[2]")] [.n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1")] &&
  monoIs A (.n (val% «main_loop6» "carried")) (.n (val% «main_loop6» "child_carried")) (.n (val% «main_loop6» "xc")) 24 &&
  monoIs A (.n (val% «main_loop6» "child_da")) (.n (val% «main_loop6» "da_digests")) (.n (val% «main_loop6» "xc")) 2 &&
  isLoad A (.n (val% «main_loop6» "pi_0~2")) (.n (val% «main_loop6» "child_da")) 0 &&
  isLoad A (.n (val% «main_loop6» "pi_0~3")) (.n (val% «main_loop6» "child_da")) 1 &&
  hasCall P fn_idx% «statement_digest» [.n (val% «main_loop6» "iv_0"), .n (val% «main_loop6» "iv_1"), .n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1"), .n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1"), .n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1"), .n (val% «main_loop6» "pi_0~2"), .n (val% «main_loop6» "pi_0~3"), .n (val% «main_loop6» "carried")]
    [.n (val% «main_loop6» "pi_0"), .n (val% «main_loop6» "pi_1")] &&
  monoIs A (.n (val% «main_loop6» "s19#0")) (.n (val% «main_loop6» "child_pi")) (.n (val% «main_loop6» "xc")) 2 &&
  isLoad A (.n (val% «main_loop6» "pi_0")) (.n (val% «main_loop6» "s19#0")) 0 &&
  monoIs A (.n (val% «main_loop6» "s20#0")) (.n (val% «main_loop6» "child_pi")) (.n (val% «main_loop6» "xc")) 2 &&
  isLoad A (.n (val% «main_loop6» "pi_1")) (.n (val% «main_loop6» "s20#0")) 1 &&
  isMul A (.n (val% «main_loop6» "s21#0")) (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "nsub_g")) &&
  isMul A (.n (val% «main_loop6» "s21#1")) (.n (val% «main_loop6» "written")) (.n (val% «main_loop6» "xc")) &&
  isLoad A (.n (val% «main_loop6» "s21#0")) (.n (val% «main_loop6» "s21#1")) 1

theorem l5_ok : l5Ok (coreProgram.getD idx% «main_loop6» default) = true := by decide +kernel

theorem l5_idx : coreProgram.find? fn_idx% «main_loop6» = some (coreProgram.getD idx% «main_loop6» default) :=
  find_of_idx

/-- `main_loop6`'s statements before its tail call. -/
def l5Pre : List Stmt := [
    .atom (.mul (.n (val% «main_loop6» "base~0")) (.n (val% «main_loop6» "written")) (.n (val% «main_loop6» "xc"))),
    .atom (.load (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "base~0")) 0),
    .atom (.hint (.witness "child_meta" (.stack [.n (val% «main_loop6» "child_meta[0]"), .n (val% «main_loop6» "child_meta[1]"), .n (val% «main_loop6» "child_meta[2]")]))),
    .atom (.touch (.n (val% «main_loop6» "s6#0")) (.n (val% «main_loop6» "child_meta[0]"))),
    .atom (.touch (.n (val% «main_loop6» "s7#0")) (.n (val% «main_loop6» "child_meta[1]"))),
    .atom (.touch (.n (val% «main_loop6» "s8#0")) (.n (val% «main_loop6» "child_meta[2]"))),
    .atom (.mul (.n (val% «main_loop6» "nsub_g~0")) (.n (val% «main_loop6» "child_meta[0]")) (.n (val% «main_loop6» "child_meta[1]"))),
    .atom (.mul (.n (val% «main_loop6» "nsub_g")) (.n (val% «main_loop6» "nsub_g~0")) (.n (val% «main_loop6» "child_meta[2]"))),
    .call listFns5.childDigest [.n (val% «main_loop6» "lx_table"), .n (val% «main_loop6» "cover"), .n (val% «main_loop6» "base"), .n (val% «main_loop6» "lx_slots_g"), .n (val% «main_loop6» "child_meta[0]")] [.n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1")],
    .atom (.mul (.n (val% «main_loop6» "cs_0~2")) (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "child_meta[0]"))),
    .call listFns5.childDigest [.n (val% «main_loop6» "lean_sphincs_table"), .n (val% «main_loop6» "sp_cover"), .n (val% «main_loop6» "cs_0~2"), .n (val% «main_loop6» "lean_sphincs_slots_g"), .n (val% «main_loop6» "child_meta[1]")] [.n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1")],
    .atom (.mul (.n (val% «main_loop6» "cp_0~2")) (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "child_meta[0]"))),
    .atom (.mul (.n (val% «main_loop6» "cp_0~3")) (.n (val% «main_loop6» "cp_0~2")) (.n (val% «main_loop6» "child_meta[1]"))),
    .call listFns3.childDigest [.n (val% «main_loop6» "pc_table"), .n (val% «main_loop6» "pc_cover"), .n (val% «main_loop6» "cp_0~3"), .n (val% «main_loop6» "pc_slots_g"), .n (val% «main_loop6» "child_meta[2]")] [.n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1")],
    .atom (.mul (.n (val% «main_loop6» "carried~0")) (.n (val% «main_loop6» "xc")) (.n (val% «main_loop6» "xc"))),
    .atom (.mul (.n (val% «main_loop6» "carried~1")) (.n (val% «main_loop6» "carried~0")) (.n (val% «main_loop6» "xc"))),
    .atom (.mul (.n (val% «main_loop6» "carried~2")) (.n (val% «main_loop6» "carried~1")) (.n (val% «main_loop6» "carried~1"))),
    .atom (.mul (.n (val% «main_loop6» "carried~3")) (.n (val% «main_loop6» "carried~2")) (.n (val% «main_loop6» "carried~2"))),
    .atom (.mul (.n (val% «main_loop6» "carried~4")) (.n (val% «main_loop6» "carried~3")) (.n (val% «main_loop6» "carried~3"))),
    .atom (.mul (.n (val% «main_loop6» "carried")) (.n (val% «main_loop6» "child_carried")) (.n (val% «main_loop6» "carried~4"))),
    .atom (.hint (.witness "child_defer" (.heap (.n (val% «main_loop6» "carried")) 0 24))),
    .atom (.mul (.n (val% «main_loop6» "child_da~0")) (.n (val% «main_loop6» "xc")) (.n (val% «main_loop6» "xc"))),
    .atom (.mul (.n (val% «main_loop6» "child_da")) (.n (val% «main_loop6» "da_digests")) (.n (val% «main_loop6» "child_da~0"))),
    .atom (.hint (.witness "child_da" (.heap (.n (val% «main_loop6» "child_da")) 0 2))),
    .atom (.load (.n (val% «main_loop6» "pi_0~2")) (.n (val% «main_loop6» "child_da")) 0),
    .atom (.load (.n (val% «main_loop6» "pi_0~3")) (.n (val% «main_loop6» "child_da")) 1),
    .call fn_idx% «statement_digest» [.n (val% «main_loop6» "iv_0"), .n (val% «main_loop6» "iv_1"), .n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1"), .n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1"), .n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1"), .n (val% «main_loop6» "pi_0~2"), .n (val% «main_loop6» "pi_0~3"), .n (val% «main_loop6» "carried")]
      [.n (val% «main_loop6» "pi_0"), .n (val% «main_loop6» "pi_1")],
    .atom (.mul (.n (val% «main_loop6» "pi")) (.n (val% «main_loop6» "xc")) (.n (val% «main_loop6» "xc"))),
    .atom (.mul (.n (val% «main_loop6» "s19#0")) (.n (val% «main_loop6» "child_pi")) (.n (val% «main_loop6» "pi"))),
    .atom (.load (.n (val% «main_loop6» "pi_0")) (.n (val% «main_loop6» "s19#0")) 0),
    .atom (.mul (.n (val% «main_loop6» "s20#0")) (.n (val% «main_loop6» "child_pi")) (.n (val% «main_loop6» "pi"))),
    .atom (.load (.n (val% «main_loop6» "pi_1")) (.n (val% «main_loop6» "s20#0")) 1),
    .atom (.mul (.n (val% «main_loop6» "s21#0")) (.n (val% «main_loop6» "base")) (.n (val% «main_loop6» "nsub_g"))),
    .atom (.mul (.n (val% «main_loop6» "s21#1")) (.n (val% «main_loop6» "written")) (.n (val% «main_loop6» "xc"))),
    .atom (.load (.n (val% «main_loop6» "s21#0")) (.n (val% «main_loop6» "s21#1")) 1),
    .atom (.const (.n (val% «main_loop6» "s23#0")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop6» "s23#1")) (.n (val% «main_loop6» "xc")) (.n (val% «main_loop6» "s23#0"))),
    .atom (.add (.n (val% «main_loop6» "s23#2")) (.n (val% «main_loop6» "s23#1")) (.n (val% «main_loop6» "bound"))),
    .atom (.const (.n (val% «main_loop6» "s23#3")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop6» "s23#4")) (.n (val% «main_loop6» "xc")) (.n (val% «main_loop6» "s23#3")))]

/-- `main_loop6`'s tail call. -/
def l5Tail : Stmt :=
  .callIf (.n (val% «main_loop6» "s23#2")) fn_idx% «main_loop6»
    [.n (val% «main_loop6» "s23#4"), .n (val% «main_loop6» "bound"), .n (val% «main_loop6» "written"), .n (val% «main_loop6» "lx_table"), .n (val% «main_loop6» "cover"), .n (val% «main_loop6» "lx_slots_g"), .n (val% «main_loop6» "lean_sphincs_table"), .n (val% «main_loop6» "sp_cover"), .n (val% «main_loop6» "lean_sphincs_slots_g"), .n (val% «main_loop6» "pc_table"), .n (val% «main_loop6» "pc_cover"), .n (val% «main_loop6» "pc_slots_g"), .n (val% «main_loop6» "child_carried"), .n (val% «main_loop6» "da_digests"), .n (val% «main_loop6» "iv_0"), .n (val% «main_loop6» "iv_1"), .n (val% «main_loop6» "child_pi")]

kernel_rfl l5_body :
    Fn.body (coreProgram.getD idx% «main_loop6» default) = l5Pre ++ [l5Tail, .ret []]

end
end LeanVM.Guest.B1.Main
