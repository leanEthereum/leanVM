/-
  LeanVM.Guest.B1.LeanPcs.MergeBody

  The bodies of `merge_lean_pcs_statements` and its loop over the claim hashes, as templates.
-/

module

public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.B1.LeanPcs.LevelBody
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«merge_lean_pcs_statements»
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl

/-!
# The bodies of a merge of two leanPCS statements

Each function is one template, a list of statements on its values in the compiler's numbering,
equal to its core IR by a kernel check (`FnIs`): `mergeBody` (`merge_lean_pcs_statements`), with
its two inputs alike (`mergeInputT`), and `mergeLoopBody` (its loop over the claim hashes). The
proofs cite a value by its name in `scripts/val-names/names.tsv` (`mgHl`, `mgA`, …), never by
number.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.B1.Digest (markE)

@[expose] public section

/-! ## The values the proofs name -/

/-- `merge_lean_pcs_statements`' parameters: the merged statement's slot, the leanPCS region
`table`, the offset of its last slot `last_g`, the children's first mark over `MARK` and the
tables. -/
abbrev mgSlot : V := .n (val% «merge_lean_pcs_statements» "slot")
abbrev mgTable : V := .n (val% «merge_lean_pcs_statements» "table")
abbrev mgLastG : V := .n (val% «merge_lean_pcs_statements» "last_g")
abbrev mgMarks : V := .n (val% «merge_lean_pcs_statements» "child_marks")
abbrev mgTabs : V := .n (val% «merge_lean_pcs_statements» "tabs")

/-- Its hinted counts `g^(a - 1)` and `g^(b - 1)`, and the hashes' buffer `hl`. -/
abbrev mgA : V := .n (val% «merge_lean_pcs_statements» "m[0]")
abbrev mgB : V := .n (val% «merge_lean_pcs_statements» "m[1]")
abbrev mgHl : V := .n (val% «merge_lean_pcs_statements» "hl")

/-! ## `merge_lean_pcs_statements` -/

/-- **An input of a merge** (`leanPcsMergeInput`, inlined), at the offset `o` and the hinted mark
`mk`, its values from `b` on, of the hashes at `h` and the count `g^(k - 1)` at `s`:
`log o ≤ log last_g` (`rangeCheck`, `k = last_g`), the slot `table · o` (`b + 3`),
`log child_marks ≤ log mk`, the mark cell `MARK · mk` (`b + 8`) stored at the slot's cell
`CLAIM_CELLS`, and the statement of the hashes written over the slot's cells. -/
def mergeInputT (o b h s mk : ℕ) : List Stmt :=
  [.atom (.rangeCheck (.n o) (.n b) (.n (b + 1)) (.n (b + 2)) (.n 2)),
    .atom (.mul (.n (b + 3)) (.n 1) (.n o)),
    .atom (.rangeCheck (.n 3) (.n (b + 4)) (.n (b + 5)) (.n (b + 6)) (.n mk)),
    .atom (.const (.n (b + 7)) markE), .atom (.mul (.n (b + 8)) (.n (b + 7)) (.n mk)),
    .atom (.load (.n (b + 8)) (.n (b + 3)) 5),
    .call fn_idx% «lean_pcs_statement» [.n h, .n (b + 3), .n s, .n 4] []]

/-- **`merge_lean_pcs_statements(slot, table, last_g, child_marks, tabs)`**: `m` hinted (the
values `5` to `10`), `m[0]` and `m[1]` range checked below `LEAN_PCS_MAX_CLAIMS`,
`both = m[0] · m[1] · g` (`21`) likewise, `n_claims = both · g` (`27`), the hashes' buffer `hl`
(`31`) of `n_claims^5` words, the loop over the hashes from `g^0`, the second statement's hashes
`hl · (m[0] · g)^5` (`40`), the two inputs, and the merged statement's hash over the slot. -/
def mergeBody : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_merge" (.stack [.n 5, .n 6, .n 7, .n 8, .n 9, .n 10])))] ⧺
  rcT 5 11 (guest_const% LEAN_PCS_MAX_CLAIMS) ⧺ rcT 6 15 (guest_const% LEAN_PCS_MAX_CLAIMS) ⧺
  [.atom (.mul (.n 19) (.n 5) (.n 6)), .atom (.const (.n 20) (word 2 0)),
    .atom (.mul (.n 21) (.n 19) (.n 20))] ⧺ rcT 21 22 (guest_const% LEAN_PCS_MAX_CLAIMS) ⧺
  [.atom (.const (.n 26) (word 2 0)), .atom (.mul (.n 27) (.n 21) (.n 26)),
    .atom (.mul (.n 28) (.n 27) (.n 27)), .atom (.mul (.n 29) (.n 28) (.n 28)),
    .atom (.mul (.n 30) (.n 29) (.n 27)), .atom (.hint (.allocDyn (.n 31) (.n 30))),
    .atom (.const (.n 32) (word 1 0)), .atom (.add (.n 33) (.n 32) (.n 27)),
    .atom (.const (.n 34) (word 1 0)),
    .callIf (.n 33) fn_idx% «merge_lean_pcs_statements_loop0» [.n 34, .n 27, .n 31],
    .atom (.const (.n 35) (word 2 0)), .atom (.mul (.n 36) (.n 5) (.n 35)),
    .atom (.mul (.n 37) (.n 36) (.n 36)), .atom (.mul (.n 38) (.n 37) (.n 37)),
    .atom (.mul (.n 39) (.n 38) (.n 36)), .atom (.mul (.n 40) (.n 31) (.n 39))] ⧺
  mergeInputT 7 41 31 5 9 ⧺ mergeInputT 8 50 40 6 10 ⧺
  [.call fn_idx% «lean_pcs_statement» [.n 31, .n 0, .n 21, .n 4] [], .ret []]

theorem merge_body : FnIs fn_idx% «merge_lean_pcs_statements» (osParams 5) mergeBody :=
  ⟨_, find% «merge_lean_pcs_statements», rfl, by kernel_rfl⟩

/-- **The loop over the claim hashes**, at the counter `xc` (the value `0`), of `bound` hashes in
all, at `hl`: the hash's five lanes hinted (`3` to `7`), each in `K`, stored at `hl · xc^5`
(`11`), then the next iteration unless `xc · g = bound`. -/
def mergeLoopBody : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_merge_hashes" (.stack [.n 3, .n 4, .n 5, .n 6, .n 7]))),
    .atom (.assertInK (.n 3) (.n 4)), .atom (.assertInK (.n 5) (.n 6)),
    .atom (.assertInK (.n 7) (.n 7)),
    .atom (.mul (.n 8) (.n 0) (.n 0)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 9) (.n 0)), .atom (.mul (.n 11) (.n 2) (.n 10)),
    .atom (.load (.n 3) (.n 11) 0), .atom (.load (.n 4) (.n 11) 1), .atom (.load (.n 5) (.n 11) 2),
    .atom (.load (.n 6) (.n 11) 3), .atom (.load (.n 7) (.n 11) 4),
    .atom (.const (.n 12) (word 2 0)), .atom (.mul (.n 13) (.n 0) (.n 12)),
    .atom (.add (.n 14) (.n 13) (.n 1)), .atom (.const (.n 15) (word 2 0)),
    .atom (.mul (.n 16) (.n 0) (.n 15)),
    .callIf (.n 14) fn_idx% «merge_lean_pcs_statements_loop0» [.n 16, .n 1, .n 2], .ret []]

theorem mergeLoop_body : FnIs fn_idx% «merge_lean_pcs_statements_loop0» (osParams 3) mergeLoopBody :=
  ⟨_, find% «merge_lean_pcs_statements_loop0», rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.LeanPcs
