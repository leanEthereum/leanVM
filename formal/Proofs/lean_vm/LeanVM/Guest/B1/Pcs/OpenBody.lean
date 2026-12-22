/-
  LeanVM.Guest.B1.Pcs.OpenBody

  The bodies of `verify_lean_pcs_statement`, `pcs_claim_opening`, `pcs_open` and their loops, as
  templates.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelBody
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Eq.MeaningP
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.StmtsAppend
import LeanVM.KernelRfl

/-!
# The statement's, a claim's and an opening's bodies

Each function of the assembly is one template, a list of statements on its values in the
compiler's numbering, equal to its core IR by a kernel check (`FnIs`):

* `stmtBody`, `stmtLoopBody`: `verify_lean_pcs_statement` and its loop over the claims;
* `claimOpeningBody`: `pcs_claim_opening`;
* `openBody`, in its parts (`openHead`, `openSeed`, `openRecord`, `openLevels`, `openGlued`,
  `openClose`), `openLoop0Body`, `openLoop1Body`: `pcs_open`, its loop over the levels between the
  first and the final one, and its loop over the glued weights;
* `shapeFns`, `plusOneArms`: the arms of `pcs_open`'s two dispatches on the size.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

/-! ## The dispatches' arms -/

/-- `pcs_shape`'s specializations, by the size from `PCS_MIN_VARIABLES`. -/
def shapeFns : List FnId :=
  [fn_idx% «pcs_shape__L0», fn_idx% «pcs_shape__L1», fn_idx% «pcs_shape__L2»,
    fn_idx% «pcs_shape__L3», fn_idx% «pcs_shape__L4», fn_idx% «pcs_shape__L5»,
    fn_idx% «pcs_shape__L6», fn_idx% «pcs_shape__L7», fn_idx% «pcs_shape__L8»,
    fn_idx% «pcs_shape__L9», fn_idx% «pcs_shape__L10», fn_idx% «pcs_shape__L11»,
    fn_idx% «pcs_shape__L12», fn_idx% «pcs_shape__L13», fn_idx% «pcs_shape__L14»,
    fn_idx% «pcs_shape__L15», fn_idx% «pcs_shape__L16»]

/-- `plus_one_run`'s specializations of `pcs_open`, by the size from `PCS_MIN_VARIABLES`. -/
def plusOneArms : List FnId :=
  (List.range pcsNSizes).map fun i ↦ plusOneRunNames.getD (pcsMinVars + i) 0

/-! ## `verify_lean_pcs_statement` -/

/-- **`verify_lean_pcs_statement(slot, tabs)`**: `last = g^(k - 1)` hinted (the value `2`) and
range checked below `PCS_MAX_CLAIMS`, the hashes' buffer `hl` (`7`), `n_claims = last · g` (`9`),
the loop over the claims from `g^0`, the statement's hash, and `n_claims` returned. -/
def stmtBody : List Stmt :=
  [.atom (.hint (.witness "pcs_claims" (.stack [.n 2])))] ⧺ rcT 2 3 pcsMaxClaims ⧺
  [.atom (.hint (.alloc (.n 7) (5 * pcsMaxClaims))),
    .atom (.const (.n 8) (word 2 0)), .atom (.mul (.n 9) (.n 2) (.n 8)),
    .atom (.const (.n 10) (word 1 0)), .atom (.add (.n 11) (.n 10) (.n 9)),
    .atom (.const (.n 12) (word 1 0)),
    .callIf (.n 11) fn_idx% «verify_lean_pcs_statement_loop0» [.n 12, .n 9, .n 7, .n 1],
    .call fn_idx% «pcs_statement» [.n 7, .n 0, .n 2] [],
    .atom (.copy (.n 13) (.n 9)), .ret [.n 13]]

theorem stmt_body : FnIs fn_idx% «verify_lean_pcs_statement» (osParams 2) stmtBody :=
  ⟨_, find% «verify_lean_pcs_statement», rfl, by kernel_rfl⟩

/-- **The loop over a statement's claims**, at the counter `xc` (the value `0`): the claim at
`hl · xc^5`, then the next iteration unless `xc · g = n_claims`. -/
def stmtLoopBody : List Stmt :=
  [.atom (.mul (.n 4) (.n 0) (.n 0)), .atom (.mul (.n 5) (.n 4) (.n 4)),
    .atom (.mul (.n 6) (.n 5) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .call fn_idx% «pcs_claim_opening» [.n 7, .n 3] [],
    .atom (.const (.n 8) (word 2 0)), .atom (.mul (.n 9) (.n 0) (.n 8)),
    .atom (.add (.n 10) (.n 9) (.n 1)), .atom (.const (.n 11) (word 2 0)),
    .atom (.mul (.n 12) (.n 0) (.n 11)),
    .callIf (.n 10) fn_idx% «verify_lean_pcs_statement_loop0» [.n 12, .n 1, .n 2, .n 3],
    .ret []]

theorem stmtLoop_body :
    FnIs fn_idx% «verify_lean_pcs_statement_loop0» (osParams 4) stmtLoopBody :=
  ⟨_, find% «verify_lean_pcs_statement_loop0», rfl, by kernel_rfl⟩

/-! ## `pcs_claim_opening` -/

/-- **`pcs_claim_opening(hl, tabs)`**: `nsel` hinted (the value `2`) and range checked below
`PCS_N_SIZES`, the buffers `point` (`7`), `oodp` (`8`), `crec` (`9`), the claim read and hashed,
its hash's five lanes copied to `hl`, and its opening verified. -/
def claimOpeningBody : List Stmt :=
  [.atom (.hint (.witness "pcs_n" (.stack [.n 2])))] ⧺ rcT 2 3 pcsNSizes ⧺
  [.atom (.hint (.alloc (.n 7) pcsMaxVars)), .atom (.hint (.alloc (.n 8) pcsMaxVars)),
    .atom (.hint (.alloc (.n 9) pcsClaimRec)),
    .call fn_idx% «pcs_claim» [.n 2, .n 1, .n 7, .n 8, .n 9] [],
    .atom (.load (.n 10) (.n 9) 10), .atom (.load (.n 10) (.n 0) 0),
    .atom (.load (.n 11) (.n 9) 11), .atom (.load (.n 11) (.n 0) 1),
    .atom (.load (.n 12) (.n 9) 12), .atom (.load (.n 12) (.n 0) 2),
    .atom (.load (.n 13) (.n 9) 13), .atom (.load (.n 13) (.n 0) 3),
    .atom (.load (.n 14) (.n 9) 14), .atom (.load (.n 14) (.n 0) 4),
    .call fn_idx% «pcs_open» [.n 2, .n 9, .n 7, .n 8, .n 1] [], .ret []]

theorem claimOpening_body : FnIs fn_idx% «pcs_claim_opening» (osParams 2) claimOpeningBody :=
  ⟨_, find% «pcs_claim_opening», rfl, by kernel_rfl⟩

/-! ## `pcs_open` -/

/-- **The opening's head**: its buffers `shape` (`5`), `stream` (`6`), `pt` (`7`), `pt1` (`8`),
`chain` (`9`), `acc` (`10`), `eqc` (`11`), the range check of `nsel`, the shape record written, and
the scalars hinted. -/
def openHead : List Stmt :=
  [.atom (.hint (.alloc (.n 5) (pcsHead + pcsLs * pcsMaxLevels))),
    .atom (.hint (.alloc (.n 6) pcsStreamCap)),
    .atom (.hint (.alloc (.n 7) pcsMaxVars)), .atom (.hint (.alloc (.n 8) pcsMaxVars)),
    .atom (.hint (.alloc (.n 9) (pcsLv * (pcsMaxLevels + 1)))),
    .atom (.hint (.alloc (.n 10) (2 * pcsMaxLevels))),
    .atom (.hint (.alloc (.n 11) (4 * (pcsMaxVars + 1))))] ⧺ rcT 0 12 pcsNSizes ⧺
  [.dispatch (.n 0) shapeFns [.n 5] [.n 16],
    .atom (.hint (.witness "pcs_stream" (.heap (.n 6) 0 pcsStreamCap)))]

/-- The seed's permutation's read values: the seed's three cells, then zeros. -/
abbrev openSeedIns : List V :=
  [.n 17, .n 18, .n 19, .n 21, .n 21, .n 22, .n 23, .n 24, .n 21, .n 21, .n 22, .n 23, .n 24]

/-- **The opening's sponge**: the seed's three cells loaded from the claim's record, its
permutation from the zero state (output run from `25`), the first squeeze (output run from `38`),
the batching challenge `ε` (`53`) and the pointer naming the sponge (`54`). -/
def openSeed : List Stmt :=
  [.atom (.load (.n 17) (.n 1) 7), .atom (.load (.n 18) (.n 1) 8),
    .atom (.load (.n 19) (.n 1) 9), .atom (.const (.n 20) (word 1 0)),
    .atom (.const (.n 21) 0), .atom (.const (.n 22) 0), .atom (.const (.n 23) 0),
    .atom (.const (.n 24) 0),
    permA openSeedIns (vRun 25 13) 21,
    permA ([.n 21, .n 21, .n 21, .n 21, .n 21, .n 22, .n 23, .n 24] ++ vRun 33 5) (vRun 38 13)
      21] ⧺ challengeT (.n 38) (.n 39) 51 ⧺ [addrT 54 (vRun 38 13)]

/-- **Level `0`'s start, written to the chain**: the sponge's pointer, the stream, the claim
`value + ε · oodValue` (`58`) and the commitment's root as its two scalars (`67`, `72`). -/
def openRecord : List Stmt :=
  [.atom (.load (.n 54) (.n 9) lvFs), .atom (.load (.n 6) (.n 9) lvCursor),
    .atom (.load (.n 55) (.n 1) 6), .atom (.load (.n 56) (.n 1) 5),
    .atom (.mul (.n 57) (.n 53) (.n 56)), .atom (.add (.n 58) (.n 55) (.n 57)),
    .atom (.load (.n 58) (.n 9) lvClaim),
    .atom (.load (.n 59) (.n 1) 0), .atom (.const (.n 60) (word 0 1)),
    .atom (.load (.n 61) (.n 1) 1), .atom (.mul (.n 62) (.n 60) (.n 61)),
    .atom (.add (.n 63) (.n 59) (.n 62)), .atom (.const (.n 64) (word 0 0 1)),
    .atom (.load (.n 65) (.n 1) 2), .atom (.mul (.n 66) (.n 64) (.n 65)),
    .atom (.add (.n 67) (.n 63) (.n 66)), .atom (.load (.n 67) (.n 9) lvRootLo),
    .atom (.load (.n 68) (.n 1) 3), .atom (.const (.n 69) (word 0 1)),
    .atom (.load (.n 70) (.n 1) 4), .atom (.mul (.n 71) (.n 69) (.n 70)),
    .atom (.add (.n 72) (.n 68) (.n 71)), .atom (.load (.n 72) (.n 9) lvRootHi)]

/-- **The levels**: `last = shape[SH_MID] · g` (`75`) range checked below `PCS_MAX_LEVELS`,
level `0` on `levels = shape · g^PCS_HEAD` (`81`), the loop over the levels from `g` to `last`,
the final level on the records at `last` (`91`, `99`, `105`), returning the closing claim (`107`)
and the final polynomial's value (`108`), and the closing point's `1 +`. -/
def openLevels : List Stmt :=
  [.atom (.load (.n 73) (.n 5) shMid), .atom (.const (.n 74) (word 2 0)),
    .atom (.mul (.n 75) (.n 73) (.n 74))] ⧺ rcT 75 76 pcsMaxLevels ⧺
  [.atom (.const (.n 80) (word (2 ^ pcsHead) 0)), .atom (.mul (.n 81) (.n 5) (.n 80)),
    .call fn_idx% «pcs_level__L1_L6» [.n 9, .n 81, .n 7, .n 4] [],
    .atom (.const (.n 82) (word 2 0)), .atom (.add (.n 83) (.n 82) (.n 75)),
    .atom (.const (.n 84) (word 2 0)), .atom (.const (.n 85) (word (2 ^ pcsHead) 0)),
    .atom (.mul (.n 86) (.n 5) (.n 85)),
    .callIf (.n 83) fn_idx% «pcs_open_loop0» [.n 84, .n 75, .n 9, .n 86, .n 7, .n 4],
    .atom (.mul (.n 87) (.n 75) (.n 75)), .atom (.mul (.n 88) (.n 87) (.n 87)),
    .atom (.mul (.n 89) (.n 88) (.n 75)), .atom (.mul (.n 90) (.n 89) (.n 89)),
    .atom (.mul (.n 91) (.n 9) (.n 90)),
    .atom (.const (.n 92) (word (2 ^ pcsHead) 0)), .atom (.mul (.n 93) (.n 5) (.n 92)),
    .atom (.mul (.n 94) (.n 75) (.n 75)), .atom (.mul (.n 95) (.n 94) (.n 94)),
    .atom (.mul (.n 96) (.n 95) (.n 75)), .atom (.mul (.n 97) (.n 96) (.n 96)),
    .atom (.mul (.n 98) (.n 97) (.n 75)), .atom (.mul (.n 99) (.n 93) (.n 98)),
    .atom (.const (.n 100) (word 2 0)), .atom (.mul (.n 101) (.n 7) (.n 100)),
    .atom (.mul (.n 102) (.n 75) (.n 75)), .atom (.mul (.n 103) (.n 102) (.n 102)),
    .atom (.mul (.n 104) (.n 103) (.n 75)), .atom (.mul (.n 105) (.n 101) (.n 104)),
    .atom (.load (.n 106) (.n 5) shYr),
    .call fn_idx% «pcs_final» [.n 91, .n 99, .n 105, .n 4, .n 106] [.n 107, .n 108],
    .dispatch (.n 0) plusOneArms [.n 8, .n 7] [.n 109]]

/-- **The glued weights**: the running weight `0` and the closing claim at `acc`, the loop over
the levels from `g^0` to `last`, and `total = acc · last²` (`117`). -/
def openGlued : List Stmt :=
  [.atom (.const (.n 110) 0), .atom (.load (.n 110) (.n 10) 0),
    .atom (.load (.n 107) (.n 10) 1),
    .atom (.const (.n 111) (word 1 0)), .atom (.add (.n 112) (.n 111) (.n 75)),
    .atom (.const (.n 113) (word 1 0)), .atom (.const (.n 114) (word (2 ^ pcsHead) 0)),
    .atom (.mul (.n 115) (.n 5) (.n 114)),
    .callIf (.n 112) fn_idx% «pcs_open_loop1»
      [.n 113, .n 75, .n 9, .n 115, .n 7, .n 8, .n 10],
    .atom (.mul (.n 116) (.n 75) (.n 75)), .atom (.mul (.n 117) (.n 10) (.n 116))]

/-- **The terminal's check**: the four eq chains of the claim's point and the out-of-domain point
against the closing point rotated left by level `0`'s folds, and the assertion that the glued
weights and the two claims' weights, times the final polynomial's value, are the running claim. -/
def openClose : List Stmt :=
  [.atom (.load (.n 118) (.n 5) shRest), .atom (.const (.n 119) (word 1 0)),
    .atom (.const (.n 120) (word (2 ^ pcsFold0) 0)), .atom (.mul (.n 121) (.n 8) (.n 120)),
    .call fn_idx% «eq_prefix_chain» [.n 11, .n 119, .n 2, .n 121, .n 118] [],
    .atom (.const (.n 122) (word (2 ^ (pcsMaxVars + 1)) 0)),
    .atom (.mul (.n 123) (.n 11) (.n 122)), .atom (.mul (.n 124) (.n 11) (.n 118)),
    .atom (.load (.n 125) (.n 124) 0), .atom (.mul (.n 126) (.n 2) (.n 118)),
    .atom (.const (.n 127) (word (2 ^ pcsFold0) 0)),
    .call fn_idx% «eq_prefix_chain» [.n 123, .n 125, .n 126, .n 8, .n 127] [],
    .atom (.const (.n 128) (word (2 ^ (pcsMaxVars + 1)) 0)),
    .atom (.mul (.n 129) (.n 123) (.n 128)),
    .atom (.const (.n 130) (word (2 ^ pcsFold0) 0)), .atom (.mul (.n 131) (.n 8) (.n 130)),
    .call fn_idx% «eq_prefix_chain» [.n 129, .n 53, .n 3, .n 131, .n 118] [],
    .atom (.const (.n 132) (word (2 ^ (pcsMaxVars + 1)) 0)),
    .atom (.mul (.n 133) (.n 129) (.n 132)), .atom (.mul (.n 134) (.n 11) (.n 118)),
    .atom (.load (.n 135) (.n 134) (2 * (pcsMaxVars + 1))),
    .atom (.mul (.n 136) (.n 3) (.n 118)),
    .atom (.const (.n 137) (word (2 ^ pcsFold0) 0)),
    .call fn_idx% «eq_prefix_chain» [.n 133, .n 135, .n 136, .n 8, .n 137] [],
    .atom (.load (.n 138) (.n 117) 0),
    .atom (.load (.n 139) (.n 11) (pcsMaxVars + 1 + pcsFold0)),
    .atom (.add (.n 140) (.n 138) (.n 139)),
    .atom (.load (.n 141) (.n 11) (3 * (pcsMaxVars + 1) + pcsFold0)),
    .atom (.add (.n 142) (.n 140) (.n 141)), .atom (.mul (.n 143) (.n 142) (.n 108)),
    .atom (.load (.n 144) (.n 117) 1), .atom (.assertEq (.n 143) (.n 144)), .ret []]

/-- **`pcs_open(nsel, crec, point, oodp, tabs)`.** -/
def openBody : List Stmt :=
  openHead ⧺ openSeed ⧺ openRecord ⧺ openLevels ⧺ openGlued ⧺ openClose

theorem open_body : FnIs fn_idx% «pcs_open» (osParams 5) openBody :=
  ⟨_, find% «pcs_open», rfl, by kernel_rfl⟩

/-- **The loop over the levels between the first and the final one**, at the counter `xl` (the
value `0`): `pcs_level` on the level's record `chain · xl^PCS_LV`, its shape `levels · xl^PCS_LS`
and its place in the point `pt · g · xl^PCS_FOLD`, then the next iteration unless
`xl · g = last`. -/
def openLoop0Body : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 6) (.n 6)),
    .atom (.mul (.n 8) (.n 7) (.n 0)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 2) (.n 9)),
    .atom (.mul (.n 11) (.n 0) (.n 0)), .atom (.mul (.n 12) (.n 11) (.n 11)),
    .atom (.mul (.n 13) (.n 12) (.n 0)), .atom (.mul (.n 14) (.n 13) (.n 13)),
    .atom (.mul (.n 15) (.n 14) (.n 0)), .atom (.mul (.n 16) (.n 3) (.n 15)),
    .atom (.const (.n 17) (word 2 0)), .atom (.mul (.n 18) (.n 4) (.n 17)),
    .atom (.mul (.n 19) (.n 0) (.n 0)), .atom (.mul (.n 20) (.n 19) (.n 19)),
    .atom (.mul (.n 21) (.n 20) (.n 0)), .atom (.mul (.n 22) (.n 18) (.n 21)),
    .call fn_idx% «pcs_level__L0_L5» [.n 10, .n 16, .n 22, .n 5] [],
    .atom (.const (.n 23) (word 2 0)), .atom (.mul (.n 24) (.n 0) (.n 23)),
    .atom (.add (.n 25) (.n 24) (.n 1)), .atom (.const (.n 26) (word 2 0)),
    .atom (.mul (.n 27) (.n 0) (.n 26)),
    .callIf (.n 25) fn_idx% «pcs_open_loop0» [.n 27, .n 1, .n 2, .n 3, .n 4, .n 5],
    .ret []]

theorem openLoop0_body : FnIs fn_idx% «pcs_open_loop0» (osParams 6) openLoop0Body :=
  ⟨_, find% «pcs_open_loop0», rfl, by kernel_rfl⟩

/-- **The loop over the glued weights**, at the counter `xl` (the value `0`): `pcs_glued` on the
level's record and shape, the closing point's coordinates after the level's folds at
`pt · g^PCS_FOLD_0 · xl^PCS_FOLD` and their `1 +`, and `acc · xl²`, then the next iteration unless
`xl · g = last`. -/
def openLoop1Body : List Stmt :=
  [.atom (.const (.n 7) (word (2 ^ pcsFold0) 0)),
    .atom (.mul (.n 8) (.n 0) (.n 0)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 9) (.n 0)), .atom (.mul (.n 11) (.n 7) (.n 10)),
    .atom (.mul (.n 12) (.n 0) (.n 0)), .atom (.mul (.n 13) (.n 12) (.n 12)),
    .atom (.mul (.n 14) (.n 13) (.n 0)), .atom (.mul (.n 15) (.n 14) (.n 14)),
    .atom (.mul (.n 16) (.n 2) (.n 15)),
    .atom (.mul (.n 17) (.n 0) (.n 0)), .atom (.mul (.n 18) (.n 17) (.n 17)),
    .atom (.mul (.n 19) (.n 18) (.n 0)), .atom (.mul (.n 20) (.n 19) (.n 19)),
    .atom (.mul (.n 21) (.n 20) (.n 0)), .atom (.mul (.n 22) (.n 3) (.n 21)),
    .atom (.mul (.n 23) (.n 4) (.n 11)), .atom (.mul (.n 24) (.n 5) (.n 11)),
    .atom (.mul (.n 25) (.n 0) (.n 0)), .atom (.mul (.n 26) (.n 6) (.n 25)),
    .call fn_idx% «pcs_glued» [.n 16, .n 22, .n 23, .n 24, .n 26] [],
    .atom (.const (.n 27) (word 2 0)), .atom (.mul (.n 28) (.n 0) (.n 27)),
    .atom (.add (.n 29) (.n 28) (.n 1)), .atom (.const (.n 30) (word 2 0)),
    .atom (.mul (.n 31) (.n 0) (.n 30)),
    .callIf (.n 29) fn_idx% «pcs_open_loop1»
      [.n 31, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6],
    .ret []]

theorem openLoop1_body : FnIs fn_idx% «pcs_open_loop1» (osParams 7) openLoop1Body :=
  ⟨_, find% «pcs_open_loop1», rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.Pcs
