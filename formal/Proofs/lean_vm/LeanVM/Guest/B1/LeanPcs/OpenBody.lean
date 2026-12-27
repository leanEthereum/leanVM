/-
  LeanVM.Guest.B1.LeanPcs.OpenBody

  The bodies of `verify_lean_pcs_statement`, `lean_pcs_claim_opening_proof`, `lean_pcs_open` and their loops, as
  templates.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LevelBody
public import LeanVM.Guest.B1.LeanPcs.ShapeFn
public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Guest.B1.Eq.MeaningP
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement_loop0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_opening_proof»
import LeanVM.Guest.Data.ValNames.«lean_pcs_open»
import LeanVM.Guest.Data.ValNames.«lean_pcs_open_loop0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_open_loop1»
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl

/-!
# The bodies for a statement, a claim and an opening proof

Each function of the assembly is one template, a list of statements on its values in the
compiler's numbering, equal to its core IR by a kernel check (`FnIs`):

* `stmtBody`, `stmtLoopBody`: `verify_lean_pcs_statement` and its loop over the claims;
* `claimOpeningProofBody`: `lean_pcs_claim_opening_proof`;
* `openBody`, in its parts (`openHead`, `openSeed`, `openRecord`, `openLevels`, `openGlued`,
  `openClose`), `openLoop0Body`, `openLoop1Body`: `lean_pcs_open`, its loop over the levels between the
  first and the final one, and its loop over the glued weights;
* `plusOneArms`: the arms of `lean_pcs_open`'s dispatch of `plus_one_run` on the size (`shapeFns`, the
  arms of `lean_pcs_shape`'s, is `ShapeFn.lean`'s);
* `sLast`, …, `s0Xc`, …, `coNsel`, …, `oNsel`, …, `o0Xl`, …, `o1Xl`, …: the values of the
  statement's check, of its loop, of `lean_pcs_claim_opening_proof`, of `lean_pcs_open` and of its two loops that
  the proofs name, each by its name in `scripts/val-names/names.tsv`. The templates give the
  values by number, the kernel checks them against the bodies, and every proof cites a value by
  these names.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

/-! ## The dispatches' arms -/

/-- `plus_one_run`'s specializations of `lean_pcs_open`, by the size from `LEAN_PCS_MIN_VARIABLES`. -/
def plusOneArms : List FnId :=
  (List.range leanPcsNSizes).map fun i ↦ plusOneRunNames.getD (leanPcsMinVars + i) 0

/-! ## The values the proofs name -/

/-- `verify_lean_pcs_statement`'s values the proofs name: `tabs`, the hinted `last`, the hashes'
buffer `hl`, the count `n_claims = last · g` and the guard of the loop over the claims. -/
abbrev sTabs : V := .n (val% «verify_lean_pcs_statement» "tabs")
abbrev sLast : V := .n (val% «verify_lean_pcs_statement» "last")
abbrev sHl : V := .n (val% «verify_lean_pcs_statement» "hl")
abbrev sNClaims : V := .n (val% «verify_lean_pcs_statement» "n_claims")
abbrev sClaimsCond : V := .n (val% «verify_lean_pcs_statement» "claims_cond")

/-- `verify_lean_pcs_statement_loop0`'s: its parameters and its condition. -/
abbrev s0Xc : V := .n (val% «verify_lean_pcs_statement_loop0» "xc")
abbrev s0Bound : V := .n (val% «verify_lean_pcs_statement_loop0» "bound")
abbrev s0Hl : V := .n (val% «verify_lean_pcs_statement_loop0» "hl")
abbrev s0Tabs : V := .n (val% «verify_lean_pcs_statement_loop0» "tabs")
abbrev s0Cond : V := .n (val% «verify_lean_pcs_statement_loop0» "cond")

/-- `lean_pcs_claim_opening_proof`'s: its parameters, the hinted `nsel`, and the buffers `point` and
`crec`. -/
abbrev coHl : V := .n (val% «lean_pcs_claim_opening_proof» "hl")
abbrev coTabs : V := .n (val% «lean_pcs_claim_opening_proof» "tabs")
abbrev coNsel : V := .n (val% «lean_pcs_claim_opening_proof» "nsel")
abbrev coPoint : V := .n (val% «lean_pcs_claim_opening_proof» "point")
abbrev coCrec : V := .n (val% «lean_pcs_claim_opening_proof» "crec")

/-- `lean_pcs_open`'s values the proofs name, by their names in `scripts/val-names/names.tsv`: its
parameters, its buffers, the sponge's zeros, the first squeeze's state `se` and its pointer, the
batching challenge `eps`, the words `mid`, `yrsel` and `rest` of the shape record, the bound
`last`, the calls' arguments and returns, and the two sides of the final assertion. -/
abbrev oNsel : V := .n (val% «lean_pcs_open» "nsel")
abbrev oCrec : V := .n (val% «lean_pcs_open» "crec")
abbrev oPoint : V := .n (val% «lean_pcs_open» "point")
abbrev oOodp : V := .n (val% «lean_pcs_open» "oodp")
abbrev oTabs : V := .n (val% «lean_pcs_open» "tabs")
abbrev oShape : V := .n (val% «lean_pcs_open» "shape")
abbrev oStream : V := .n (val% «lean_pcs_open» "stream")
abbrev oPt : V := .n (val% «lean_pcs_open» "pt")
abbrev oPt1 : V := .n (val% «lean_pcs_open» "pt1")
abbrev oChain : V := .n (val% «lean_pcs_open» "chain")
abbrev oAcc : V := .n (val% «lean_pcs_open» "acc")
abbrev oEqc : V := .n (val% «lean_pcs_open» "eqc")
abbrev oShaped : V := .n (val% «lean_pcs_open» "shaped")
abbrev oZero : V := .n (val% «lean_pcs_open» "zero")
abbrev oZero2 : V := .n (val% «lean_pcs_open» "zero@2")
abbrev oZero3 : V := .n (val% «lean_pcs_open» "zero@3")
abbrev oZero4 : V := .n (val% «lean_pcs_open» "zero@4")
abbrev oSe : V := .n (val% «lean_pcs_open» "se")
abbrev oEps : V := .n (val% «lean_pcs_open» "eps")
abbrev oSePtr : V := .n (val% «lean_pcs_open» "se.ptr")
abbrev oMid : V := .n (val% «lean_pcs_open» "mid")
abbrev oLast : V := .n (val% «lean_pcs_open» "last")
abbrev oLevels : V := .n (val% «lean_pcs_open» "levels")
abbrev oLevelsCond0 : V := .n (val% «lean_pcs_open» "levels_cond~0")
abbrev oLevelsCond : V := .n (val% «lean_pcs_open» "levels_cond")
abbrev oXl : V := .n (val% «lean_pcs_open» "xl")
abbrev oLevels2 : V := .n (val% «lean_pcs_open» "levels@2")
abbrev oFinalRec : V := .n (val% «lean_pcs_open» "final_rec")
abbrev oFinalShape : V := .n (val% «lean_pcs_open» "final_shape")
abbrev oFinalPt : V := .n (val% «lean_pcs_open» "final_pt")
abbrev oYrsel : V := .n (val% «lean_pcs_open» "yrsel")
abbrev oClaim : V := .n (val% «lean_pcs_open» "claim")
abbrev oYrAtTail : V := .n (val% «lean_pcs_open» "yr_at_tail")
abbrev oPlussed : V := .n (val% «lean_pcs_open» "plussed")
abbrev oGluedCond : V := .n (val% «lean_pcs_open» "glued_cond")
abbrev oXl2 : V := .n (val% «lean_pcs_open» "xl@2")
abbrev oLevels3 : V := .n (val% «lean_pcs_open» "levels@3")
abbrev oTotal : V := .n (val% «lean_pcs_open» "total")
abbrev oRest : V := .n (val% «lean_pcs_open» "rest")
abbrev oOne : V := .n (val% «lean_pcs_open» "one")
abbrev oPt1Tail : V := .n (val% «lean_pcs_open» "pt1_tail")
abbrev oEq1 : V := .n (val% «lean_pcs_open» "eq1")
abbrev oEqcRestPtr : V := .n (val% «lean_pcs_open» "eqc_rest.ptr")
abbrev oEqcRest : V := .n (val% «lean_pcs_open» "eqc_rest")
abbrev oPointRest : V := .n (val% «lean_pcs_open» "point_rest")
abbrev oFold0 : V := .n (val% «lean_pcs_open» "fold0")
abbrev oEq2 : V := .n (val% «lean_pcs_open» "eq2")
abbrev oPt1Tail2 : V := .n (val% «lean_pcs_open» "pt1_tail@2")
abbrev oEq3 : V := .n (val% «lean_pcs_open» "eq3")
abbrev oEq2RestPtr : V := .n (val% «lean_pcs_open» "eq2_rest.ptr")
abbrev oEq2Rest : V := .n (val% «lean_pcs_open» "eq2_rest")
abbrev oOodpRest : V := .n (val% «lean_pcs_open» "oodp_rest")
abbrev oFold02 : V := .n (val% «lean_pcs_open» "fold0@2")
abbrev oLhs : V := .n (val% «lean_pcs_open» "lhs")
abbrev oRhs : V := .n (val% «lean_pcs_open» "rhs")

/-- `lean_pcs_open_loop0`'s: its parameters, `lean_pcs_level`'s arguments, its condition and next counter. -/
abbrev o0Xl : V := .n (val% «lean_pcs_open_loop0» "xl")
abbrev o0Bound : V := .n (val% «lean_pcs_open_loop0» "bound")
abbrev o0Chain : V := .n (val% «lean_pcs_open_loop0» "chain")
abbrev o0Levels : V := .n (val% «lean_pcs_open_loop0» "levels")
abbrev o0Pt : V := .n (val% «lean_pcs_open_loop0» "pt")
abbrev o0Tabs : V := .n (val% «lean_pcs_open_loop0» "tabs")
abbrev o0Lv : V := .n (val% «lean_pcs_open_loop0» "lv")
abbrev o0Ls : V := .n (val% «lean_pcs_open_loop0» "ls")
abbrev o0LevelPt : V := .n (val% «lean_pcs_open_loop0» "level_pt")
abbrev o0Cond1 : V := .n (val% «lean_pcs_open_loop0» "cond~1")
abbrev o0Cond : V := .n (val% «lean_pcs_open_loop0» "cond")
abbrev o0Next : V := .n (val% «lean_pcs_open_loop0» "next")

/-- `lean_pcs_open_loop1`'s: its parameters, `lean_pcs_glued`'s arguments, its condition and next counter. -/
abbrev o1Xl : V := .n (val% «lean_pcs_open_loop1» "xl")
abbrev o1Bound : V := .n (val% «lean_pcs_open_loop1» "bound")
abbrev o1Chain : V := .n (val% «lean_pcs_open_loop1» "chain")
abbrev o1Levels : V := .n (val% «lean_pcs_open_loop1» "levels")
abbrev o1Pt : V := .n (val% «lean_pcs_open_loop1» "pt")
abbrev o1Pt1 : V := .n (val% «lean_pcs_open_loop1» "pt1")
abbrev o1Acc : V := .n (val% «lean_pcs_open_loop1» "acc")
abbrev o1Lv : V := .n (val% «lean_pcs_open_loop1» "lv")
abbrev o1Ls : V := .n (val% «lean_pcs_open_loop1» "ls")
abbrev o1PtAfter : V := .n (val% «lean_pcs_open_loop1» "pt_after")
abbrev o1Pt1After : V := .n (val% «lean_pcs_open_loop1» "pt1_after")
abbrev o1AccAt : V := .n (val% «lean_pcs_open_loop1» "acc_at")
abbrev o1Cond : V := .n (val% «lean_pcs_open_loop1» "cond")
abbrev o1Next : V := .n (val% «lean_pcs_open_loop1» "next")

/-! ## `verify_lean_pcs_statement` -/

/-- **`verify_lean_pcs_statement(slot, tabs)`**: `last = g^(k - 1)` hinted (the value `2`) and
range checked below `LEAN_PCS_MAX_CLAIMS`, the hashes' buffer `hl` (`7`), `n_claims = last · g` (`9`),
the loop over the claims from `g^0`, and the statement's hash. -/
def stmtBody : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_claims" (.stack [.n 2])))] ⧺ rcT 2 3 leanPcsMaxClaims ⧺
  [.atom (.hint (.alloc (.n 7) (5 * leanPcsMaxClaims))),
    .atom (.const (.n 8) (word 2 0)), .atom (.mul (.n 9) (.n 2) (.n 8)),
    .atom (.const (.n 10) (word 1 0)), .atom (.add (.n 11) (.n 10) (.n 9)),
    .atom (.const (.n 12) (word 1 0)),
    .callIf (.n 11) fn_idx% «verify_lean_pcs_statement_loop0» [.n 12, .n 9, .n 7, .n 1],
    .call fn_idx% «lean_pcs_statement» [.n 7, .n 0, .n 2] [], .ret []]

theorem stmt_body : FnIs fn_idx% «verify_lean_pcs_statement» (osParams 2) stmtBody :=
  ⟨_, find% «verify_lean_pcs_statement», rfl, by kernel_rfl⟩

/-- **The loop over a statement's claims**, at the counter `xc` (the value `0`): the claim at
`hl · xc^5`, then the next iteration unless `xc · g = n_claims`. -/
def stmtLoopBody : List Stmt :=
  [.atom (.mul (.n 4) (.n 0) (.n 0)), .atom (.mul (.n 5) (.n 4) (.n 4)),
    .atom (.mul (.n 6) (.n 5) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .call fn_idx% «lean_pcs_claim_opening_proof» [.n 7, .n 3] [],
    .atom (.const (.n 8) (word 2 0)), .atom (.mul (.n 9) (.n 0) (.n 8)),
    .atom (.add (.n 10) (.n 9) (.n 1)), .atom (.const (.n 11) (word 2 0)),
    .atom (.mul (.n 12) (.n 0) (.n 11)),
    .callIf (.n 10) fn_idx% «verify_lean_pcs_statement_loop0» [.n 12, .n 1, .n 2, .n 3],
    .ret []]

theorem stmtLoop_body :
    FnIs fn_idx% «verify_lean_pcs_statement_loop0» (osParams 4) stmtLoopBody :=
  ⟨_, find% «verify_lean_pcs_statement_loop0», rfl, by kernel_rfl⟩

/-! ## `lean_pcs_claim_opening_proof` -/

/-- **`lean_pcs_claim_opening_proof(hl, tabs)`**: `nsel` hinted (the value `2`) and range checked below
`LEAN_PCS_N_SIZES`, the buffers `point` (`7`), `oodp` (`8`), `crec` (`9`), the claim read and hashed,
its hash's five lanes copied to `hl`, and its opening proof verified. -/
def claimOpeningProofBody : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_n" (.stack [.n 2])))] ⧺ rcT 2 3 leanPcsNSizes ⧺
  [.atom (.hint (.alloc (.n 7) leanPcsMaxVars)), .atom (.hint (.alloc (.n 8) leanPcsMaxVars)),
    .atom (.hint (.alloc (.n 9) leanPcsClaimRec)),
    .call fn_idx% «lean_pcs_claim» [.n 2, .n 1, .n 7, .n 8, .n 9] [],
    .atom (.load (.n 10) (.n 9) 10), .atom (.load (.n 10) (.n 0) 0),
    .atom (.load (.n 11) (.n 9) 11), .atom (.load (.n 11) (.n 0) 1),
    .atom (.load (.n 12) (.n 9) 12), .atom (.load (.n 12) (.n 0) 2),
    .atom (.load (.n 13) (.n 9) 13), .atom (.load (.n 13) (.n 0) 3),
    .atom (.load (.n 14) (.n 9) 14), .atom (.load (.n 14) (.n 0) 4),
    .call fn_idx% «lean_pcs_open» [.n 2, .n 9, .n 7, .n 8, .n 1] [], .ret []]

theorem claimOpeningProof_body : FnIs fn_idx% «lean_pcs_claim_opening_proof» (osParams 2) claimOpeningProofBody :=
  ⟨_, find% «lean_pcs_claim_opening_proof», rfl, by kernel_rfl⟩

/-! ## `lean_pcs_open` -/

/-- **The opening's head**: its buffers `shape` (`5`), `stream` (`6`), `pt` (`7`), `pt1` (`8`),
`chain` (`9`), `acc` (`10`), `eqc` (`11`), the range check of `nsel`, the shape record written, and
the scalars hinted. -/
def openHead : List Stmt :=
  [.atom (.hint (.alloc (.n 5) (leanPcsHead + leanPcsLs * leanPcsMaxLevels))),
    .atom (.hint (.alloc (.n 6) leanPcsStreamCap)),
    .atom (.hint (.alloc (.n 7) leanPcsMaxVars)), .atom (.hint (.alloc (.n 8) leanPcsMaxVars)),
    .atom (.hint (.alloc (.n 9) (leanPcsLv * (leanPcsMaxLevels + 1)))),
    .atom (.hint (.alloc (.n 10) (2 * leanPcsMaxLevels))),
    .atom (.hint (.alloc (.n 11) (4 * (leanPcsMaxVars + 1))))] ⧺ rcT 0 12 leanPcsNSizes ⧺
  [.dispatch (.n 0) shapeFns [.n 5] [.n 16],
    .atom (.hint (.witness "lean_pcs_stream" (.heap (.n 6) 0 leanPcsStreamCap)))]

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

/-- **The levels**: `last = shape[SH_MID] · g` (`75`) range checked below `LEAN_PCS_MAX_LEVELS`,
level `0` on `levels = shape · g^LEAN_PCS_HEAD` (`81`), the loop over the levels from `g` to `last`,
the final level on the records at `last` (`91`, `98`, `104`), returning the closing claim (`106`)
and the final polynomial's value (`107`), and the closing point's `1 +`. -/
def openLevels : List Stmt :=
  [.atom (.load (.n 73) (.n 5) shMid), .atom (.const (.n 74) (word 2 0)),
    .atom (.mul (.n 75) (.n 73) (.n 74))] ⧺ rcT 75 76 leanPcsMaxLevels ⧺
  [.atom (.const (.n 80) (word (2 ^ leanPcsHead) 0)), .atom (.mul (.n 81) (.n 5) (.n 80)),
    .call fn_idx% «lean_pcs_level__L1_L6» [.n 9, .n 81, .n 7, .n 4] [],
    .atom (.const (.n 82) (word 2 0)), .atom (.add (.n 83) (.n 82) (.n 75)),
    .atom (.const (.n 84) (word 2 0)), .atom (.const (.n 85) (word (2 ^ leanPcsHead) 0)),
    .atom (.mul (.n 86) (.n 5) (.n 85)),
    .callIf (.n 83) fn_idx% «lean_pcs_open_loop0» [.n 84, .n 75, .n 9, .n 86, .n 7, .n 4],
    .atom (.mul (.n 87) (.n 75) (.n 75)), .atom (.mul (.n 88) (.n 87) (.n 87)),
    .atom (.mul (.n 89) (.n 88) (.n 75)), .atom (.mul (.n 90) (.n 89) (.n 89)),
    .atom (.mul (.n 91) (.n 9) (.n 90)),
    .atom (.const (.n 92) (word (2 ^ leanPcsHead) 0)), .atom (.mul (.n 93) (.n 5) (.n 92)),
    .atom (.mul (.n 94) (.n 75) (.n 75)), .atom (.mul (.n 95) (.n 94) (.n 94)),
    .atom (.mul (.n 96) (.n 95) (.n 75)), .atom (.mul (.n 97) (.n 96) (.n 96)),
    .atom (.mul (.n 98) (.n 93) (.n 97)),
    .atom (.const (.n 99) (word 2 0)), .atom (.mul (.n 100) (.n 7) (.n 99)),
    .atom (.mul (.n 101) (.n 75) (.n 75)), .atom (.mul (.n 102) (.n 101) (.n 101)),
    .atom (.mul (.n 103) (.n 102) (.n 75)), .atom (.mul (.n 104) (.n 100) (.n 103)),
    .atom (.load (.n 105) (.n 5) shYr),
    .call fn_idx% «lean_pcs_final» [.n 91, .n 98, .n 104, .n 4, .n 105] [.n 106, .n 107],
    .dispatch (.n 0) plusOneArms [.n 8, .n 7] [.n 108]]

/-- **The glued weights**: the running weight `0` and the closing claim at `acc`, the loop over
the levels from `g^0` to `last`, and `total = acc · last²` (`116`). -/
def openGlued : List Stmt :=
  [.atom (.const (.n 109) 0), .atom (.load (.n 109) (.n 10) 0),
    .atom (.load (.n 106) (.n 10) 1),
    .atom (.const (.n 110) (word 1 0)), .atom (.add (.n 111) (.n 110) (.n 75)),
    .atom (.const (.n 112) (word 1 0)), .atom (.const (.n 113) (word (2 ^ leanPcsHead) 0)),
    .atom (.mul (.n 114) (.n 5) (.n 113)),
    .callIf (.n 111) fn_idx% «lean_pcs_open_loop1»
      [.n 112, .n 75, .n 9, .n 114, .n 7, .n 8, .n 10],
    .atom (.mul (.n 115) (.n 75) (.n 75)), .atom (.mul (.n 116) (.n 10) (.n 115))]

/-- **The terminal's check**: the four eq chains of the claim's point and the out-of-domain point
against the closing point rotated left by level `0`'s folds, and the assertion that the glued
weights and the two claims' weights, times the final polynomial's value, are the running claim. -/
def openClose : List Stmt :=
  [.atom (.load (.n 117) (.n 5) shRest), .atom (.const (.n 118) (word 1 0)),
    .atom (.const (.n 119) (word (2 ^ leanPcsFold0) 0)), .atom (.mul (.n 120) (.n 8) (.n 119)),
    .call fn_idx% «eq_prefix_chain» [.n 11, .n 118, .n 2, .n 120, .n 117] [],
    .atom (.const (.n 121) (word (2 ^ (leanPcsMaxVars + 1)) 0)),
    .atom (.mul (.n 122) (.n 11) (.n 121)), .atom (.mul (.n 123) (.n 11) (.n 117)),
    .atom (.load (.n 124) (.n 123) 0), .atom (.mul (.n 125) (.n 2) (.n 117)),
    .atom (.const (.n 126) (word (2 ^ leanPcsFold0) 0)),
    .call fn_idx% «eq_prefix_chain» [.n 122, .n 124, .n 125, .n 8, .n 126] [],
    .atom (.const (.n 127) (word (2 ^ (leanPcsMaxVars + 1)) 0)),
    .atom (.mul (.n 128) (.n 122) (.n 127)),
    .atom (.const (.n 129) (word (2 ^ leanPcsFold0) 0)), .atom (.mul (.n 130) (.n 8) (.n 129)),
    .call fn_idx% «eq_prefix_chain» [.n 128, .n 53, .n 3, .n 130, .n 117] [],
    .atom (.const (.n 131) (word (2 ^ (leanPcsMaxVars + 1)) 0)),
    .atom (.mul (.n 132) (.n 128) (.n 131)), .atom (.mul (.n 133) (.n 11) (.n 117)),
    .atom (.load (.n 134) (.n 133) (2 * (leanPcsMaxVars + 1))),
    .atom (.mul (.n 135) (.n 3) (.n 117)),
    .atom (.const (.n 136) (word (2 ^ leanPcsFold0) 0)),
    .call fn_idx% «eq_prefix_chain» [.n 132, .n 134, .n 135, .n 8, .n 136] [],
    .atom (.load (.n 137) (.n 116) 0),
    .atom (.load (.n 138) (.n 11) (leanPcsMaxVars + 1 + leanPcsFold0)),
    .atom (.add (.n 139) (.n 137) (.n 138)),
    .atom (.load (.n 140) (.n 11) (3 * (leanPcsMaxVars + 1) + leanPcsFold0)),
    .atom (.add (.n 141) (.n 139) (.n 140)), .atom (.mul (.n 142) (.n 141) (.n 107)),
    .atom (.load (.n 143) (.n 116) 1), .atom (.assertEq (.n 142) (.n 143)), .ret []]

/-- **`lean_pcs_open(nsel, crec, point, oodp, tabs)`.** -/
def openBody : List Stmt :=
  openHead ⧺ openSeed ⧺ openRecord ⧺ openLevels ⧺ openGlued ⧺ openClose

theorem open_body : FnIs fn_idx% «lean_pcs_open» (osParams 5) openBody :=
  ⟨_, find% «lean_pcs_open», rfl, by kernel_rfl⟩

/-- **The loop over the levels between the first and the final one**, at the counter `xl` (the
value `0`): `lean_pcs_level` on the level's record `chain · xl^LEAN_PCS_LV`, its shape `levels · xl^LEAN_PCS_LS`
and its place in the point `pt · g · xl^LEAN_PCS_FOLD`, then the next iteration unless
`xl · g = last`. -/
def openLoop0Body : List Stmt :=
  [.atom (.mul (.n 6) (.n 0) (.n 0)), .atom (.mul (.n 7) (.n 6) (.n 6)),
    .atom (.mul (.n 8) (.n 7) (.n 0)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 2) (.n 9)),
    .atom (.mul (.n 11) (.n 0) (.n 0)), .atom (.mul (.n 12) (.n 11) (.n 11)),
    .atom (.mul (.n 13) (.n 12) (.n 0)), .atom (.mul (.n 14) (.n 13) (.n 13)),
    .atom (.mul (.n 15) (.n 3) (.n 14)),
    .atom (.const (.n 16) (word 2 0)), .atom (.mul (.n 17) (.n 4) (.n 16)),
    .atom (.mul (.n 18) (.n 0) (.n 0)), .atom (.mul (.n 19) (.n 18) (.n 18)),
    .atom (.mul (.n 20) (.n 19) (.n 0)), .atom (.mul (.n 21) (.n 17) (.n 20)),
    .call fn_idx% «lean_pcs_level__L0_L5» [.n 10, .n 15, .n 21, .n 5] [],
    .atom (.const (.n 22) (word 2 0)), .atom (.mul (.n 23) (.n 0) (.n 22)),
    .atom (.add (.n 24) (.n 23) (.n 1)), .atom (.const (.n 25) (word 2 0)),
    .atom (.mul (.n 26) (.n 0) (.n 25)),
    .callIf (.n 24) fn_idx% «lean_pcs_open_loop0» [.n 26, .n 1, .n 2, .n 3, .n 4, .n 5],
    .ret []]

theorem openLoop0_body : FnIs fn_idx% «lean_pcs_open_loop0» (osParams 6) openLoop0Body :=
  ⟨_, find% «lean_pcs_open_loop0», rfl, by kernel_rfl⟩

/-- **The loop over the glued weights**, at the counter `xl` (the value `0`): `lean_pcs_glued` on the
level's record and shape, the closing point's coordinates after the level's folds at
`pt · g^LEAN_PCS_FOLD_0 · xl^LEAN_PCS_FOLD` and their `1 +`, and `acc · xl²`, then the next iteration unless
`xl · g = last`. -/
def openLoop1Body : List Stmt :=
  [.atom (.const (.n 7) (word (2 ^ leanPcsFold0) 0)),
    .atom (.mul (.n 8) (.n 0) (.n 0)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 9) (.n 0)), .atom (.mul (.n 11) (.n 7) (.n 10)),
    .atom (.mul (.n 12) (.n 0) (.n 0)), .atom (.mul (.n 13) (.n 12) (.n 12)),
    .atom (.mul (.n 14) (.n 13) (.n 0)), .atom (.mul (.n 15) (.n 14) (.n 14)),
    .atom (.mul (.n 16) (.n 2) (.n 15)),
    .atom (.mul (.n 17) (.n 0) (.n 0)), .atom (.mul (.n 18) (.n 17) (.n 17)),
    .atom (.mul (.n 19) (.n 18) (.n 0)), .atom (.mul (.n 20) (.n 19) (.n 19)),
    .atom (.mul (.n 21) (.n 3) (.n 20)),
    .atom (.mul (.n 22) (.n 4) (.n 11)), .atom (.mul (.n 23) (.n 5) (.n 11)),
    .atom (.mul (.n 24) (.n 0) (.n 0)), .atom (.mul (.n 25) (.n 6) (.n 24)),
    .call fn_idx% «lean_pcs_glued» [.n 16, .n 21, .n 22, .n 23, .n 25] [],
    .atom (.const (.n 26) (word 2 0)), .atom (.mul (.n 27) (.n 0) (.n 26)),
    .atom (.add (.n 28) (.n 27) (.n 1)), .atom (.const (.n 29) (word 2 0)),
    .atom (.mul (.n 30) (.n 0) (.n 29)),
    .callIf (.n 28) fn_idx% «lean_pcs_open_loop1»
      [.n 30, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6],
    .ret []]

theorem openLoop1_body : FnIs fn_idx% «lean_pcs_open_loop1» (osParams 7) openLoop1Body :=
  ⟨_, find% «lean_pcs_open_loop1», rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.LeanPcs
