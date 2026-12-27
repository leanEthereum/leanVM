/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Data

  The routing data of the shape record's family (`CoreMode/FnReg.lean`): the callers of the
  functions it is carried to, and the functions a leanPCS opening proof's stream is passed down to.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Core
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedDefs
public import LeanVM.Guest.CoreMode.Fam.LeanPcsStaticRuns
public import LeanVM.Guest.CoreMode.Fam.LeanPcsWindowsRuns
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.B1.LeanPcs.Shape
public import LeanVM.Guest.B1.Eq.MeaningP
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_open

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Parameters LeanVM.Guest LeanVM.Core LeanVM.Guest.CoreMode LeanVM.Guest.B1
    LeanVM.Guest.B1.LeanPcs

@[expose] public section

/-- **The callers of the functions the shape record is carried to** (`Res.callersM`): `lean_pcs_open`
enters level `0`, the final level and its two loops, which enter the levels between and the glued
weights; a level enters its tree, which enters `lean_pcs_queries` at its base; and the chain from
`main`'s loop over the raw leanPCS statement down to `lean_pcs_open`. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «lean_pcs_open_loop0», [fn_idx% «lean_pcs_open»]),
    (fn_idx% «lean_pcs_open_loop1», [fn_idx% «lean_pcs_open»]),
    (fn_idx% «lean_pcs_level__L1_L6», [fn_idx% «lean_pcs_open»]),
    (fn_idx% «lean_pcs_level__L0_L5», [fn_idx% «lean_pcs_open_loop0»]),
    (fn_idx% «lean_pcs_final», [fn_idx% «lean_pcs_open»]),
    (fn_idx% «lean_pcs_glued», [fn_idx% «lean_pcs_open_loop1»]),
    (fn_idx% «lean_pcs_tree__L1_L6», [fn_idx% «lean_pcs_level__L1_L6»]),
    (fn_idx% «lean_pcs_tree__L0_L5», [fn_idx% «lean_pcs_level__L0_L5», fn_idx% «lean_pcs_final»]),
    (fn_idx% «lean_pcs_queries__L0_L1», [fn_idx% «lean_pcs_tree__L0_L5»]),
    (fn_idx% «lean_pcs_queries__L0_L2», [fn_idx% «lean_pcs_tree__L0_L5»]),
    (fn_idx% «lean_pcs_queries__L0_L3», [fn_idx% «lean_pcs_tree__L0_L5»]),
    (fn_idx% «lean_pcs_queries__L0_L4», [fn_idx% «lean_pcs_tree__L0_L5»]),
    (fn_idx% «lean_pcs_queries__L1_L1», [fn_idx% «lean_pcs_tree__L1_L6»]),
    (fn_idx% «lean_pcs_queries__L1_L2», [fn_idx% «lean_pcs_tree__L1_L6»]),
    (fn_idx% «lean_pcs_queries__L1_L3», [fn_idx% «lean_pcs_tree__L1_L6»]),
    (fn_idx% «lean_pcs_queries__L1_L4», [fn_idx% «lean_pcs_tree__L1_L6»]),
    (fn_idx% «main_loop5», [fn_idx% «main»]),
    (fn_idx% «verify_lean_pcs_statement», [fn_idx% «main_loop5»]),
    (fn_idx% «verify_lean_pcs_statement_loop0», [fn_idx% «verify_lean_pcs_statement»]),
    (fn_idx% «lean_pcs_claim_opening_proof», [fn_idx% «verify_lean_pcs_statement_loop0»]),
    (fn_idx% «lean_pcs_open», [fn_idx% «lean_pcs_claim_opening_proof»])]

/-- **The functions with a passed stream** (`CoreMode.lkK`): the levels' loop, the levels and the
final level read `lean_pcs_open`'s stream, the run `[0, LEAN_PCS_STREAM_CAP)` at the word passed down to them. -/
def lkLoops : List (FnId × ℕ) :=
  [(fn_idx% «lean_pcs_open_loop0», B1.LeanPcs.leanPcsStreamCap), (fn_idx% «lean_pcs_level__L1_L6», B1.LeanPcs.leanPcsStreamCap),
    (fn_idx% «lean_pcs_level__L0_L5», B1.LeanPcs.leanPcsStreamCap), (fn_idx% «lean_pcs_final», B1.LeanPcs.leanPcsStreamCap)]

/-- **The stream's owner** (`CoreMode.lkSrcK`): `lean_pcs_open` names its value `stream` as the passed stream of
the functions it calls. -/
def lkSrc : List (FnId × ℕ) := [(fn_idx% «lean_pcs_open», val% «lean_pcs_open» "stream")]

/-- A contract with no entry set and the return set `post`. -/
def streamSem (np nr : ℕ) (post : Reader → List E → K → Prop) : SemC :=
  ⟨np, nr, fun _ _ _ ↦ False, post⟩

/-- The contract of the levels' loop, `lean_pcs_open_loop0`: at return the cells of the levels from its
counter on (`levelLoopPost`). -/
def streamLoopSem : SemC := streamSem 6 0 levelLoopPost

/-- The contract of level `0`, `lean_pcs_level__L1_L6`: at return its record's cells (`levelPost 0`). -/
def streamFirstSem : SemC := streamSem 4 0 (levelPost 0)

/-- The contract of the levels between, `lean_pcs_level__L0_L5`: at return its record's cells and its
challenges (`levelPost leanPcsFold`). -/
def streamLevelSem : SemC := streamSem 4 0 (levelPost leanPcsFold)

/-- The contract of the final level, `lean_pcs_final`: no return set, its challenges a run of its heap
signature (`finalRunPost`). -/
def streamFinalSem : SemC := streamSem 5 2 fun _ _ _ ↦ False

/-- **Their semantic contracts** (`FnReg.semOf`): what the loop and the levels give written at
return. -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «lean_pcs_open_loop0», streamLoopSem), (fn_idx% «lean_pcs_level__L1_L6», streamFirstSem),
    (fn_idx% «lean_pcs_level__L0_L5», streamLevelSem), (fn_idx% «lean_pcs_final», streamFinalSem)]

/-- **Their obligations are proved by hand** (`CoreMode.semB`), and `lean_pcs_open`'s, which calls them:
no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «lean_pcs_open_loop0», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_level__L1_L6», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_level__L0_L5», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_final», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «lean_pcs_open», (fun _ ↦ false), fun _ ↦ false)]

/-! ## The static guarantees the return sets rest on (`FnReg.semPostOf`) -/

/-- What an obligation cites of one callee's heap signature: the callee, and the cells, runs and
pointer runs it guarantees at return. -/
abbrev CalleePost : Type := FnId × List CCell × List CRun × List (CRun × List ℕ)

/-- The fold rounds' arms, by grind bits. -/
def foldArmIds : List FnId :=
  [fn_idx% «lean_pcs_fold_rounds__L0», fn_idx% «lean_pcs_fold_rounds__L1», fn_idx% «lean_pcs_fold_rounds__L2»,
    fn_idx% «lean_pcs_fold_rounds__L3», fn_idx% «lean_pcs_fold_rounds__L4», fn_idx% «lean_pcs_fold_rounds__L5»,
    fn_idx% «lean_pcs_fold_rounds__L6», fn_idx% «lean_pcs_fold_rounds__L7», fn_idx% «lean_pcs_fold_rounds__L8»,
    fn_idx% «lean_pcs_fold_rounds__L9», fn_idx% «lean_pcs_fold_rounds__L10», fn_idx% «lean_pcs_fold_rounds__L11»,
    fn_idx% «lean_pcs_fold_rounds__L12», fn_idx% «lean_pcs_fold_rounds__L13», fn_idx% «lean_pcs_fold_rounds__L14»,
    fn_idx% «lean_pcs_fold_rounds__L15», fn_idx% «lean_pcs_fold_rounds__L16»]

/-- Each fold arm guarantees the challenges' run at `alphas`, below `rounds_g`'s exponent. -/
def foldPosts : List CalleePost :=
  foldArmIds.map fun g ↦ (g, [], [⟨⟨[(3, 1)], 0⟩, 1, .num 0, .val 5⟩], [])

/-- `squeeze_point_from`'s arm of `mu` words guarantees them at `point`: as cells in its two
smallest sizes, as one run from the third on. -/
def pointPosts : List CalleePost :=
  (List.range leanPcsMus).map fun m ↦ (spfName (m + leanPcsMuMin),
    (if m < 2 then (List.range (m + leanPcsMuMin)).map fun j ↦ (⟨[(2, 1)], j⟩ : CCell) else []),
    (if m < 2 then [] else [slotRun 2 (m + leanPcsMuMin)]), [])

/-- `level_positions`' arm of a pair guarantees the positions' runs at `queries`. -/
def positionsPosts : List CalleePost :=
  (List.range leanPcsPairs).map fun p ↦
    (specId levelPositionsS [leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH p, leanPcsTab Data.arr_LEAN_PCS_PAIR_CAP p], [],
      positionsRuns (192 / leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH p), [])

/-- `level_positions`' arm of a pair guarantees, behind the windows pointer of each query it
decodes, the cells of the pair's windows and one more (`windowsPtrRuns`): what the level's tree
reads. -/
def windowsPosts : List CalleePost :=
  (List.range leanPcsPairs).map fun p ↦
    (specId levelPositionsS
        [leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH p, leanPcsTab Data.arr_LEAN_PCS_PAIR_CAP p], [], [],
      windowsPtrRuns (192 / leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH p)
        ((leanPcsTab Data.arr_LEAN_PCS_PAIR_DEPTH p - leanPcsTab Data.arr_LEAN_PCS_PAIR_CAP p) / qw + 1))

/-- A tree guarantees the folds' run past the positions, below `n_g`'s exponent. -/
def treePost (t : FnId) : CalleePost := (t, [], [⟨⟨[(0, 1)], qFold⟩, 1, .num 0, .val 3⟩], [])

/-- `plus_one_run`'s arm of a size guarantees the run of as many cells at `out`. -/
def plusPosts : List CalleePost :=
  (List.range (guest_const% LEAN_PCS_N_SIZES)).map fun a ↦
    (plusOneRunNames.getD (leanPcsMinVars + a) 0, [],
        [⟨⟨[(0, 1)], 0⟩, 1, .num 0, .num (leanPcsMinVars + a)⟩], [])

/-- What level `0`'s obligations cite of its callees: at return, and before its tree
(`windowsPosts`). -/
def firstPosts : List CalleePost :=
  foldPosts ++ pointPosts ++ positionsPosts ++ windowsPosts ++ [treePost fn_idx% «lean_pcs_tree__L1_L6»]

/-- What a level between's obligations cite of its callees: at return, and before its tree
(`windowsPosts`). -/
def levelPosts : List CalleePost :=
  foldPosts ++ pointPosts ++ positionsPosts ++ windowsPosts ++ [treePost fn_idx% «lean_pcs_tree__L0_L5»]

/-- The final level guarantees the run of its challenges at `pt`: the level's `LEAN_PCS_FOLD`, then one
more than `yrsel`'s exponent. -/
def finalRunPost : CalleePost :=
  (fn_idx% «lean_pcs_final», [], [⟨⟨[(2, 1)], 0⟩, 1, .num 0, .mono ⟨[(4, 1)], leanPcsFold + 1⟩⟩], [])

/-- What `lean_pcs_open`'s obligation cites of its callees, before it enters the glued weights' loop. -/
def openPosts : List CalleePost := plusPosts ++ [finalRunPost]

/-- **The callees' static guarantees their obligations cite** (`FnReg.semPostOf`): the levels' at
return and before their tree, the final level's before its tree (`windowsPosts`), `lean_pcs_open`'s
before it enters the glued weights' loop. -/
def semPosts : List (FnId × List CalleePost) :=
  [(fn_idx% «lean_pcs_level__L1_L6», firstPosts), (fn_idx% «lean_pcs_level__L0_L5», levelPosts),
    (fn_idx% «lean_pcs_final», windowsPosts), (fn_idx% «lean_pcs_open», openPosts)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
