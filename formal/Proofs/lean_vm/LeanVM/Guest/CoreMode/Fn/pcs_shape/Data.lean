/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Data

  The routing data of the shape record's family (`CoreMode/FnReg.lean`): the callers of the
  functions it is carried to, and the stream link of the functions that read a leanPCS opening's
  stream.
-/

module

public meta import LeanVM.Guest.CoreRef
public meta import LeanVM.Guest.KernelLit
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Core
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.B2C.Defs
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.CoreMode.Fam.PcsStaticRuns
public import LeanVM.Guest.CoreMode.Fam.PcsWindowsRuns
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.B1.Pcs.Shape
public import LeanVM.Guest.B1.Eq.MeaningP
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_open

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.CoreMode LeanVM.Guest.B1
    LeanVM.Guest.B1.Pcs

@[expose] public section

/-- **The callers of the functions the shape record is carried to** (`Res.callersM`): `pcs_open`
enters level `0`, the final level and its two loops, which enter the levels between and the glued
weights; a level enters its tree, which enters `pcs_queries` at its base; and the chain from
`main`'s loop over the raw leanPCS statements down to `pcs_open`. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «pcs_open_loop0», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_open_loop1», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_level__L1_L6», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_level__L0_L5», [fn_idx% «pcs_open_loop0»]),
    (fn_idx% «pcs_final», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_glued», [fn_idx% «pcs_open_loop1»]),
    (fn_idx% «pcs_tree__L1_L6», [fn_idx% «pcs_level__L1_L6»]),
    (fn_idx% «pcs_tree__L0_L5», [fn_idx% «pcs_level__L0_L5», fn_idx% «pcs_final»]),
    (fn_idx% «pcs_queries__L0_L1», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L2», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L3», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L4», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L1_L1», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L2», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L3», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L4», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «main_loop5», [fn_idx% «main»]),
    (fn_idx% «verify_lean_pcs_statement», [fn_idx% «main_loop5»]),
    (fn_idx% «verify_lean_pcs_statement_loop0», [fn_idx% «verify_lean_pcs_statement»]),
    (fn_idx% «pcs_claim_opening», [fn_idx% «verify_lean_pcs_statement_loop0»]),
    (fn_idx% «pcs_open», [fn_idx% «pcs_claim_opening»])]

/-- The cell of `pcs_open`'s frame that holds its stream (`B2C.cert`). -/
kernel_lit compiled streamCell : ℕ := B2C.cert fn_idx% «pcs_open» (.n (val% «pcs_open» "stream"))

/-- The length of the stream `pcs_open` hints. -/
def streamCap : ℕ := guest_const% PCS_STREAM_CAP

/-- **The functions with a linked stream** (`CoreMode.lkK`): the levels' loop, the levels and the
final level read `pcs_open`'s stream, the run `[0, PCS_STREAM_CAP)` at the word their link names. -/
def lkLoops : List (FnId × ℕ) :=
  [(fn_idx% «pcs_open_loop0», streamCap), (fn_idx% «pcs_level__L1_L6», streamCap),
    (fn_idx% «pcs_level__L0_L5», streamCap), (fn_idx% «pcs_final», streamCap)]

/-- A contract with no entry set, the return set `post`, and the stream `h` header hops above its
frame (`SemC.lk`). -/
def streamSem (np nr h : ℕ) (post : Reader → List E → K → Prop) : SemC :=
  ⟨np, nr, fun _ _ _ ↦ False, post, some (h, streamCell, streamCap)⟩

/-- The contract of the levels' loop, `pcs_open_loop0`: one hop below `pcs_open`; at return the
cells of the levels from its counter on (`levelLoopPost`). -/
def streamLoopSem : SemC := streamSem 6 0 1 levelLoopPost

/-- The contract of level `0`, `pcs_level__L1_L6`: one hop below `pcs_open`; at return its record's
cells (`levelPost 0`). -/
def streamFirstSem : SemC := streamSem 4 0 1 (levelPost 0)

/-- The contract of the levels between, `pcs_level__L0_L5`: one hop below the loop, two below
`pcs_open`; at return its record's cells and its challenges (`levelPost pcsFold`). -/
def streamLevelSem : SemC := streamSem 4 0 2 (levelPost pcsFold)

/-- The contract of the final level, `pcs_final`: one hop below `pcs_open`; at return its challenges
(`finalPost`). -/
def streamFinalSem : SemC := streamSem 5 2 1 finalPost

/-- **Their semantic contracts** (`FnReg.semOf`): the stream linked, and what each gives written at
return. -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «pcs_open_loop0», streamLoopSem), (fn_idx% «pcs_level__L1_L6», streamFirstSem),
    (fn_idx% «pcs_level__L0_L5», streamLevelSem), (fn_idx% «pcs_final», streamFinalSem)]

/-- **Their obligations are proved by hand** (`CoreMode.semB`), and `pcs_open`'s, which calls them:
no run exempt but the linked stream's. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «pcs_open_loop0», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_level__L1_L6», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_level__L0_L5», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_final», (fun _ ↦ false), fun _ ↦ false),
    (fn_idx% «pcs_open», (fun _ ↦ false), fun _ ↦ false)]

/-! ## The static guarantees the return sets rest on (`FnReg.semPostOf`) -/

/-- What an obligation cites of one callee's heap signature: the callee, and the cells, runs,
pointer facts and pointer runs it guarantees at return. -/
abbrev CalleePost : Type :=
    FnId × List CCell × List CRun × List (CCell × List ℕ) × List (CRun × List ℕ)

/-- The fold rounds' arms, by grind bits. -/
def foldArmIds : List FnId :=
  [fn_idx% «pcs_fold_rounds__L0», fn_idx% «pcs_fold_rounds__L1», fn_idx% «pcs_fold_rounds__L2»,
    fn_idx% «pcs_fold_rounds__L3», fn_idx% «pcs_fold_rounds__L4», fn_idx% «pcs_fold_rounds__L5»,
    fn_idx% «pcs_fold_rounds__L6», fn_idx% «pcs_fold_rounds__L7», fn_idx% «pcs_fold_rounds__L8»,
    fn_idx% «pcs_fold_rounds__L9», fn_idx% «pcs_fold_rounds__L10», fn_idx% «pcs_fold_rounds__L11»,
    fn_idx% «pcs_fold_rounds__L12», fn_idx% «pcs_fold_rounds__L13», fn_idx% «pcs_fold_rounds__L14»,
    fn_idx% «pcs_fold_rounds__L15», fn_idx% «pcs_fold_rounds__L16»]

/-- The closing rounds' arms, by rounds from one. -/
def closingIds : List FnId :=
  [fn_idx% «pcs_closing__L1», fn_idx% «pcs_closing__L2», fn_idx% «pcs_closing__L3»,
    fn_idx% «pcs_closing__L4», fn_idx% «pcs_closing__L5»]

/-- Each fold arm guarantees the challenges' run at `alphas`, below `rounds_g`'s exponent. -/
def foldPosts : List CalleePost :=
  foldArmIds.map fun g ↦ (g, [], [⟨⟨[(3, 1)], 0⟩, 1, .num 0, .val 5⟩], [], [])

/-- The closing's arm of `k + 1` rounds guarantees the `k + 1` cells at `tail`. -/
def closingPosts : List CalleePost :=
  (List.range 5).map fun k ↦
      (closingIds.getD k 0, (List.range (k + 1)).map fun j ↦ ⟨[(3, 1)], j⟩, [], [], [])

/-- `squeeze_point_from`'s arm of `mu` words guarantees them at `point`: as cells in its two
smallest sizes, as one run from the third on. -/
def pointPosts : List CalleePost :=
  (List.range pcsMus).map fun m ↦ (spfName (m + pcsMuMin),
    (if m < 2 then (List.range (m + pcsMuMin)).map fun j ↦ (⟨[(2, 1)], j⟩ : CCell) else []),
    (if m < 2 then [] else [slotRun 2 (m + pcsMuMin)]), [], [])

/-- `level_positions`' arm of a pair guarantees the positions' runs at `queries`. -/
def positionsPosts : List CalleePost :=
  (List.range pcsPairs).map fun p ↦
    (specId levelPositionsS [pcsTab Data.arr_PCS_PAIR_DEPTH p, pcsTab Data.arr_PCS_PAIR_CAP p], [],
      positionsRuns (192 / pcsTab Data.arr_PCS_PAIR_DEPTH p), [], [])

/-- `level_positions`' arm of a pair guarantees, behind the windows pointer of each query it
decodes, the cells of the pair's windows and one more (`windowsPtrRuns`): what the level's tree
reads. -/
def windowsPosts : List CalleePost :=
  (List.range pcsPairs).map fun p ↦
    (specId levelPositionsS
        [pcsTab Data.arr_PCS_PAIR_DEPTH p, pcsTab Data.arr_PCS_PAIR_CAP p], [], [], [],
      windowsPtrRuns (192 / pcsTab Data.arr_PCS_PAIR_DEPTH p)
        ((pcsTab Data.arr_PCS_PAIR_DEPTH p - pcsTab Data.arr_PCS_PAIR_CAP p) / qw + 1))

/-- A tree guarantees the folds' run past the positions, below `n_g`'s exponent. -/
def treePost (t : FnId) : CalleePost := (t, [], [⟨⟨[(0, 1)], qFold⟩, 1, .num 0, .val 3⟩], [], [])

/-- `plus_one_run`'s arm of a size guarantees the run of as many cells at `out`. -/
def plusPosts : List CalleePost :=
  (List.range (guest_const% PCS_N_SIZES)).map fun a ↦
    (plusOneRunNames.getD (pcsMinVars + a) 0, [],
        [⟨⟨[(0, 1)], 0⟩, 1, .num 0, .num (pcsMinVars + a)⟩], [], [])

/-- What level `0`'s obligations cite of its callees: at return, and before its tree
(`windowsPosts`). -/
def firstPosts : List CalleePost :=
  foldPosts ++ pointPosts ++ positionsPosts ++ windowsPosts ++ [treePost fn_idx% «pcs_tree__L1_L6»]

/-- What a level between's obligations cite of its callees: at return, and before its tree
(`windowsPosts`). -/
def levelPosts : List CalleePost :=
  foldPosts ++ pointPosts ++ positionsPosts ++ windowsPosts ++ [treePost fn_idx% «pcs_tree__L0_L5»]

/-- What the final level's obligations cite of its callees: at return, and before its tree
(`windowsPosts`). -/
def finalPosts : List CalleePost := foldPosts ++ closingPosts ++ windowsPosts

/-- **The callees' static guarantees their obligations cite** (`FnReg.semPostOf`): the levels' and
the final level's at return and before their tree, `pcs_open`'s before it enters the glued weights'
loop. -/
def semPosts : List (FnId × List CalleePost) :=
  [(fn_idx% «pcs_level__L1_L6», firstPosts), (fn_idx% «pcs_level__L0_L5», levelPosts),
    (fn_idx% «pcs_final», finalPosts), (fn_idx% «pcs_open», plusPosts)]

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
