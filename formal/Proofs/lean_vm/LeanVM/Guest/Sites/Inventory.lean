module

public import LeanVM.Guest.Sites.Check
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.Guest.Data.ValNames.aggregate_claims
public import LeanVM.Guest.Fast.WhirTables
public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.Fast.SphincsTables
public import LeanVM.Guest.Fast.FunctionNames
public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.B1.Whir.Calls
public import LeanVM.Guest.B1.Whir.Witness
public import LeanVM.Guest.B1.LeanPcs.Witness
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_opening_proof»
import LeanVM.Guest.Data.ValNames.«lean_pcs_open»
import LeanVM.Guest.Data.ValNames.«lean_pcs_level__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_final»
import LeanVM.Guest.Data.ValNames.«merge_lean_pcs_statements»
import LeanVM.Guest.Data.ValNames.«lean_pcs_tree__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L_loop0»
import Clean.Circuit.Explicit
import Mathlib.Data.List.GetD

/-!
# The decoder's frame reads

Every frame word the decoder's readers read (`Fast.decWitN`, `decIv`, `decStmt`, through
the frame map `Fast.frameVFastN`), as sites (`Sites/Check.lean`): rows of reads, each row a
function, a base value and the offsets its reader adds, by the reader's own index functions and
tables. `Sites/Cells.lean` (generated) holds their cells and proves them the certificates'
(`Site.Ok`).

* `main`: its whole row (its cells are few, its readers many);
* `main_loop3` (leanXMSS), `main_loop4` and `sp_layer` (leanSPHINCS): the words of their owner
  tables (`Fast.xmssTabs`, `Fast.spTabs`); the signatures' hinted values are in the `KECCAK` rows;
* `da_verify` and its callees, `aggregate_claims`, `verify_sub`: their words;
* WHIR (`vsPiOfN`): `open_stacked`'s cursor word and its dispatches' arguments and returns
  (`osCallsTab`), `level_queries`' words, and per `opening_queries` shape its words, its first
  position's function's words and siblings and its loop's words, rows and siblings (`oqsOfN`,
  `oqFirstW`, `oqIterOf`), padded to the longest row and path; a level-0 row's words in the frame
  of its row's call (`level0_row`, `level0_rows`), per count of zero lanes;
* leanPCS (`B1.LeanPcs.leanPcsWitOf`): the words of `verify_lean_pcs_statement` and of its callees
  the witness reads, down to `lean_pcs_path` (`leanPcsPathVals`) and a `shake_window`'s or
  `shake_part`'s frame (`leanPcsShakeVals`), per level kind, window count and tie; a merge's
  (`B1.LeanPcs.mergeHashesOf`): the words of `merge_lean_pcs_statements`.

The kernel evaluates every row (`Sites/Cells.lean`), so the rows read tables by `getN` and force
the part of a key the row depends on (`natSeq`); `osWord_eq`, `getN_eq`, `natSeq_eq`: the readers'
forms. `all` lists the sites in order: `scripts/decoder-table-chunks` names their cells by them.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- At each key `d < n`, function `j`'s value `f d`: rows of one read. -/
def line (n j : ℕ) (f : ℕ → ℕ) : Site := .rows n 1 fun d ↦ ⟨j, f d, []⟩

/-- At each key `d < n`, the read `f d`. -/
def pts (n : ℕ) (f : ℕ → ℕ × ℕ) : Site := .rows n 1 fun d ↦ ⟨(f d).1, (f d).2, []⟩

/-- The reads of a list, one a key. -/
def ofList (l : List (ℕ × ℕ)) : Site := pts l.length (getN l · (0, 0))

/-! ## `main` -/

/-- `main`'s cells. -/
def mainRow : Site := .whole (fn_idx% «main»)

/-! ## leanXMSS (`Fast/Xmss.lean`) and leanSPHINCS (`Fast/Sphincs.lean`) -/

/-- `main_loop3`'s words leanXMSS's reader reads (`xmssWordsList`). -/
def xmssFrame : Site := line xmssWordsList.length (fn_idx% main_loop3) (getN xmssWordsList · 0)

/-- `main_loop4`'s words leanSPHINCS's reader reads (`spWordsList`). -/
def sphincsFrame : Site := line spWordsList.length (fn_idx% main_loop4) (getN spWordsList · 0)

/-- `sp_layer`'s words leanSPHINCS's reader reads in each layer's frame (`spLayerWordsList`). -/
def layerFrame : Site := line spLayerWordsList.length (fn_idx% sp_layer) (getN spLayerWordsList · 0)

/-! ## DA, the batching's hints, `verify_sub` -/

/-- `da_verify`'s and its callees' words (`dvWitN`), the cell check's symbols last. -/
def daWords : Site := ofList <|
  [(fn_idx% da_verify, val% «da_verify» "n_blob_g"),
    (fn_idx% da_verify, val% «da_verify» "weights"),
    (fn_idx% da_verify, val% «da_verify» "roots"), (fn_idx% da_verify, 8),
    (fn_idx% da_verify_loop0, 4), (fn_idx% da_verify_loop0, 5), (fn_idx% da_verify_blob, 1),
    (fn_idx% da_verify_blob_loop0, 4), (fn_idx% da_verify_blob_loop0, 5),
    (fn_idx% da_verify_blob_loop0, 6), (fn_idx% da_verify_blob_loop0, 7)] ++
    (List.range 128).map fun j ↦ (fn_idx% da_verify_cell, j + 1)

/-- `aggregate_claims`' words (`aggHints`). -/
def aggWords : Site := line 2 (fn_idx% aggregate_claims)
  (getN [val% «aggregate_claims» "bc_msgs", val% «aggregate_claims» "bytecode_star"] · 0)

/-- `verify_sub`'s words: the selectors, the stream and its target, then `open_stacked`'s
arguments and returns (`vsOsArgs`, `vsOsRets`). -/
def vsWords : List ℕ :=
  [val% «verify_sub» "size_sel", val% «verify_sub» "rate_sel", val% «verify_sub» "stream",
    val% «verify_sub» "cursor@3",
    val% «verify_sub» "rate_sel", val% «verify_sub» "sumcheck_target~1", val% «verify_sub» "target@151",
    val% «verify_sub» "x@9", val% «verify_sub» "x@10", val% «verify_sub» "g_total",
    val% «verify_sub» "cursor@3", val% «verify_sub» "sumcheck_target~3",
    val% «verify_sub» "g_squares",
    val% «verify_sub» "sumcheck_target", val% «verify_sub» "point", val% «verify_sub» "point1",
    val% «verify_sub» "inner_total", val% «verify_sub» "yr_at_tail"]

/-- `verify_sub`'s words (`vsWords`). -/
def verifySubWords : Site := line vsWords.length (fn_idx% verify_sub) (getN vsWords · 0)

/-! ## WHIR (`Fast/Whir.lean`) -/

/-- No call. -/
def osNone : OsCall := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

/-- The most dispatches of a size and rate. -/
def osMaxCalls : ℕ := (osCallsTab.map List.length).foldl max 0

/-- Dispatch `ci` of entry `j` (`osCallsTab`). -/
def osCallAt (j ci : ℕ) : OsCall := getN (getN osCallsTab j []) ci osNone

/-- A dispatch's argument `t`, `t < 6`, or return `t - 6`. -/
def osWord (c : OsCall) (t : ℕ) : ℕ :=
  if t < 6 then getN c.args t 0 else getN c.rets (t - 6) 0

/-- A dispatch of six arguments, or none, has its words in its arguments and returns. -/
theorem osWord_eq (c : OsCall) (h : c.args.length = 6 ∨ c = osNone) (t : ℕ) :
    osWord c t = (appN c.args c.rets).getD t 0 := by
  rw [osWord, appN_eq, getN_eq, getN_eq]
  rcases h with h | rfl
  · split_ifs with ht
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega), h]
  · simp [osNone]

/-- `open_stacked__L{m}`'s cursor word (`osCur`). -/
def osWord9 : Site := pts ligNSizes fun m ↦ (openStackedIdx m, osCur)

/-- Row `j · osMaxCalls + ci`, read `t < 9`: entry `j`'s dispatch `ci`'s word `t` (`osWord`), in
`open_stacked__L{j % ligNSizes}`'s frame. -/
def osCallWords : Site :=
  .rows (osCallsTab.length * osMaxCalls) 9 fun q ↦ natSeq q fun q ↦
    ⟨openStackedIdx (q / osMaxCalls % ligNSizes), 0,
      appN (osCallAt (q / osMaxCalls) (q % osMaxCalls)).args
        (osCallAt (q / osMaxCalls) (q % osMaxCalls)).rets⟩

/-- The `level_queries` words a dispatch `c` reads (`levelOsN`): its `opening_queries` call's
arguments (`lqOqArgsV`: the cap's leaves and their flags, where the rows read what they fold by, the caller's
queries and tables, the constants `g^iters` and `odd_g`, `g^(n - 1)`, the zeros), then the cap. -/
def lqVals (c : OsCall) : List ℕ :=
  (lqOqArgsV c.queries c.base (oqShapeAt c.sh).folds c.cd).map (·.idx) ++
    [lqCap (lqTabEnd c.base (oqShapeAt c.sh).folds)]

/-- Row `j · osMaxCalls + ci`, read `t < 10`: the dispatch's `level_queries` word `t` (`lqVals`). -/
def lqWords : Site :=
  .rows (osCallsTab.length * osMaxCalls) 10 fun q ↦ natSeq q fun q ↦
    ⟨(osCallAt (q / osMaxCalls) (q % osMaxCalls)).lq, 0,
      lqVals (osCallAt (q / osMaxCalls) (q % osMaxCalls))⟩

/-- The number of `opening_queries` shapes. -/
def nShapes : ℕ := openingQueriesLoops.length

/-- A dispatch of shape `sh`: its `opening_queries` specialization and loop are the shape's. -/
def oqRep (sh : ℕ) : OsCall := (osCallsTab.flatten.find? (·.sh == sh)).getD osNone

/-- Shape `sh`'s parameters. -/
def oqS (sh : ℕ) : Oq := (oqShapeAt sh).oq

/-- The longest row and path, in values: rows of at most `64` values, paths of at most `24`
levels. -/
def oqRowMax : ℕ := 64
def oqSibMax : ℕ := 48

/-- The loop's arguments' values (`oqLoopArgs`). -/
def oqArgs (s : Oq) : List ℕ :=
  [oqMN, oqMLoopLinks s, oqMQueries, oqMNLast, oqMZeros, oqMEqw, oqMTabs, oqMCap, oqMFlags]

/-- The loop's arguments' value `t` (`oqLoopArgs`). -/
def oqArgVal (s : Oq) (t : ℕ) : ℕ := (oqArgs s).getD t 0

/-- The first position's function's arguments' values in `opening_queries`' frame
(`oqFirstArgs`). -/
def oqFirstVals : List ℕ :=
  [oqMCap, oqMFlags, oqMEqw, oqMQueries, 14, oqMTabs, oqMNLast, oqMZeros]

/-- The first position's words in its function's frame (`oqFirstW`): its zero lanes, its row's
call's arguments (the challenges, its record) and returns. -/
def oqOddVals : List ℕ := [oqFZeros, oqFEqw, 13, 15, 16]

/-- A level-0 iteration's words in the loop's frame (`oqIterOf`): its zero lanes, its rows'
call's arguments (the challenges, the two records) and returns. -/
def oqL0Vals : List ℕ := [oqZeros, oqEqw, 18, 24, 27, 28, 29, 30]

/-- A loop iteration's position `q`: its record's value and its run's address' (`oqIterOf`). -/
def oqQ (s : Oq) (q : ℕ) : ℕ × ℕ :=
  if s.base = 1 then (if q = 0 then (18, oqAa) else (24, oqAb s)) else (16, oqA0 s)

/-- A path's value `j` after its run's address: level `j / 2`'s sibling's cell `j % 2`
(`oqSib`). -/
def oqSibVal (j : ℕ) : ℕ := 1 + 4 * (j / 2) + j % 2

/-- A path's values after its run's address (`oqSibVal`). -/
def oqSibVals : List ℕ := (List.range oqSibMax).map oqSibVal

/-- Row `sh`, read `t < 5`: the first position's word `t` in its function's frame
(`oqOddVals`). -/
def oqFnOdd : Site := .rows nShapes 5 fun sh ↦ ⟨(oqRep sh).first, 0, oqOddVals⟩

/-- Row `sh`, read `j < oqSibMax`: the first position's path value `j` (`oqSibsOf`). -/
def oqFnSibs : Site := .rows nShapes oqSibMax fun sh ↦ ⟨(oqRep sh).first, oqAf, oqSibVals⟩

/-- Row `sh`, read `t < 9`: the loop's argument `t` (`oqLoopArgs`). -/
def oqFnArgs : Site := .rows nShapes 9 fun sh ↦ ⟨(oqRep sh).fn, 0, oqArgs (oqS sh)⟩

/-- Row `sh`, read `t < 8`: the first position's function's argument `t` in `opening_queries`'
frame (`oqFirstVals`). -/
def oqFnFirst : Site := .rows nShapes 8 fun sh ↦ ⟨(oqRep sh).fn, 0, oqFirstVals⟩

/-- Row `sh`, read `t < 8`: a level-0 iteration's word `t` in the loop's frame (`oqL0Vals`). -/
def oqLoopL0 : Site := .rows nShapes 8 fun sh ↦ ⟨(oqRep sh).loop, 0, oqL0Vals⟩

/-- Key `2 sh + q`: the loop iteration's position `q`'s record. -/
def oqLoopHeads : Site := pts (nShapes * 2) fun d ↦
  natSeq (d / 2) fun sh ↦ ((oqRep sh).loop, (oqQ (oqS sh) (d % 2)).1)

/-- Row `sh`, read `j < oqRowMax`: a deeper level's position's row value `oqB0 + j`. -/
def oqLoopRows : Site :=
  .rows nShapes oqRowMax fun sh ↦ ⟨(oqRep sh).loop, oqB0, List.range oqRowMax⟩

/-- Row `2 sh + q`, read `j < oqSibMax`: position `q`'s path value `j`. -/
def oqLoopSibs : Site := .rows (nShapes * 2) oqSibMax fun d ↦
  natSeq (d / 2) fun sh ↦ ⟨(oqRep sh).loop, (oqQ (oqS sh) (d % 2)).2, oqSibVals⟩

/-- Row `z < 128`, read `j < 32`: the first position's row's cell `j` (`l0Cell`), in the frame of
`level0_row`'s arm `z` (`l0Row z l0B`). -/
def l0RowCells : Site := .rows 128 32 fun z ↦ ⟨level0RowFns.getD z 1, 0, (List.range 32).map (l0Cell z l0B)⟩

/-- A level-0 iteration's row `q`'s first value in `level0_rows`' frame, at `z` zero lanes. -/
def l0Base (z q : ℕ) : ℕ := if q = 0 then l0B0 else l0B1 z

/-- Row `2 z + q`, `z < 128`, read `j < 32`: a level-0 iteration's row `q`'s cell `j`, in the
frame of `level0_rows`' arm `z` (`l0Row z l0B0`, `l0Row z (l0B1 z)`). -/
def l0RowsCells : Site := .rows (128 * 2) 32 fun d ↦
  natSeq d fun d ↦ ⟨level0RowsFns.getD (d / 2) 1, 0, (List.range 32).map (l0Cell (d / 2) (l0Base (d / 2) (d % 2)))⟩

/-- **The dispatches fit the sites**: six arguments and three returns each, a shape's
specialization and loop its representative's, every row and path within the padding. -/
theorem osCalls_fit :
    (osCallsTab.flatten.all fun c ↦ c.args.length == 6 && c.rets.length == 3 &&
      decide (c.sh < nShapes) && c.fn == (oqRep c.sh).fn && c.loop == (oqRep c.sh).loop) &&
    ((List.range nShapes).all fun sh ↦
      decide ((oqS sh).I ≤ oqRowMax) && decide ((oqS sh).ncells ≤ oqRowMax) &&
        decide (2 * (oqS sh).pd ≤ oqSibMax)) = true := by
  decide +kernel

/-- **A dispatch's base is its shape's**, and its first path's function is its shape's
representative's. -/
theorem osCalls_first :
    (osCallsTab.flatten.all fun c ↦ c.base == (oqS c.sh).base && c.first == (oqRep c.sh).first) = true := by
  decide +kernel

/-! ## leanPCS (`B1/LeanPcs/Witness.lean`) -/

section LeanPcs

open LeanVM.Guest.B1.LeanPcs

/-- The words of `verify_lean_pcs_statement` (`leanPcsWitOf`), `lean_pcs_claim_opening_proof` and
`lean_pcs_open` (`leanPcsOpeningProofOf`, `leanPcsLevelOf`), `lean_pcs_final` (`leanPcsLevelOf`), and
`merge_lean_pcs_statements` (`mergeHashesOf`). -/
def leanPcsWordsList : List (ℕ × ℕ) :=
  [(fn_idx% «verify_lean_pcs_statement», val% «verify_lean_pcs_statement» "hl"),
    (fn_idx% «verify_lean_pcs_statement», val% «verify_lean_pcs_statement» "tabs"),
    (fn_idx% «verify_lean_pcs_statement», val% «verify_lean_pcs_statement» "last"),
    (fn_idx% «lean_pcs_claim_opening_proof», val% «lean_pcs_claim_opening_proof» "nsel"),
    (fn_idx% «lean_pcs_claim_opening_proof», val% «lean_pcs_claim_opening_proof» "point"),
    (fn_idx% «lean_pcs_claim_opening_proof», val% «lean_pcs_claim_opening_proof» "crec"),
    (fn_idx% «lean_pcs_claim_opening_proof», val% «lean_pcs_claim_opening_proof» "oodp"),
    (fn_idx% «lean_pcs_open», val% «lean_pcs_open» "chain"), (fn_idx% «lean_pcs_open», val% «lean_pcs_open» "shape"),
    (fn_idx% «lean_pcs_open», val% «lean_pcs_open» "pt"), (fn_idx% «lean_pcs_open», val% «lean_pcs_open» "stream"),
    (fn_idx% «lean_pcs_open», val% «lean_pcs_open» "claim"),
    (fn_idx% «lean_pcs_open», val% «lean_pcs_open» "yr_at_tail"),
    (fn_idx% «lean_pcs_final», val% «lean_pcs_final» "queries"), (fn_idx% «lean_pcs_final», val% «lean_pcs_final» "r0"),
    (fn_idx% «lean_pcs_final», val% «lean_pcs_final» "r1"), (fn_idx% «lean_pcs_final», val% «lean_pcs_final» "r2"),
    (fn_idx% «merge_lean_pcs_statements», val% «merge_lean_pcs_statements» "hl"),
    (fn_idx% «merge_lean_pcs_statements», val% «merge_lean_pcs_statements» "m[0]"),
    (fn_idx% «merge_lean_pcs_statements», val% «merge_lean_pcs_statements» "m[1]")]

/-- Key `t`: read `t` of `leanPcsWordsList`. -/
def leanPcsWords : Site := ofList leanPcsWordsList

/-- `lean_pcs_level`'s words (`leanPcsLevelOf`): its queries and the root its tree returns. -/
def leanPcsLevelVals : List ℕ :=
  [valf% «lean_pcs_level» "queries", valf% «lean_pcs_level» "r0", valf% «lean_pcs_level» "r1",
    valf% «lean_pcs_level» "r2"]

/-- Row `i < 2`, read `t < 4`: word `t` of `lean_pcs_level`'s specialization of level `i`
(`leanPcsLevelVals`). -/
def leanPcsLevelWords : Site := .rows 2 4 fun i ↦ ⟨levelFn i, 0, leanPcsLevelVals⟩

/-- `lean_pcs_tree`'s words at level `i`'s specialization (`leanPcsWalkOf`, `leanPcsPhaseOf`): its
cap, the pointers to the cap's leaves and to their flags, and the table its rows fold by. -/
def leanPcsTreeVals (i : ℕ) : List ℕ :=
  [treeCapVal i, treeLeavesVal i, treeReachedVal i, treeTabVal i]

/-- Row `i < 2`, read `t < 4`: word `t` of `lean_pcs_tree`'s specialization of level `i`
(`leanPcsTreeVals`). -/
def leanPcsTreeWords : Site := .rows 2 4 fun i ↦ ⟨treeFn i, 0, leanPcsTreeVals i⟩

/-- `lean_pcs_queries`' words (`leanPcsWalkOf`): its paths' records and `g^(queries - 1)`. -/
def leanPcsQueriesVals : List ℕ := [valf% «lean_pcs_queries» "links", valf% «lean_pcs_queries» "n_last"]

/-- Row `4 i + (w - 1)`, `i < 2`, `1 ≤ w ≤ 4`, read `t < 2`: word `t` of `lean_pcs_queries`'
specialization of level `i` at `w` windows (`leanPcsQueriesVals`). -/
def leanPcsQueriesWords : Site := .rows 8 2 fun q ↦ natSeq q fun q ↦
  ⟨queriesFn (q / 4) (q % 4 + 1), 0, leanPcsQueriesVals⟩

/-- The words of `lean_pcs_queries`' loop (`walkedAt`): the query's record, the leaf's node's pointer
and the tie. -/
def leanPcsLoopVals : List ℕ :=
  [valf% «lean_pcs_queries» «_loop0» "query", valf% «lean_pcs_queries» «_loop0» "leaf",
    valf% «lean_pcs_queries» «_loop0» "slot[1]"]

/-- Row `4 i + (w - 1)`, read `t < 3`: word `t` of the loop of `lean_pcs_queries`' specialization of
level `i` at `w` windows (`leanPcsLoopVals`). -/
def leanPcsLoopWords : Site := .rows 8 3 fun q ↦ natSeq q fun q ↦
  ⟨queriesLoopFn (q / 4) (q % 4 + 1), 0, leanPcsLoopVals⟩

/-- Key `t < LANES_0 / 2`: cell `t` of the row in `lean_pcs_leaf0`'s frame (`leafRow`). -/
def leanPcsLeaf0Row : Site := line (leanPcsLanes0 / 2) (leafFn 0) (leafRowVal 0 + ·)

/-- Key `t < LEAN_PCS_ROW_CELLS`: cell `t` of the row in `lean_pcs_leaf1`'s frame (`leafRow`). -/
def leanPcsLeaf1Row : Site := line leanPcsRowCells (leafFn 1) (leafRowVal 1 + ·)

/-- The reads of a `lean_pcs_path` row. -/
def leanPcsPathReads : ℕ := 20

/-- **Word `t` of `lean_pcs_path` at the tie `c` and `w` windows** (`pathWitness`), the leaf's
pointer where a read is not the specialization's:

* `0`: the leaf's pointer; `1`: the hinted owner, under a tie below the cap's leaves;
* `2 + 3 v + j`, `v < 4`: window `v`'s selector, the node it starts from and its run
  (`walkFrames`), for the windows the tie walks whole;
* `14 + j`: the part's selector, the node it starts from and its run (`partFrame`);
* `17 + j`: the leaf's node's cells where no level is hashed (`pathLeafNode`). -/
def leanPcsPathVal (c w t : ℕ) : ℕ :=
  if t = 1 then (if 3 ≤ c then ppOwner (c - 3) else ppLeaf.idx)
  else if 2 ≤ t ∧ t < 14 then
    (if (t - 2) / 3 < (if c < 2 then w else if c = 2 then 0 else ppI w (c - 3)) then
      (if (t - 2) % 3 = 0 then pwAt (if c < 2 then ppReachK c else ppMergeK (c - 3)) ((t - 2) / 3)
        else if (t - 2) % 3 = 1 then
          (pwUp ppLeaf (if c < 2 then ppReachK c else ppMergeK (c - 3)) ((t - 2) / 3)).idx
        else pwRun (if c < 2 then ppReachK c else ppMergeK (c - 3)) ((t - 2) / 3))
    else ppLeaf.idx)
  else if 14 ≤ t ∧ t < 17 then
    (if 3 ≤ c ∧ ppB (c - 3) ≠ 0 then
      (if t = 14 then ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w)
        else if t = 15 then
          (if ppI w (c - 3) = 0 then ppLeaf.idx
            else ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w) + 6)
        else ppRunV (ppI w (c - 3)) (ppB (c - 3)) (ppMergeX (c - 3) w))
    else ppLeaf.idx)
  else if 17 ≤ t ∧ t < 20 then
    (if c = 2 then ppSameA w + 3 + 2 * (t - 17)
      else if 3 ≤ c then ppMergeY (c - 3) w + 1 + (t - 17)
      else ppLeaf.idx)
  else ppLeaf.idx

/-- `lean_pcs_path`'s words at the tie `c` and `w` windows (`leanPcsPathVal`). -/
def leanPcsPathVals (c w : ℕ) : List ℕ := (List.range leanPcsPathReads).map (leanPcsPathVal c w)

/-- Row `ppPlace c w`, read `t < leanPcsPathReads`: word `t` of `lean_pcs_path`'s specialization
at the tie `c` and `w` windows (`leanPcsPathVals`). -/
def leanPcsPathWords : Site := .rows leanPcsPathNames.length leanPcsPathReads fun q ↦ natSeq q fun q ↦
  ⟨getN leanPcsPathNames q 0, 0,
    leanPcsPathVals (getN leanPcsPathShapes q (0, 0)).1 (getN leanPcsPathShapes q (0, 0)).2⟩

/-- The reads of a `shake_window` or `shake_part` row. -/
def leanPcsShakeReads : ℕ := 39

/-- **Word `t` of a `shake_window` or `shake_part` frame of order bits `k` and `levels` levels**
(`frameNodeIn`, `frameSibs`, `frameNodes`): the node it starts from, then at `3 + 6 r + j` level
`r`'s sibling's three cells and the three of the node above; the first value past the frame's
levels. -/
def leanPcsShakeVal (k levels t : ℕ) : ℕ :=
  if t < 3 then 1 + t
  else if (t - 3) / 6 < levels then
    (if (t - 3) % 6 < 3 then shC k ((t - 3) / 6) + (t - 3) % 6
      else shO k ((t - 3) / 6) + ((t - 3) % 6 - 3))
  else 1

/-- The words of a `shake_window` or `shake_part` frame (`leanPcsShakeVal`). -/
def leanPcsShakeVals (k levels : ℕ) : List ℕ := (List.range leanPcsShakeReads).map (leanPcsShakeVal k levels)

/-- Row `k < 64`, read `t < leanPcsShakeReads`: word `t` of `shake_window__L{k}`'s frame
(`leanPcsShakeVals`). -/
def leanPcsWindowWords : Site := .rows shakeWindowNames.length leanPcsShakeReads fun k ↦ natSeq k fun k ↦
  ⟨getN shakeWindowNames k 0, 0, leanPcsShakeVals k qw⟩

/-- Row `a < 62`, read `t < leanPcsShakeReads`: word `t` of `shake_part__L{a}`'s frame
(`leanPcsShakeVals`). -/
def leanPcsPartWords : Site := .rows shakePartNames.length leanPcsShakeReads fun a ↦ natSeq a fun a ↦
  ⟨getN shakePartNames a 0, 0, leanPcsShakeVals (partBits a) (partLevels a)⟩

end LeanPcs

/-! ## The inventory -/

/-- **Every site**, in order. -/
def all : List Site := [
  mainRow,
  xmssFrame, sphincsFrame, layerFrame,
  daWords, aggWords, verifySubWords,
  osWord9, osCallWords, lqWords,
  oqFnOdd, oqFnSibs, oqFnArgs, oqLoopL0, oqLoopHeads, oqLoopRows, oqLoopSibs,
  l0RowCells, l0RowsCells, oqFnFirst,
  leanPcsWords, leanPcsLevelWords, leanPcsTreeWords, leanPcsQueriesWords, leanPcsLoopWords, leanPcsLeaf0Row, leanPcsLeaf1Row,
  leanPcsPathWords, leanPcsWindowWords, leanPcsPartWords]

end

end LeanVM.Guest.Sites
