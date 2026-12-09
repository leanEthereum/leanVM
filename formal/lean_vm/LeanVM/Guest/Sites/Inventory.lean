module

public import LeanVM.Guest.Sites.Check
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sig_lean_sphincs
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.Fast.WhirTables
public import LeanVM.Guest.Fast.Sphincs
public import LeanVM.Guest.Fast.Xmss
public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.B1.Whir.Calls
import Clean.Circuit.Explicit

/-!
# The decoder's frame reads

Every frame word the decoder's readers read (`Fast.decWitN`, `decIv`, `decStmt`, through
the frame map `Fast.frameVFastN`), as sites (`Sites/Check.lean`): rows of reads, each row a
function, a base value and the offsets its reader adds, by the reader's own index functions and
tables. `Sites/Cells.lean` (generated) holds their cells and proves them the certificates'
(`Site.Ok`).

* `main`: its whole row (its cells are few, its readers many);
* `main_loop2` (leanXMSS): the windows' and digit groups' words, the randomizer, each chain's
  start at each arm of its group's dispatch, each level's sibling (the same cell at every arm of its
  window);
* `verify_sig_lean_sphincs` and `sp_wots` (leanSPHINCS): the randomizer, the counters' marks,
  each layer's call's words, the FORS trees' secrets and siblings and the layers' siblings (the
  same cell at every arm of their window), `sp_wots`' groups' words and chain starts at each arm;
* `da_verify` and its callees, `aggregate_claims`, `verify_sub`: their words;
* WHIR (`vsPiOfN`): `open_stacked`'s cursor word and its dispatches' arguments and returns
  (`osCallsTab`), `level_queries`' words, and per `opening_queries` shape its words, its first
  position's function's words and siblings and its loop's words, rows and siblings (`oqsOfN`,
  `oqFirstW`, `oqIterOf`), padded to the longest row and path; a level-0 row's words in the frame
  of its row's call (`level0_row`, `level0_rows`), per count of zero lanes.

The kernel evaluates every row (`Sites/Cells.lean`), so the rows read tables by `getN` and force
the part of a key the row depends on (`natSeq`); `osWord_eq`, `getN_eq`, `natSeq_eq`: the readers'
forms. `all` lists the sites in order and `splits` those whose cells are a two-level table:
`scripts/decoder-table-chunks` names their cells by them.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- At each key `d < n`, function `j`'s value `f d`: rows of one read. -/
def line (n j : ℕ) (f : ℕ → ℕ) : Site := .rows n 1 fun d ↦ ⟨j, f d, []⟩

/-- At each key `d < n`, the read `f d`. -/
def pts (n : ℕ) (f : ℕ → ℕ × ℕ) : Site := .rows n 1 fun d ↦ ⟨(f d).1, (f d).2, []⟩

/-- The reads of a list, one a key. -/
def ofList (l : List (ℕ × ℕ)) : Site := pts l.length (getN l · (0, 0))

/-- Entry `k` of row `r` (`offAt`). -/
def offR (t : List (List ℕ)) (r k : ℕ) : ℕ := getN (getN t r []) k 0

theorem offR_eq (t : List (List ℕ)) (r k : ℕ) : offR t r k = offAt t r k := by
  rw [offR, getN_eq, getN_eq, offAt]

/-! ## `main` -/

/-- `main`'s cells. -/
def mainRow : Site := .whole (fn_idx% «main»)

/-! ## leanXMSS (`Fast/Xmss.lean`) -/

/-- `main_loop2`'s leanXMSS words: the windows', the randomizer's two cells, the digit groups'
(`lxWords`). -/
def xmssWords : Site := line 31 (fn_idx% main_loop2) (getN lxWords · 0)

/-- Row `2 i + j`: cell `j` of chain `i`'s start, at each arm of its group's dispatch. -/
def xmssStartRow (q : ℕ) : Row :=
  natSeq (q / 2) fun i ↦ ⟨fn_idx% main_loop2, getN lxStartBase (i / 3) 0 + q % 2,
    getN lxStartRel (3 * lxTabIdx (i / 3) + i % 3) []⟩

/-- Row `2 i + j`, read `k < 64`: cell `j` of chain `i`'s start at arm `k` (`xmssStartRow`). -/
def xmssStarts : Site := .rows 144 64 xmssStartRow

/-- A level's offsets, its window's arms', then arm `0`'s up to `256` reads. -/
def padArms (offs : List ℕ) : List ℕ := offs ++ List.replicate (256 - offs.length) (offs.headD 0)

/-- Row `2 z + j`: cell `j` of level `z`'s sibling, at each arm of its window's dispatch (the top
window's rows past its `16` arms read arm `0`'s). -/
def xmssSibRow (q : ℕ) : Row :=
  natSeq (q / 2) fun z ↦ ⟨fn_idx% main_loop2, getN lxSibBase (lxSibWin z) 0 + q % 2,
    padArms (getN lxSibRel (lxSibIdx z) [])⟩

/-- The siblings: one cell at every arm (`xmssSibRow`). -/
def xmssSibs : Site := .arms 64 256 xmssSibRow

/-! ## leanSPHINCS (`Fast/Sphincs.lean`) -/

/-- `verify_sig_lean_sphincs`' words: the randomizer's two cells, the counters' marks
(`2 + 4 l + t`), then each layer's call's six arguments and three returns (`14 + 9 l`). -/
def spWords : List ℕ :=
  [spRandPos, spRandPos + 1] ++ spCtrPos ++
    (List.range 3).flatMap fun l ↦ spCallArgs.getD l [] ++ spCallRets.getD l []

/-- `verify_sig_lean_sphincs`' words (`spWords`). -/
def sphincsWords : Site := line spWords.length (fn_idx% verify_sig_lean_sphincs) (getN spWords · 0)

/-- Row `2 c + j`: cell `j` of FORS tree `c`'s secret, at each arm of its first window. -/
def forsSecRow (q : ℕ) : Row :=
  natSeq (q / 2) fun c ↦ ⟨fn_idx% verify_sig_lean_sphincs, getN spFwin (3 * c) 0 + q % 2, spSecRel⟩

/-- FORS's secrets: one cell at every arm (`forsSecRow`). -/
def forsSecrets : Site := .arms 56 16 forsSecRow

/-- Row `2 (10 c + z) + j`: cell `j` of FORS tree `c`'s sibling at height `z`, at each arm of `z`'s
window. -/
def forsSibRow (q : ℕ) : Row :=
  natSeq (q / 20) fun c ↦ natSeq (q / 2 % 10) fun z ↦
    ⟨fn_idx% verify_sig_lean_sphincs, getN spFwin (3 * c + Sig.pathWin z) 0 + q % 2,
      getN spForsRel z []⟩

/-- FORS's siblings: one cell at every arm (`forsSibRow`). -/
def forsSibs : Site := .arms 560 16 forsSibRow

/-- Row `2 (10 l + z) + j`: cell `j` of layer `l`'s sibling at height `z`, at each arm of `z`'s
window (the bottom layers' rows past their height repeat row `7`'s). -/
def layerSibRow (q : ℕ) : Row :=
  natSeq (q / 20) fun l ↦ natSeq (q / 2 % 10) fun z ↦
    ⟨fn_idx% verify_sig_lean_sphincs, getN spLwin (3 * l + Sig.pathWin z) 0 + q % 2,
      getN spLayerRel (10 * l + z) []⟩

/-- The layers' siblings: one cell at every arm (`layerSibRow`). -/
def layerSibs : Site := .arms 60 16 layerSibRow

/-- `sp_wots`' group `p`'s digit word. -/
def wotsGroups : Site := line 24 (fn_idx% sp_wots) (getN spGroups · 0)

/-- Row `2 i + j`: cell `j` of `sp_wots`' chain `i`'s start, at each arm of its group. -/
def spStartRow (q : ℕ) : Row :=
  natSeq (q / 2) fun i ↦ ⟨fn_idx% sp_wots, getN spGroups (i / 3) 0 + q % 2,
    getN spStartRel (3 * spTabIdx (i / 3) + i % 3) []⟩

/-- Row `2 i + j`, read `k < 64`: cell `j` of chain `i`'s start at arm `k` (`spStartRow`). -/
def wotsStarts : Site := .rows 144 64 spStartRow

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
    val% «verify_sub» "sumcheck_target~2",
    val% «verify_sub» "rate_sel", val% «verify_sub» "nxt[8]@36", val% «verify_sub» "nxt[9]@36",
    val% «verify_sub» "nxt[10]@36", val% «verify_sub» "nxt[11]@36", val% «verify_sub» "nxt[12]@36",
    val% «verify_sub» "target@144", val% «verify_sub» "x@9", val% «verify_sub» "x@10",
    val% «verify_sub» "g_total", val% «verify_sub» "sumcheck_target~2",
    val% «verify_sub» "sumcheck_target~4", val% «verify_sub» "g_squares",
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

/-- The `level_queries` words a dispatch of base `base` reads (`levelOsN`): the cap's leaves and
their flags, the hinted `g^iters` and `odd_g`, `g^(n - 1)`, the cap. -/
def lqVals (base : ℕ) : List ℕ :=
  [lqCapL base, lqFlagsL base, lqItersG, lqOddG base, lqLast base, lqCap]

/-- Row `j · osMaxCalls + ci`, read `t < 6`: the dispatch's `level_queries` word `t` (`lqVals`). -/
def lqWords : Site :=
  .rows (osCallsTab.length * osMaxCalls) 6 fun q ↦ natSeq q fun q ↦
    ⟨(osCallAt (q / osMaxCalls) (q % osMaxCalls)).lq, 0,
      lqVals (osCallAt (q / osMaxCalls) (q % osMaxCalls)).base⟩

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
  [oqMN, oqMLoopLinks s, oqMQueries, oqMNLast, oqMZeros, oqMCoefs, oqMTabs, oqMCap, oqMFlags]

/-- The loop's arguments' value `t` (`oqLoopArgs`). -/
def oqArgVal (s : Oq) (t : ℕ) : ℕ := (oqArgs s).getD t 0

/-- The first position's function's arguments' values in `opening_queries`' frame
(`oqFirstArgs`). -/
def oqFirstVals : List ℕ :=
  [oqMCap, oqMFlags, oqMCoefs, oqMQueries, 14, oqMTabs, oqMNLast, oqMZeros]

/-- The first position's words in its function's frame (`oqFirstW`): its zero lanes, its row's
call's arguments (the challenges, its record) and returns. -/
def oqOddVals : List ℕ := [oqFZeros, oqFCoefs, 13, 15, 16]

/-- A level-0 iteration's words in the loop's frame (`oqIterOf`): its zero lanes, its rows'
call's arguments (the challenges, the two records) and returns. -/
def oqL0Vals : List ℕ := [oqZeros, oqCoefs, 17, 24, 26, 27, 28, 29]

/-- A loop iteration's position `q`: its record's value and its run's address' (`oqIterOf`). -/
def oqQ (s : Oq) (q : ℕ) : ℕ × ℕ :=
  if s.base = 1 then (if q = 0 then (17, oqAa) else (24, oqAb s)) else (16, oqA0 s)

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

/-- Row `z < 64`, read `j < 64`: the first position's row value `2 + j`, in the frame of
`level0_row`'s arm `z` (`l0Row z 2`, its `64 - z` words). -/
def l0RowCells : Site := .rows 64 64 fun z ↦ ⟨level0RowFns.getD z 1, 2, List.range 64⟩

/-- A level-0 iteration's row `q`'s first value in `level0_rows`' frame, at `z` zero lanes. -/
def l0Base (z q : ℕ) : ℕ := if q = 0 then 3 else l0B1 z

/-- Row `2 z + q`, `z < 64`, read `j < 64`: a level-0 iteration's row `q`'s value `j`, in the
frame of `level0_rows`' arm `z` (`l0Row z 3`, `l0Row z (l0B1 z)`). -/
def l0RowsCells : Site := .rows (64 * 2) 64 fun d ↦
  natSeq d fun d ↦ ⟨level0RowsFns.getD (d / 2) 1, l0Base (d / 2) (d % 2), List.range 64⟩

/-- **The dispatches fit the sites**: six arguments and three returns each, a shape's
specialization and loop its representative's, every row and path within the padding. -/
theorem osCalls_fit :
    (osCallsTab.flatten.all fun c ↦ c.args.length == 6 && c.rets.length == 3 &&
      decide (c.sh < nShapes) && c.fn == (oqRep c.sh).fn && c.loop == (oqRep c.sh).loop) &&
    ((List.range nShapes).all fun sh ↦
      decide ((oqS sh).I ≤ oqRowMax) && decide (2 * (oqS sh).pd ≤ oqSibMax)) = true := by
  decide +kernel

/-- **A dispatch's base is its shape's**, at most `1`, and its first position's function is its
shape's representative's. -/
theorem osCalls_first :
    (osCallsTab.flatten.all fun c ↦ c.base == (oqS c.sh).base && decide (c.base ≤ 1) &&
      c.first == (oqRep c.sh).first) = true := by
  decide +kernel

/-! ## The inventory -/

/-- The sites whose cells are a two-level table, by their index in `all`. -/
def splits : List (ℕ × Split) := []

/-- **Every site**, in order. -/
def all : List Site := [
  mainRow,
  xmssWords, xmssStarts, xmssSibs,
  sphincsWords, forsSecrets, forsSibs, layerSibs, wotsGroups, wotsStarts,
  daWords, aggWords, verifySubWords,
  osWord9, osCallWords, lqWords,
  oqFnOdd, oqFnSibs, oqFnArgs, oqLoopL0, oqLoopHeads, oqLoopRows, oqLoopSibs,
  l0RowCells, l0RowsCells, oqFnFirst]

end

end LeanVM.Guest.Sites
