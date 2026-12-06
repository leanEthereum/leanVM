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
* `main_loop2` (leanXMSS): the windows' and digits' words, the randomizer, each chain's start
  at each arm of its group's dispatch (`lxChainCell`; its cells by class, `xmssStartsSplit`),
  each level's sibling (the same cell at every arm of its window);
* `verify_sig_lean_sphincs` and `sp_wots` (leanSPHINCS): the randomizer, `PK.seed`, each layer's
  words, the FORS trees' and the paths' bits and pairs (`sibN`), the codeword's selectors and
  chain starts at each arm (`cwCell`);
* `da_verify` and its callees, `aggregate_claims`, `verify_sub`: their words;
* WHIR (`vsPiOfN`): `open_stacked`'s cursor word and its dispatches' arguments and returns
  (`osCallsTab`), `level_queries`' words, and per `opening_queries` shape its words, its first
  position's function's words and siblings and its loop's words, rows and siblings (`oqsOfN`,
  `oqFirstW`, `oqIterOf`), padded to the longest row and path; a level-0 row's words in the frame
  of its row's call (`level0_row`, `level0_rows`), per count of zero lanes.

The kernel evaluates every row (`Sites/Cells.lean`), so the rows read tables by `getN` and force
the part of a key the row depends on (`natSeq`); `xmssStartRow_val`, `xmssSibRow_val`,
`spStartRow_val`, `osWord_eq`, `getN_eq`, `natSeq_eq`: the readers' forms. `all` lists the sites
in order and `splits` those whose cells are a two-level table: `scripts/decoder-table-chunks`
names their cells by them.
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

/-- The windows' words, `windows[w]`. -/
def xmssWins : Site := line 4 (fn_idx% main_loop2) fun w ↦ (val% «main_loop2» "windows[0]") + w

/-- The randomizer. -/
def xmssRhos : Site := line 1 (fn_idx% main_loop2) fun _ ↦ lxRhoCell

/-- Digit word `d`. -/
def xmssDigits : Site := line 16 (fn_idx% main_loop2) fun d ↦ lxDigitBase + d

/-- Group `p`'s table: `0` the first group's, `1` the others'. -/
def lxTabIdx (p : ℕ) : ℕ := Bool.rec 1 0 (Nat.beq p 0)

/-- The chain starts' tables: the first group's, the others'. -/
def lxTabs : List (List (List ℕ)) := [lxFold, lxRest]

theorem lxTabs_get {p : ℕ} (hp : p < 16) : getN lxTabs (lxTabIdx p) [] = lxTabOf p := by
  interval_cases p <;> rfl

/-- **The chain starts by class** (`Split`): row `i` is chain `i`'s starts, at each arm of its
group's dispatch (`lxChainCell`); its group `i / 4` takes `9` cells at most, alike in the groups of
a table; its member, row `i % 4` of its group's table, is member `4 t + i % 4` of table `t`. -/
def xmssStartsSplit : Split where
  rows := 64
  K := 256
  width := 9
  grp q := Nat.div q 4
  mem q := Nat.add (Nat.mul 4 (lxTabIdx (Nat.div q 4))) (Nat.mod q 4)
  groups := 16
  gfn _ := fn_idx% main_loop2
  gbase g := lxGroupBase (lxDigitBase + 75) g
  gtab g := lxTabIdx g
  members := 8
  mtab m := Nat.div m 4
  moffs m := getN (getN lxTabs (Nat.div m 4) []) (Nat.mod m 4) []

theorem xmssStartRow_val (i k : ℕ) (hi : i < 64) :
    (xmssStartsSplit.row i).val k =
      lxGroupBase (lxDigitBase + 75) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k := by
  show lxGroupBase (lxDigitBase + 75) (i / 4) +
    (getN (getN lxTabs ((4 * lxTabIdx (i / 4) + i % 4) / 4) [])
      ((4 * lxTabIdx (i / 4) + i % 4) % 4) []).getD k 0 = _
  rw [show (4 * lxTabIdx (i / 4) + i % 4) / 4 = lxTabIdx (i / 4) by omega,
    show (4 * lxTabIdx (i / 4) + i % 4) % 4 = i % 4 by omega, lxTabs_get (by omega), getN_eq, offAt]

/-- Row `i`, `i < 64`, read `k < 256`: chain `i`'s start at arm `k`. -/
def xmssStarts : Site := xmssStartsSplit.site

/-- Window `w`'s arms' offsets from arm `0`'s base: arm `0` takes `47` values (`32` in the top
window), the others `48` (`31`) (`lxArmBase`). -/
def lxArmOffs (w : ℕ) : List ℕ :=
  natSeq (if w = 3 then 32 else 47) fun f ↦ natSeq (if w = 3 then 31 else 48) fun s ↦
    0 :: (List.range 255).map fun k ↦ Nat.add f (Nat.mul s k)

/-- Level `r`'s sibling in an arm of window `w`, from the arm's base (`lxSibAt`). -/
def lxSibOff (w r : ℕ) : ℕ := if w = 3 then 4 * r else if r = 7 then 6 * r + 2 else 6 * r + 3

/-- Row `8w + r`: window `w`'s level `r` sibling, at each arm. -/
def xmssSibRow (d : ℕ) : Row :=
  natSeq (d / 8) fun w ↦ ⟨fn_idx% main_loop2, lxWinBase w + 5 + lxSibOff w (d % 8), lxArmOffs w⟩

theorem xmssSibRow_val (w r k : ℕ) (hr : r < 8) (hk : k < 256) :
    (xmssSibRow (8 * w + r)).val k = lxSibAt w k r := by
  rw [xmssSibRow, natSeq_eq, Row.val, show (8 * w + r) / 8 = w by omega,
    show (8 * w + r) % 8 = r by omega, lxArmOffs, natSeq_eq, natSeq_eq]
  rcases k with _ | k
  · simp only [List.getD_cons_zero, lxSibAt, lxArmBase, lxSibOff, ↓reduceIte]
    split_ifs <;> omega
  · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some]
    simp only [lxSibAt, lxArmBase, lxSibOff, Nat.add_eq, Nat.mul_eq, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> omega

/-- Row `8w + r`, `r < 8`, at every arm `k < 256`: window `w`'s level `r` sibling, one cell at
every arm (`lxSibAt`). -/
def xmssSibs : Site := .arms 32 256 xmssSibRow

/-! ## leanSPHINCS (`Fast/Sphincs.lean`, `Fast/Wots.lean`) -/

/-- `verify_sig_lean_sphincs`' words: `rho`, `pp`, then each layer's counter, key addresses,
encoding and leaf (`5 l + 2 …`). -/
def spWords : List ℕ :=
  [val% «verify_sig_lean_sphincs» "rho", val% «verify_sig_lean_sphincs» "pp"] ++
    (List.range 3).flatMap fun l ↦ [spCtr l, spA0 l, spA1 l, spEnc l, spLeaf l]

/-- `verify_sig_lean_sphincs`' words (`spWords`). -/
def sphincsWords : Site := line spWords.length (fn_idx% verify_sig_lean_sphincs) (getN spWords · 0)

/-- FORS tree `c`'s secret. -/
def forsSecrets : Site := line 24 (fn_idx% verify_sig_lean_sphincs) spForsBase

/-- Row `c`, read `z < 10`: FORS tree `c`'s bit at height `z`, its pair's first and second
(`sibN`). -/
def forsBits : Site :=
  .rows 24 10 fun c ↦ ⟨fn_idx% verify_sig_lean_sphincs, 0, getN spForsBits c []⟩
def forsKids : Site :=
  .rows 24 10 fun c ↦ ⟨fn_idx% verify_sig_lean_sphincs, 0, getN spForsKids c []⟩
def forsKids1 : Site :=
  .rows 24 10 fun c ↦ ⟨fn_idx% verify_sig_lean_sphincs, 1, getN spForsKids c []⟩

/-- Row `l`, read `j < 10`: layer `l`'s path bit at level `j`, its pair's first and second. -/
def pathBits : Site :=
  .rows 3 10 fun l ↦ ⟨fn_idx% verify_sig_lean_sphincs, 0, getN spPathBits l []⟩
def pathKids : Site :=
  .rows 3 10 fun l ↦ ⟨fn_idx% verify_sig_lean_sphincs, 0, getN spPathKids l []⟩
def pathKids1 : Site :=
  .rows 3 10 fun l ↦ ⟨fn_idx% verify_sig_lean_sphincs, 1, getN spPathKids l []⟩

/-- `sp_wots`' group `p`'s selector. -/
def wotsSels : Site := line 22 (fn_idx% sp_wots) (getN spSel · 0)

/-- Chain `i`'s start at arm `k` of its group's selector (`cwCell 21 spSel …`). -/
def spStart (i k : ℕ) : ℕ :=
  if i / 3 < 21 then getN spSel (i / 3) 0 + offR (if i / 3 = 0 then spFirst else spRest) (i % 3) k
  else getN spSel (i / 3) 0 + offR spLast (i % 3) k

/-- At the arm its selector's word names, it is the codeword reader's cell. -/
theorem spStart_eq (σ : Val) (i : ℕ) : cwCell 21 spSel spFirst spRest spLast σ i =
    spStart i (logGT (σ (.n (spSel.getD (i / 3) 0))) (if i / 3 < 21 then 64 else 4)) := by
  unfold cwCell spStart
  simp only [getN_eq, offR_eq]
  split_ifs <;> rfl

/-- Row `i`: chain `i`'s starts, at each arm of its group's selector: the selector and its
table's row. -/
def spStartRow (i : ℕ) : Row :=
  natSeq (i / 3) fun p ↦ ⟨fn_idx% sp_wots, getN spSel p 0,
    getN (if p < 21 then if p = 0 then spFirst else spRest else spLast) (i % 3) []⟩

theorem spStartRow_val (i k : ℕ) : (spStartRow i).val k = spStart i k := by
  rw [spStartRow, natSeq_eq, Row.val, spStart]
  simp only [getN_eq, offR_eq, offAt]
  split_ifs <;> rfl

/-- Row `i`, read `k < 64`: `sp_wots`' chain `i`'s start at arm `k` (`spStart`). -/
def wotsStarts : Site := .rows 64 64 spStartRow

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
    val% «verify_sub» "target@136", val% «verify_sub» "x@9", val% «verify_sub» "x@10",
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
def splits : List (ℕ × Split) := [(4, xmssStartsSplit)]

/-- **Every site**, in order. -/
def all : List Site := [
  mainRow,
  xmssWins, xmssRhos, xmssDigits, xmssStarts, xmssSibs,
  sphincsWords, forsSecrets, forsBits, forsKids, forsKids1, pathBits, pathKids, pathKids1,
  wotsSels, wotsStarts,
  daWords, aggWords, verifySubWords,
  osWord9, osCallWords, lqWords,
  oqFnOdd, oqFnSibs, oqFnArgs, oqLoopL0, oqLoopHeads, oqLoopRows, oqLoopSibs,
  l0RowCells, l0RowsCells, oqFnFirst]

end

end LeanVM.Guest.Sites
