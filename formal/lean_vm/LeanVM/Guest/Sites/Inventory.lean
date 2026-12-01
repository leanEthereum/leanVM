module

public import LeanVM.Guest.Sites.Check
public import LeanVM.Guest.Fast.Main
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.Guest.Data.ValNames.«aggregate_claims»

/-!
# The decoder's frame reads

Every frame word the decoder's readers read (`Fast.decWitN`, `decIv`, `decStmt`, through
the frame map `Fast.frameVFastN`), as sites (`Sites/Check.lean`): rows of reads, each row a
function, a base value and the offsets its reader adds, by the reader's own index functions and
tables. `Sites/Cells.lean` (generated) holds their place codes and proves them the table of
places' (`Site.Ok`).

* `main`: its whole row (its codes are few, its readers many);
* `main_loop2` (leanXMSS): the windows' and digits' words, the randomizers, each chain's start
  at each arm of its group's dispatch (`lxChainCell`; its cells by class, `xmssStartsSplit`),
  each level's sibling (the same cell at every arm of its window);
* `verify_sig_lean_sphincs` and `sp_wots` (leanSPHINCS): the randomizer, `PK.seed`, each layer's
  words, the FORS trees' and the paths' bits and pairs (`sibN`), the codeword's selectors and
  chain starts at each arm (`cwCell`);
* `da_verify` and its callees, `aggregate_claims`, `verify_sub`: their words;
* WHIR (`vsPiOfN`): `open_stacked`'s word `9` and its dispatches' arguments and returns
  (`osCallsTab`), `level_queries`' words, and per `opening_queries` shape its words, rows and
  siblings and its loop's (`oqsOfN`, `oqIterOf`), padded to the longest row and path.

The kernel evaluates every row (`Sites/Cells.lean`), so the rows read tables by `getN` and force
the part of a key the row depends on (`natSeq`); `xmssStartRow_val`, `xmssSibRow_val`,
`spStartRow_val`, `osWord_eq`, `getN_eq`, `natSeq_eq`: the readers' forms. `all` lists the sites
in order and `splits` those whose cells are a two-level table: `scripts/decoder-table-chunks`
names their cells by them.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Compiler.Complete (natSeq natSeq_eq)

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

/-- The windows' words, `71 + w`. -/
def xmssWins : Site := line 4 (fn_idx% main_loop2) fun w ↦ 71 + w

/-- Each layer's randomizer. -/
def xmssRhos : Site := line 2 (fn_idx% main_loop2) lxRhoCell

/-- Layer `d / 15`'s digit word `d % 15`. -/
def xmssDigits : Site := line 30 (fn_idx% main_loop2) fun d ↦ lxDigitBase (d / 15) + d % 15

/-- Group `p`'s table: `0` the first group's, `1` the next thirteen's, `2` the last's. -/
def lxTabIdx (p : ℕ) : ℕ := Bool.rec (Bool.rec 2 1 (Nat.blt p 14)) 0 (Nat.beq p 0)

/-- The chain starts' tables: the first group's, the next thirteen's, the last's. -/
def lxTabs : List (List (List ℕ)) := [lxFold, lxRest, lxTail]

theorem lxTabs_get {p : ℕ} (hp : p < 15) : getN lxTabs (lxTabIdx p) [] = lxTabOf p := by
  interval_cases p <;> rfl

/-- **The chain starts by class** (`Split`): row `58 layer + i` is chain `i`'s starts in layer
`layer`, at each arm of its group's dispatch (`lxChainCell`); its group `15 layer + i / 4` takes
`8` cells at most, alike in the groups of a table; its member, row `i % 4` of its group's table,
is member `4 t + i % 4` of table `t`. -/
def xmssStartsSplit : Split where
  rows := 2 * 58
  K := 256
  width := 8
  grp q := Nat.add (Nat.mul 15 (Nat.div q 58)) (Nat.div (Nat.mod q 58) 4)
  mem q := Nat.add (Nat.mul 4 (lxTabIdx (Nat.div (Nat.mod q 58) 4))) (Nat.mod (Nat.mod q 58) 4)
  groups := 30
  gfn _ := fn_idx% main_loop2
  gbase g := lxGroupBase (lxDigitBase (g / 15) + 70) (g % 15)
  gtab g := lxTabIdx (Nat.mod g 15)
  members := 10
  mtab m := Nat.div m 4
  moffs m := getN (getN lxTabs (Nat.div m 4) []) (Nat.mod m 4) []

theorem xmssStartRow_val (layer i k : ℕ) (hi : i < 58) :
    (xmssStartsSplit.row (58 * layer + i)).val k =
      lxGroupBase (lxDigitBase layer + 70) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k := by
  show lxGroupBase (lxDigitBase ((15 * ((58 * layer + i) / 58) + (58 * layer + i) % 58 / 4) / 15)
      + 70) ((15 * ((58 * layer + i) / 58) + (58 * layer + i) % 58 / 4) % 15) +
    (getN (getN lxTabs ((4 * lxTabIdx ((58 * layer + i) % 58 / 4) + (58 * layer + i) % 58 % 4) / 4)
      []) ((4 * lxTabIdx ((58 * layer + i) % 58 / 4) + (58 * layer + i) % 58 % 4) % 4) []).getD k 0
      = _
  rw [show (58 * layer + i) / 58 = layer by omega, show (58 * layer + i) % 58 = i by omega,
    show (15 * layer + i / 4) / 15 = layer by omega,
    show (15 * layer + i / 4) % 15 = i / 4 by omega,
    show (4 * lxTabIdx (i / 4) + i % 4) / 4 = lxTabIdx (i / 4) by omega,
    show (4 * lxTabIdx (i / 4) + i % 4) % 4 = i % 4 by omega, lxTabs_get (by omega), getN_eq, offAt]

/-- Row `58 layer + i`, `i < 58`, read `k < 256`: chain `i`'s start in `layer` at arm `k`. -/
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
    val% «verify_sub» "sumcheck_target~2", val% «verify_sub» "sumcheck_target~4",
    val% «verify_sub» "sumcheck_target", val% «verify_sub» "point", val% «verify_sub» "point1",
    val% «verify_sub» "inner_total", val% «verify_sub» "yr_at_tail"]

/-- `verify_sub`'s words (`vsWords`). -/
def verifySubWords : Site := line vsWords.length (fn_idx% verify_sub) (getN vsWords · 0)

/-! ## WHIR (`Fast/Whir.lean`) -/

/-- No call. -/
def osNone : OsCall := ⟨0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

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

/-- `open_stacked__L{m}`'s word `9`. -/
def osWord9 : Site := pts ligNSizes fun m ↦ (openStackedIdx m, 9)

/-- Row `j · osMaxCalls + ci`, read `t < 10`: entry `j`'s dispatch `ci`'s word `t` (`osWord`), in
`open_stacked__L{j % ligNSizes}`'s frame. -/
def osCallWords : Site :=
  .rows (osCallsTab.length * osMaxCalls) 10 fun q ↦ natSeq q fun q ↦
    ⟨openStackedIdx (q / osMaxCalls % ligNSizes), 0,
      appN (osCallAt (q / osMaxCalls) (q % osMaxCalls)).args
        (osCallAt (q / osMaxCalls) (q % osMaxCalls)).rets⟩

/-- Row `j · osMaxCalls + ci`, read `t < 4`: the dispatch's `level_queries` words `13`, `15`,
`18`, `7` (`levelOsN`). -/
def lqWords : Site :=
  .rows (osCallsTab.length * osMaxCalls) 4 fun q ↦ natSeq q fun q ↦
    ⟨(osCallAt (q / osMaxCalls) (q % osMaxCalls)).lq, 0, [13, 15, 18, 7]⟩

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
  [oqMN, if s.base = 1 then oqMK s - 2 else oqMPos, if s.base = 1 then oqMK s - 1 else oqMQp,
    oqMCap, oqMFlags, oqMCoefs, oqMHs, 11, oqMLamInv]

/-- The loop's arguments' value `t` (`oqLoopArgs`). -/
def oqArgVal (s : Oq) (t : ℕ) : ℕ := (oqArgs s).getD t 0

/-- A loop iteration's query `q`: its window pointer's value, its row's first, whether it is
the first (`oqIterOf`). -/
def oqQ (s : Oq) (q : ℕ) : ℕ × ℕ × Bool :=
  if s.base = 1 then (if q = 0 then (14, 15, true) else (oqE1 s + 1, oqE1 s + 2, false))
  else (13, 14, true)

/-- Shape `sh`'s `opening_queries` frame: the odd query's window pointer `16`. -/
def oqFnHeads : Site := pts nShapes fun sh ↦ ((oqRep sh).fn, 16)

/-- Row `sh`, read `j < oqRowMax`: the odd query's row value `17 + j`. -/
def oqFnRows : Site := .rows nShapes oqRowMax fun sh ↦ ⟨(oqRep sh).fn, 17, List.range oqRowMax⟩

/-- Row `sh`, read `j < oqSibMax`: the odd query's path value `j` (`oqSibsOf`). -/
def oqFnSibs : Site :=
  .rows nShapes oqSibMax fun sh ↦ ⟨(oqRep sh).fn, oqCh (oqS sh) 17 true, List.range oqSibMax⟩

/-- Row `sh`, read `t < 9`: the loop's argument `t` (`oqLoopArgs`). -/
def oqFnArgs : Site := .rows nShapes 9 fun sh ↦ ⟨(oqRep sh).fn, 0, oqArgs (oqS sh)⟩

/-- Key `2 sh + q`: the loop iteration's query `q`'s window pointer. -/
def oqLoopHeads : Site := pts (nShapes * 2) fun d ↦
  natSeq (d / 2) fun sh ↦ ((oqRep sh).loop, (oqQ (oqS sh) (d % 2)).1)

/-- Row `2 sh + q`, read `j < oqRowMax`: query `q`'s row value `j`. -/
def oqLoopRows : Site := .rows (nShapes * 2) oqRowMax fun d ↦
  natSeq (d / 2) fun sh ↦ ⟨(oqRep sh).loop, (oqQ (oqS sh) (d % 2)).2.1, List.range oqRowMax⟩

/-- Row `2 sh + q`, read `j < oqSibMax`: query `q`'s path value `j`. -/
def oqLoopSibs : Site := .rows (nShapes * 2) oqSibMax fun d ↦
  natSeq (d / 2) fun sh ↦ ⟨(oqRep sh).loop,
    oqCh (oqS sh) (oqQ (oqS sh) (d % 2)).2.1 (oqQ (oqS sh) (d % 2)).2.2, List.range oqSibMax⟩

/-- **The dispatches fit the sites**: six arguments and four returns each, a shape's
specialization and loop its representative's, every row and path within the padding. -/
theorem osCalls_fit :
    (osCallsTab.flatten.all fun c ↦ c.args.length == 6 && c.rets.length == 4 &&
      decide (c.sh < nShapes) && c.fn == (oqRep c.sh).fn && c.loop == (oqRep c.sh).loop) &&
    ((List.range nShapes).all fun sh ↦
      decide ((oqS sh).I ≤ oqRowMax) && decide (2 * (oqS sh).pd ≤ oqSibMax)) = true := by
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
  oqFnHeads, oqFnRows, oqFnSibs, oqFnArgs, oqLoopHeads, oqLoopRows, oqLoopSibs]

end

end LeanVM.Guest.Sites
