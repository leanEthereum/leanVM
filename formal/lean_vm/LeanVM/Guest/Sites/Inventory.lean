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

Every frame word the decoder's readers read (`Fast.decWitN`, `decSeed`, `decStmt`, through
the frame map `Fast.frameVFastN`), as sites (`Sites/Check.lean`), each read at the value its
reader computes, by the reader's own index functions and tables. `Sites/Cells.lean` (generated)
holds their cells and proves them the certificates' (`Site.Ok`).

* `main`: its whole row (its cells are few, its readers many);
* `main_loop2` (leanXMSS): the windows' and digits' words, the randomizers, each chain's start
  at each arm of its group's dispatch (`lxChainCell`), each level's sibling (the same cell at
  every arm of its window);
* `verify_sig_lean_sphincs` and `sp_wots` (leanSPHINCS): the randomizer, `PK.seed`, each layer's
  words, the FORS trees' and the paths' bits and pairs (`sibN`), the codeword's selectors and
  chain starts at each arm (`cwCell`);
* `da_verify` and its callees, `aggregate_claims`, `verify_sub`: their words;
* WHIR (`vsPiOfN`): `open_stacked`'s word `9` and its dispatches' arguments and returns
  (`osCallsTab`), `level_queries`' words, and per `opening_queries` shape its words, rows and
  siblings and its loop's (`oqsOfN`, `oqIterOf`), padded to the longest row and path.

The kernel evaluates every read (`Sites/Cells.lean`), so the sites read tables by `getR` and force
the part of a key a row or a function depends on (`natSeq`), so that the kernel shares it between
the key's reads; `lxStart_eq`, `spStart_eq`, `getR_eq`, `natSeq_eq`: the readers' forms. `all`
lists the sites in order: `scripts/decoder-table-chunks` names their cells by it.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- The reads of a list, one a key. -/
def ofList (l : List (ℕ × ℕ)) : Site := .grid l.length 1 fun d _ ↦ getR l d (0, 0)

/-- Entry `k` of row `r` (`offAt`). -/
def offR (t : List (List ℕ)) (r k : ℕ) : ℕ := getR (getR t r []) k 0

theorem offR_eq (t : List (List ℕ)) (r k : ℕ) : offR t r k = offAt t r k := by
  rw [offR, getR_eq, getR_eq, offAt]

/-! ## `main` -/

/-- `main`'s cells. -/
def mainRow : Site := .row (fn_idx% «main»)

/-! ## leanXMSS (`Fast/Xmss.lean`) -/

/-- The windows' words, `71 + w`. -/
def xmssWins : Site := .line 4 (fn_idx% main_loop2) fun w ↦ 71 + w

/-- Each layer's randomizer. -/
def xmssRhos : Site := .line 2 (fn_idx% main_loop2) lxRhoCell

/-- Layer `d / 15`'s digit word `d % 15`. -/
def xmssDigits : Site := .line 30 (fn_idx% main_loop2) fun d ↦ lxDigitBase (d / 15) + d % 15

/-- Chain `i`'s start in layer `layer` at arm `k` of its group's dispatch (`lxChainCell`). -/
def lxStart (layer i k : ℕ) : ℕ :=
  Nat.add (lxGroupBase (lxDigitBase layer + 70) (i / 4)) (offR (lxTabOf (i / 4)) (i % 4) k)

theorem lxStart_eq (layer i k : ℕ) : lxStart layer i k =
    lxGroupBase (lxDigitBase layer + 70) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k := by
  rw [lxStart, offR_eq]; rfl

/-- Key `(58 layer + i) · 256 + k`: chain `i`'s start in `layer` at arm `k`. -/
def xmssStarts : Site :=
  .line (2 * 58 * 256) (fn_idx% main_loop2) fun d ↦
    natSeq (Nat.div d 256) fun q ↦ lxStart (q / 58) (q % 58) (Nat.mod d 256)

/-- Key `8w + r`: window `w`'s level `r` sibling, one cell at every arm `k` (`lxSibAt`). -/
def xmssSibs : Site := .grid 32 256 fun d k ↦ (fn_idx% main_loop2, lxSibAt (d / 8) k (d % 8))

/-! ## leanSPHINCS (`Fast/Sphincs.lean`, `Fast/Wots.lean`) -/

/-- `verify_sig_lean_sphincs`' words: `rho`, `pp`, then each layer's counter, key addresses,
encoding and leaf (`5 l + 2 …`). -/
def spWords : List ℕ :=
  [val% «verify_sig_lean_sphincs» "rho", val% «verify_sig_lean_sphincs» "pp"] ++
    (List.range 3).flatMap fun l ↦ [spCtr l, spA0 l, spA1 l, spEnc l, spLeaf l]

/-- `verify_sig_lean_sphincs`' words (`spWords`). -/
def sphincsWords : Site := .line spWords.length (fn_idx% verify_sig_lean_sphincs) (getR spWords · 0)

/-- FORS tree `c`'s secret. -/
def forsSecrets : Site := .line 24 (fn_idx% verify_sig_lean_sphincs) spForsBase

/-- Key `10 c + z`: FORS tree `c`'s bit at height `z`, its pair's first and second (`sibN`). -/
def forsBits : Site := .line 240 (fn_idx% verify_sig_lean_sphincs) fun d ↦
  natSeq (d / 10) fun r ↦ offR spForsBits r (d % 10)
def forsKids : Site := .line 240 (fn_idx% verify_sig_lean_sphincs) fun d ↦
  natSeq (d / 10) fun r ↦ offR spForsKids r (d % 10)
def forsKids1 : Site := .line 240 (fn_idx% verify_sig_lean_sphincs) fun d ↦
  natSeq (d / 10) fun r ↦ offR spForsKids r (d % 10) + 1

/-- Key `10 l + j`: layer `l`'s path bit at level `j`, its pair's first and second. -/
def pathBits : Site := .line 30 (fn_idx% verify_sig_lean_sphincs) fun d ↦
  natSeq (d / 10) fun r ↦ offR spPathBits r (d % 10)
def pathKids : Site := .line 30 (fn_idx% verify_sig_lean_sphincs) fun d ↦
  natSeq (d / 10) fun r ↦ offR spPathKids r (d % 10)
def pathKids1 : Site := .line 30 (fn_idx% verify_sig_lean_sphincs) fun d ↦
  natSeq (d / 10) fun r ↦ offR spPathKids r (d % 10) + 1

/-- `sp_wots`' group `p`'s selector. -/
def wotsSels : Site := .line 22 (fn_idx% sp_wots) (getR spSel · 0)

/-- Chain `i`'s start at arm `k` of its group's selector (`cwCell 21 spSel …`). -/
def spStart (i k : ℕ) : ℕ :=
  if i / 3 < 21 then getR spSel (i / 3) 0 + offR (if i / 3 = 0 then spFirst else spRest) (i % 3) k
  else getR spSel (i / 3) 0 + offR spLast (i % 3) k

/-- At the arm its selector's word names, it is the codeword reader's cell. -/
theorem spStart_eq (σ : Val) (i : ℕ) : cwCell 21 spSel spFirst spRest spLast σ i =
    spStart i (logGT (σ (.n (spSel.getD (i / 3) 0))) (if i / 3 < 21 then 64 else 4)) := by
  unfold cwCell spStart
  simp only [getR_eq, offR_eq]
  split_ifs <;> rfl

/-- Key `64 i + k`: `sp_wots`' chain `i`'s start at arm `k`. -/
def wotsStarts : Site :=
  .line (64 * 64) (fn_idx% sp_wots) fun d ↦ natSeq (d / 64) fun i ↦ spStart i (d % 64)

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
def aggWords : Site := .line 2 (fn_idx% aggregate_claims)
  (getR [val% «aggregate_claims» "bc_msgs", val% «aggregate_claims» "bytecode_star"] · 0)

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
def verifySubWords : Site := .line vsWords.length (fn_idx% verify_sub) (getR vsWords · 0)

/-! ## WHIR (`Fast/Whir.lean`) -/

/-- No call. -/
def osNone : OsCall := ⟨0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

/-- The most dispatches of a size and rate. -/
def osMaxCalls : ℕ := (osCallsTab.map List.length).foldl max 0

/-- Dispatch `ci` of entry `j` (`osCallsTab`). -/
def osCallAt (j ci : ℕ) : OsCall := getR (getR osCallsTab j []) ci osNone

/-- A dispatch's argument `t`, `t < 6`, or return `t - 6`. -/
def osWord (c : OsCall) (t : ℕ) : ℕ :=
  if t < 6 then getR c.args t 0 else getR c.rets (t - 6) 0

/-- `open_stacked__L{m}`'s word `9`. -/
def osWord9 : Site := .grid ligNSizes 1 fun m _ ↦ (openStackedIdx m, 9)

/-- Key `(j · osMaxCalls + ci) · 10 + t`: entry `j`'s dispatch `ci`'s word `t` (`osWord`), in
`open_stacked__L{j % ligNSizes}`'s frame. -/
def osCallWords : Site :=
  .grid (osCallsTab.length * osMaxCalls * 10) 1 fun d _ ↦ natSeq (d / 10) fun q ↦
    (openStackedIdx (q / osMaxCalls % ligNSizes),
      osWord (osCallAt (q / osMaxCalls) (q % osMaxCalls)) (d % 10))

/-- Key `(j · osMaxCalls + ci) · 4 + t`: the dispatch's `level_queries` words `13`, `15`, `18`,
`7` (`levelOsN`). -/
def lqWords : Site :=
  .grid (osCallsTab.length * osMaxCalls * 4) 1 fun d _ ↦ natSeq (d / 4) fun q ↦
    ((osCallAt (q / osMaxCalls) (q % osMaxCalls)).lq, getR [13, 15, 18, 7] (d % 4) 0)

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

/-- The loop's arguments' value `t` (`oqLoopArgs`). -/
def oqArgVal (s : Oq) (t : ℕ) : ℕ :=
  [oqMN, if s.base = 1 then oqMK s - 2 else oqMPos, if s.base = 1 then oqMK s - 1 else oqMQp,
    oqMCap, oqMFlags, oqMCoefs, oqMHs, 11, oqMLamInv].getD t 0

/-- A loop iteration's query `q`: its window pointer's value, its row's first, whether it is
the first (`oqIterOf`). -/
def oqQ (s : Oq) (q : ℕ) : ℕ × ℕ × Bool :=
  if s.base = 1 then (if q = 0 then (14, 15, true) else (oqE1 s + 1, oqE1 s + 2, false))
  else (13, 14, true)

/-- Shape `sh`'s `opening_queries` frame: the odd query's window pointer `16`. -/
def oqFnHeads : Site := .grid nShapes 1 fun sh _ ↦ ((oqRep sh).fn, 16)

/-- Key `sh · oqRowMax + j`: the odd query's row value `17 + j`. -/
def oqFnRows : Site := .grid (nShapes * oqRowMax) 1 fun d _ ↦
  natSeq (d / oqRowMax) fun sh ↦ ((oqRep sh).fn, 17 + d % oqRowMax)

/-- Key `sh · oqSibMax + j`: the odd query's path value `j` (`oqSibsOf`). -/
def oqFnSibs : Site := .grid (nShapes * oqSibMax) 1 fun d _ ↦
  natSeq (d / oqSibMax) fun sh ↦ ((oqRep sh).fn, oqCh (oqS sh) 17 true + d % oqSibMax)

/-- Key `9 sh + t`: the loop's argument `t` (`oqLoopArgs`). -/
def oqFnArgs : Site := .grid (nShapes * 9) 1 fun d _ ↦
  natSeq (d / 9) fun sh ↦ ((oqRep sh).fn, oqArgVal (oqS sh) (d % 9))

/-- Key `2 sh + q`: the loop iteration's query `q`'s window pointer. -/
def oqLoopHeads : Site := .grid (nShapes * 2) 1 fun d _ ↦
  natSeq (d / 2) fun sh ↦ ((oqRep sh).loop, (oqQ (oqS sh) (d % 2)).1)

/-- Key `(2 sh + q) · oqRowMax + j`: query `q`'s row value `j`. -/
def oqLoopRows : Site := .grid (nShapes * 2 * oqRowMax) 1 fun d _ ↦
  natSeq (d / (2 * oqRowMax)) fun sh ↦
    ((oqRep sh).loop, (oqQ (oqS sh) (d / oqRowMax % 2)).2.1 + d % oqRowMax)

/-- Key `(2 sh + q) · oqSibMax + j`: query `q`'s path value `j`. -/
def oqLoopSibs : Site := .grid (nShapes * 2 * oqSibMax) 1 fun d _ ↦
  natSeq (d / (2 * oqSibMax)) fun sh ↦
    ((oqRep sh).loop, oqCh (oqS sh) (oqQ (oqS sh) (d / oqSibMax % 2)).2.1
      (oqQ (oqS sh) (d / oqSibMax % 2)).2.2 + d % oqSibMax)

/-- **The dispatches fit the sites**: six arguments and four returns each, a shape's
specialization and loop its representative's, every row and path within the padding. -/
theorem osCalls_fit :
    (osCallsTab.flatten.all fun c ↦ c.args.length == 6 && c.rets.length == 4 &&
      decide (c.sh < nShapes) && c.fn == (oqRep c.sh).fn && c.loop == (oqRep c.sh).loop) &&
    ((List.range nShapes).all fun sh ↦
      decide ((oqS sh).I ≤ oqRowMax) && decide (2 * (oqS sh).pd ≤ oqSibMax)) = true := by
  decide +kernel

/-! ## The inventory -/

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
