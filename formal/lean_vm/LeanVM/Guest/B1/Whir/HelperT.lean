/-
  LeanVM.Guest.B1.Whir.HelperT

  The core IR of the helpers `open_stacked`'s dispatches call, generated from their
  specializations' constants as the expansion numbers it: `level_positions`, `level_queries`,
  `level_residual`, and their loops.
-/

module

public import LeanVM.Guest.B1.Whir.Template
import LeanVM.Guest.StmtsAppend

/-!
# The templates of `open_stacked`'s helpers

Each is the body of a specialization at its compile-time constants, value by value as the
expansion numbers it (`lean_ethereum.py`):

* `lpBody d cd loop`: `level_positions(word0, fs0, queries, tabs, squeezes_g)`
  of a level of tree depth `d` and cap depth `cd`, the squeezes runtime: the first word decoded,
  then the loop `loop`; `lpLoopBody d cd loop`: the loop's iteration (one squeeze, decoded by
  `decode_query_windows__L{d}_L{cd}`), the pointers already shifted to the level's slots;
* `lqBody q base folds leaf d cd mu nhs hbits fin`: `level_queries(lam, coefs, hs, queries, zeros,
  tabs)`: the cap hinted and checked to its root, the `opening_queries` specialization on the
  counts of its `q` queries, the final level's `final_folds`, `lam^q`;
* `lrBody loop1 loop2`: `level_residual(queries, row_d, hs, mu, batches_g, rest_g)`, the query
  counts runtime: the batches' loop `loop1` (`lrLoop1Body`, `resBatch` inline `residual_query`s an
  iteration), then the rest's loop `loop2` (`lrLoop2Body`, one an iteration); the body and the
  loops' frames (`resBodyA`, `resLoop1Body`, `resLoop2Body`) are `level_residual_sum`'s too
  (`Whir/SlowT.lean`);
* `ffBody loop`, `ffLoopBody mu nhs hbits loop`: `final_folds(queries, hs, n_g)` at a final level's
  shape and its loop, a query an iteration.

`Whir/HelperData*.lean` check every specialization's body equal to these by kernel evaluation.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.B1

@[expose] public section

/-- A loop's entry `for x in mul_range(g^e0, N)` at a runtime bound `N` (value `nv`), from `k`: the
guard `g^e0 + N` at `k + 1`, the loop called at `[g^e0, N] ++ args`. -/
def osLoopCallR (name : FnId) (e0 nv : ℕ) (args : List ℕ) (k : ℕ) : List Stmt :=
  [osCst k (gw e0), osAdd (k + 1) k nv, osCst (k + 2) (gw e0),
    .callIf (.n (k + 1)) name (.n (k + 2) :: .n nv :: args.map V.n)]

/-- `level_positions` at `word0, fs0, queries, tabs, squeezes_g` (values `0 .. 4`), `squeezes_g = g^S`
runtime: the squeeze run `sqz` (`HeapBuf(squeezes_g·g)` at `7`), the sponge's pointer stored in its
row `1`, the first word decoded, the loop over the other squeezes, the last row's pointer loaded and
returned. -/
def lpBody (d cd : ℕ) (loop : FnId) : List Stmt :=
  [osCst 5 (gw 1), osMul 6 4 5, .atom (.hint (.allocDyn (.n 7) (.n 6))), osLd 1 7 1,
    .call (dqwName d cd) [.n 0, .n 2, .n 3] []] ⧺
    osLoopCallR loop 1 4 [7, 2, 3] 8 ⧺
    [osMul 11 7 4, osLd 12 11 0, .ret [.n 12]]

/-- A row of tree depth `d` and cap depth `cd`: the row `level_positions`' loop reads. -/
def lpLv (d cd : ℕ) : OsLv := { (default : OsLv) with depth := d, capDepth := cd }

/-- `level_positions`' loop, at `xs, bound, sqz, queries, tabs` (values `0 .. 4`), for a level of
tree depth `d` and cap depth `cd`: the squeeze loop's template (`sqLoopBody`): the row `sqz·xs`,
its pointer loaded, one squeeze, the next pointer stored, the positions and windows decoded
into the records at `queries·xs^(128/d)`, then the loop's tail. -/
def lpLoopBody (d cd : ℕ) (name : FnId) : List Stmt := sqLoopBody (lpLv d cd) name

/-- `level_queries`' values: the cap and its flags, the root the cap's check returns, the cap's
leaves and their flags (the pointers offset past the levels above), `opening_queries`' count of
iterations `g^iters`, its odd count `odd_g` and `g^(q - 1)`. -/
abbrev lqCap : ℕ := 7
abbrev lqRoot : ℕ := 10
abbrev lqCapL : ℕ := 13
abbrev lqFlagsL : ℕ := 15
abbrev lqItersG : ℕ := 16
abbrev lqOddG : ℕ := 17
abbrev lqLast : ℕ := 18

/-- `LIG_POS_CAP`: a level's queries are fewer, their records' cells this far apart. -/
abbrev ligPosCap : ℕ := guest_const% LIG_POS_CAP

/-- `opening_queries`' iterations at `q` queries: two queries an iteration at level 0 (`base = 1`),
one deeper. -/
def lqIters (q base : ℕ) : ℕ := if base = 1 then q / 2 else q

/-- `opening_queries`' odd first query at `q` queries, at level 0 alone. -/
def lqOdd (q base : ℕ) : ℕ := if base = 1 then q % 2 else 0

/-- `level_queries`' calls: the cap checked to its root, the opened queries on the cap's leaves
and their flags (`opening_queries`), and at the final level (`fin = 1`) the folds' checks
(`final_folds`). -/
def lqCalls (q base folds leaf d cd mu nhs hbits fin : ℕ) : List Stmt :=
  [.call (merkleCapName cd) [.n lqCap, .n 9] [.n lqRoot, .n (lqRoot + 1)],
    osCst 12 (gw (2 ^ (cd + 1))), osMul lqCapL lqCap 12, osCst 14 (gw (2 ^ cd)), osMul lqFlagsL 9 14,
    osCst lqItersG (gw (lqIters q base)), osCst lqOddG (gw (lqOdd q base)), osCst lqLast (gw (q - 1)),
    .call (oqName base folds leaf (d - cd))
      [.n lqCapL, .n lqFlagsL, .n 1, .n 3, .n 5, .n lqItersG, .n lqOddG, .n lqLast, .n 4] []] ⧺
    (if fin = 1 then [osCst 19 (gw q), .call (finalFoldsName mu nhs hbits) [.n 3, .n 2, .n 19] []]
    else [])

/-- `level_queries`' body but its return. -/
def lqBodyA (q base folds leaf d cd mu nhs hbits fin : ℕ) : List Stmt :=
  let f := 19 + fin
  osHeap (4 * 2 ^ cd) 6 ⧺
    [.atom (.hint (.witness "merkle_caps" (.heap (.n lqCap) 0 (4 * 2 ^ cd))))] ⧺
    osHeap (2 ^ (cd + 1)) 8 ⧺
    [.atom (.hint (.witness "merkle_cap_active" (.heap (.n 9) 0 (2 ^ (cd + 1)))))] ⧺
    lqCalls q base folds leaf d cd mu nhs hbits fin ⧺
    [osCp f lqRoot, osCp (f + 1) (lqRoot + 1)] ⧺
    (osPowSteps 0 (osPowDigits q) 0 (f + 2)).1 ⧺
    [osCp (f + 2 + osPowLen q) (osPowSteps 0 (osPowDigits q) 0 (f + 2)).2]

/-- `level_queries` at `q` queries of a level of base `base` (`1` at level 0), `folds` folds,
`leaf` cells a leaf, tree depth `d` and cap depth `cd` (and the final level's `mu`, `nhs`, `hbits`,
`fin`), at `lam, coefs, hs, queries, zeros, tabs` (values `0 .. 5`): the cap (`4·2^cd` cells) and
its flags (`2·2^cd`) hinted, the cap checked to its root, the opened queries and the final
level's checks (`lqCalls`), the root and `lam^q` returned. -/
def lqBody (q base folds leaf d cd mu nhs hbits fin : ℕ) : List Stmt :=
  lqBodyA q base folds leaf d cd mu nhs hbits fin ⧺
    [.ret [.n (19 + fin), .n (20 + fin), .n (21 + fin + osPowLen q)]]

/-- `level_residual`'s and `level_residual_sum`'s body up to the first returned value, at `positions`, two
pointers, `lam`, `batches_g, rest_g` (values `0 .. 5`), `n = b·B + r` queries for `b = resBatch`, `batches_g = g^B`,
`rest_g = g^r`: two chains (`HeapBuf((batches_g·rest_g·g)^2)` at `10`) from `0` and `z`'s value `12`, the batches'
loop `loop1`, the rest's chains `chain·batches_g^2` and positions `positions·batches_g^b`, the rest's loop `loop2`, the
first chain's last value. -/
def resBodyA (z : Stmt) (loop1 loop2 : FnId) : List Stmt :=
  let pw := osPowSteps 4 (osPowDigits resBatch) 4 18
  let k := 18 + osPowLen resBatch
  [osMul 6 4 5, osCst 7 (gw 1), osMul 8 6 7, osMul 9 8 8, .atom (.hint (.allocDyn (.n 10) (.n 9))),
    osCst 11 (word 0 0), osLd 11 10 0, z, osLd 12 10 1] ⧺
    osLoopCallR loop1 0 4 [0, 10, 1, 2, 3] 13 ⧺
    [osMul 16 4 4, osMul 17 10 16] ⧺ pw.1 ⧺ [osMul k 0 pw.2] ⧺
    osLoopCallR loop2 0 5 [17, k, 1, 2, 3] (k + 1) ⧺
    [osMul (k + 4) 5 5, osMul (k + 5) 17 (k + 4), osLd (k + 6) (k + 5) 0]

/-- `level_residual` over a column shape, at `positions, row_d, hs, lam_inv, batches_g, rest_g`: `resBodyA`, the
chains from `0, 0`, both last values returned. -/
def lrBody (loop1 loop2 : FnId) : List Stmt :=
  resBodyA (osCst 12 (word 0 0)) loop1 loop2 ⧺
    [osLd (18 + osPowLen resBatch + 7) (18 + osPowLen resBatch + 5) 1,
      .ret [.n (18 + osPowLen resBatch + 6), .n (18 + osPowLen resBatch + 7)]]

/-- A batches' loop at `x, N, positions, chain, ..` (values `0 .. 6`), its steps `st` (statements, the two last
values, the next free value): `x^resBatch` (`osBatchPow`), the batch's positions `positions·x^resBatch`, the chains'
`chain[x]`, the steps, `chain[x·g]`, then the loop's tail. -/
def resLoop1Body (st : List Stmt × ℕ × ℕ × ℕ) (name : FnId) : List Stmt :=
  let y := 7 + batchLen
  (osBatchPow 7).1 ⧺ [osMul y 2 (osBatchPow 7).2, osMul (y + 1) 3 0, osMul (y + 2) (y + 1) 0,
    osLd (y + 3) (y + 2) 0, osLd (y + 4) (y + 2) 1] ⧺ st.1 ⧺
    [osLd st.2.1 (y + 2) 2, osLd st.2.2.1 (y + 2) 3] ⧺
    osLoopTail name 7 st.2.2.2

/-- `level_residual`'s batches' loop, at `x, N, positions, chain, row_d, hs, mu`, for `cols` columns and a high part
of `nhs` coefficients and `hbits` bits: `resLoop1Body`, `resBatch` steps `h, hh ← (h + eq)·mu, (hh + high)·mu`. -/
def lrLoop1Body (cols nhs hbits : ℕ) (name : FnId) : List Stmt :=
  resLoop1Body (osResSteps (7 + batchLen) 4 0 5 0 (cols * (cols + 1) / 2) cols nhs hbits 6 (List.range resBatch)
    (7 + batchLen + 3) (7 + batchLen + 4) (7 + batchLen + 5)) name

/-- A rest's loop at `x, N, rest, tail, ..` (values `0 .. 6`), its block `blk` from value `11` to `e`: `rest·x^2`,
the position `tail[x]` at `10`, the block (`rest[x·g]` from `rest[x]` and the position), then the loop's tail. -/
def resLoop2Body (blk : List Stmt) (e : ℕ) (name : FnId) : List Stmt :=
  [osMul 7 2 0, osMul 8 7 0, osMul 9 3 0, osLd 10 9 0] ⧺ blk ⧺ osLoopTail name 7 e

/-- `level_residual`'s rest's loop, at `x, N, rest, tail, row_d, hs, mu`: `resLoop2Body`, its block the query's
inline `residual_query` at its position `tail[x]`, `rest[x·g] = (h + eq)·mu, (hh + high + fold)·mu`, the fold read
from the query's cell. -/
def lrLoop2Body (cols nhs hbits : ℕ) (name : FnId) : List Stmt :=
  let q := osResQuery 10 4 0 5 0 (cols * (cols + 1) / 2) cols nhs hbits 11
  let e := q.2.2.2
  resLoop2Body (q.1 ⧺
    [osLd e 8 0, osAdd (e + 1) e q.2.1, osMul (e + 2) (e + 1) 6, osLd (e + 2) 8 2,
      osLd (e + 3) 8 1, osAdd (e + 4) (e + 3) q.2.2.1, osLd (e + 5) 9 qFold,
      osAdd (e + 6) (e + 4) (e + 5), osMul (e + 7) (e + 6) 6, osLd (e + 7) 8 3]) (e + 8) name

/-! ## `final_folds` -/

/-- `final_folds` at `queries, hs, n_g` (values `0 .. 2`): the loop `loop` over the queries. -/
def ffBody (loop : FnId) : List Stmt := osLoopCallR loop 0 2 [0, 1] 3 ⧺ [.ret []]

/-- `final_folds`' chain from the vanishing value `vo + t`, `f` steps left: `chain ← chain·(chain + v)`,
every value kept. The statements, the chain's values and the next free value. -/
def ffChain (vo : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → List Stmt × List ℕ × ℕ
  | 0, _, _, ws, k => ([], ws, k)
  | f + 1, t, ch, ws, k =>
    let r := ffChain vo f (t + 1) (k + 2) (ws ++ [k + 2]) (k + 3)
    ([osCst k (word (vanishVal (vo + t)) 0), osAdd (k + 1) ch k, osMul (k + 2) ch (k + 1)] ++ r.1, r.2)

/-- The chain of `final_folds`' loop over `mu` columns, from the position at value `5`. -/
def ffC (mu : ℕ) : List Stmt × List ℕ × ℕ := ffChain (mu * (mu + 1) / 2) mu 0 5 [5] 6

/-- The `novel_eval` of `final_folds`' loop: the coefficients at value `3` over the chain. -/
def ffNe (mu nhs hbits : ℕ) : List Stmt × ℕ × ℕ :=
  osNovelEval 3 0 nhs hbits (ffC mu).2.1 ((ffC mu).2.2 + 1)

/-- `final_folds`' loop but its tail, at `x, N, queries, hs` (values `0 .. 3`), for a final level of
`mu` columns whose lane has `nhs` coefficients of `hbits` index bits: the query `queries·x`, its
position, the chain from it, its fold, `novel_eval` of the lane over the chain, and their equality. -/
def ffLoopA (mu nhs hbits : ℕ) : List Stmt :=
  [osMul 4 2 0, osLd 5 4 0] ++ ((ffC mu).1 ++ (osLd (ffC mu).2.2 4 qFold :: ((ffNe mu nhs hbits).1 ++
    [.atom (.assertEq (.n (ffC mu).2.2) (.n (ffNe mu nhs hbits).2.1))])))

/-- `final_folds`' loop: `ffLoopA`, then the loop's tail. -/
def ffLoopBody (mu nhs hbits : ℕ) (name : FnId) : List Stmt :=
  ffLoopA mu nhs hbits ⧺ osLoopTail name 4 (ffNe mu nhs hbits).2.2

end
end LeanVM.Guest.B1.Whir
