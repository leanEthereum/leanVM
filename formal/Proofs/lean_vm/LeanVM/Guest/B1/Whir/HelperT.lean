/-
  LeanVM.Guest.B1.Whir.HelperT

  The core IR of the helpers `open_stacked`'s dispatches call, generated from their
  specializations' constants as the expansion numbers it: `level_positions`, `level_queries`,
  `level_residual`, and their loops.
-/

module

public import LeanVM.Guest.B1.Whir.Template
public import LeanVM.Guest.B1.Opening.Level0T
import LeanVM.Core.StmtsAppend

/-!
# The templates of `open_stacked`'s helpers

Each is the body of a specialization at its compile-time constants, value by value as the
expansion numbers it (`Guest/Program`):

* `lpBody d cd loop`: `level_positions(word0, fs0, queries, tabs, squeezes_g)`
  of a level of tree depth `d` and cap depth `cd`, the squeezes runtime: the first word decoded,
  then the loop `loop`; `lpLoopBody d cd loop`: the loop's iteration (one squeeze, decoded by
  `decode_query_windows__L{d}_L{cd}`), the pointers already shifted to the level's slots;
* `lqBody q base folds leaf d cd mu fin`: `level_queries(lam, alphas, hs, queries, zeros, tabs)`:
  what its rows fold by (`lqTabT`), at level `0` the weights of a row's cells (`level0_weights`), deeper
  the eq table of the alphas (`eqtree`), the cap hinted and checked to its root, the
  `opening_queries` specialization on the counts of its `q` queries and those weights or the table's last row, the
  final level's `final_folds`, `lam^q`;
* `lrBody loop1 loop2`: `level_residual(queries, row_d, mu, batches_g, rest_g)`, the query
  counts runtime: the batches' loop `loop1` (`lrLoop1Body`, `resBatch` inline `residual_query`s an
  iteration), then the rest's loop `loop2` (`lrLoop2Body`, one an iteration); the body and the
  loops' frames (`resBodyA`, `resLoop1Body`, `resLoop2Body`) are `level_residual_sum`'s too
  (`Whir/SlowT.lean`);
* `ffBody loop`, `ffLoopBody mu loop`: `final_folds(queries, hs, n_g)` at a final level's message log
  and its loop, a query an iteration.

`Whir/HelperData*.lean` check every specialization's body equal to these by kernel evaluation.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Core LeanVM.Guest.B1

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

/-- `eqtree`'s level `t ≥ 1` from `k`, its table at `7` and the alphas at `1`: `α_t`, `1 + α_t`, then each
entry `pw` of level `t - 1` times both into level `t`. -/
def eqLevel (t k : ℕ) : List Stmt :=
  [osLd k 1 t, osCst (k + 1) (word 1 0), osAdd (k + 2) (k + 1) k] ++
    ((List.range (2 ^ t)).map fun i ↦
      let j := k + 3 + 3 * i
      [osLd j 7 (2 ^ t - 2 + i), osMul (j + 1) j (k + 2), osLd (j + 1) 7 (2 ^ (t + 1) - 2 + i),
        osMul (j + 2) j k, osLd (j + 2) 7 (2 ^ (t + 1) - 2 + 2 ^ t + i)]).flatten

/-- The values `eqLevel t` takes. -/
def eqLevelLen (t : ℕ) : ℕ := 3 + 3 * 2 ^ t

/-- `eqtree`'s levels `t .. t + f - 1` from `k`. -/
def eqLevels : ℕ → ℕ → ℕ → List Stmt
  | _, 0, _ => []
  | t, f + 1, k => eqLevel t k ++ eqLevels (t + 1) f (k + eqLevelLen t)

/-- The first value past `eqtree`'s levels `t .. t + f - 1` from `k`. -/
def eqLevelsEnd : ℕ → ℕ → ℕ → ℕ
  | _, 0, k => k
  | t, f + 1, k => eqLevelsEnd (t + 1) f (k + eqLevelLen t)

/-- `eqtree(alphas, eqs, folds)` inline, `level_queries`' head: the table (`HeapBuf(g^(2^(n+1) - 2))`
at `7`), its level `0` (`1 + α_0`, `α_0`), then its levels `1 .. n - 1`. -/
def eqTreeT (n : ℕ) : List Stmt :=
  osHeap (2 ^ (n + 1) - 2) 6 ⧺
    ([osLd 8 1 0, osCst 9 (word 1 0), osAdd 10 9 8, osLd 10 7 0, osLd 8 7 1] ++ eqLevels 1 (n - 1) 11)

/-- The first value past `eqTreeT n`. -/
def eqEnd (n : ℕ) : ℕ := eqLevelsEnd 1 (n - 1) 11

/-- `level0_weights`' eight weights of the points `p 0`, `p 1`, `p 2` times the value `S`, then the four of `p 3`
and `p 4`, from `k`, stored from offset `o` of the buffer at `7`. -/
def l0HalfW (S : ℕ) (p : ℕ → ℕ) (k o : ℕ) : List Stmt :=
  [osMul k S (p 0), osAdd (k + 1) S k,
    osMul (k + 2) (k + 1) (p 1), osMul (k + 3) k (p 1), osAdd (k + 4) (k + 1) (k + 2), osAdd (k + 5) k (k + 3),
    osMul (k + 6) (k + 4) (p 2), osMul (k + 7) (k + 5) (p 2), osMul (k + 8) (k + 2) (p 2),
    osMul (k + 9) (k + 3) (p 2), osAdd (k + 10) (k + 4) (k + 6), osAdd (k + 11) (k + 5) (k + 7),
    osAdd (k + 12) (k + 2) (k + 8), osAdd (k + 13) (k + 3) (k + 9),
    osCst (k + 14) (word 1 0), osAdd (k + 15) (k + 14) (p 3), osMul (k + 16) (k + 15) (p 4),
    osMul (k + 17) (p 3) (p 4), osAdd (k + 18) (k + 15) (k + 16), osAdd (k + 19) (p 3) (k + 17),
    osLd (k + 10) 7 o, osLd (k + 11) 7 (o + 1), osLd (k + 12) 7 (o + 2), osLd (k + 13) 7 (o + 3),
    osLd (k + 6) 7 (o + 4), osLd (k + 7) 7 (o + 5), osLd (k + 8) 7 (o + 6), osLd (k + 9) 7 (o + 7),
    osLd (k + 18) 7 (o + 8), osLd (k + 19) 7 (o + 9), osLd (k + 16) 7 (o + 10), osLd (k + 17) 7 (o + 11)]

/-- `level0_weights(alphas, eqw)` inline, `level_queries`' head at level `0`, but its buffer: the six challenges
loaded, their conjugates (`conjT`, from `14`), the factors of the two halves (`101` and `105`), then the halves
(`l0HalfW`). -/
def l0TabA : List Stmt :=
  ((List.range 6).map fun i ↦ osLd (8 + i) 1 i) ⧺
    ((List.range 6).map fun i ↦ conjT (8 + i) (14 + 14 * i) (word 0 1 1)).flatten ⧺
    [osCst 98 (word 1 1), osCst 99 (word 0 0 1), osMul 100 99 8, osAdd 101 98 100, osCst 102 (word 1 1 1),
      osCst 103 (word 1 1), osMul 104 103 27, osAdd 105 102 104] ⧺
    l0HalfW 101 (fun i ↦ 9 + i) 106 0 ⧺ l0HalfW 105 (fun i ↦ 41 + 14 * i) 126 12

/-- What a level's rows fold by, `level_queries`' head: the weights of a level-0 row's cells, or the eq table. -/
def lqTabT (base folds : ℕ) : List Stmt := if base = 1 then osHeap eqw0 6 ⧺ l0TabA else eqTreeT folds

/-- The first value past `lqTabT`. -/
def lqTabEnd (base folds : ℕ) : ℕ := if base = 1 then 146 else eqEnd folds

/-- The words of `lqTabT`'s buffer. -/
def lqTabLen (base folds : ℕ) : ℕ := if base = 1 then eqw0 else 2 ^ (folds + 1) - 2

/-- Where the rows read `lqTabT`'s buffer: the weights at its start, or the eq table's last row. -/
def lqTabOff (base folds : ℕ) : ℕ := if base = 1 then 0 else 2 ^ folds - 2

/-- The buffer's pointer `off` words on, materialized at `k` unless the offset is zero: the
statements, its value and the next free value. -/
def eqwT (off k : ℕ) : List Stmt × ℕ × ℕ :=
  if off = 0 then ([], 7, k) else ([osCst k (gw off), osMul (k + 1) 7 k], k + 1, k + 2)

/-- `LIG_POS_CAP`: a level's queries are fewer, their records' cells this far apart. -/
abbrev ligPosCap : ℕ := guest_const% LIG_POS_CAP

/-- `level_queries`' cap pointer and flags' pointer, from the first value `o` past the buffer's words. -/
abbrev lqCap (o : ℕ) : ℕ := o + 1
abbrev lqFlags (o : ℕ) : ℕ := o + 3

/-- The cap's root, the first value its check returns. -/
def lqRoot (o : ℕ) : ℕ := o + 4

/-- `opening_queries`' iterations at `q` queries: two queries an iteration at level 0 (`base = 1`),
one deeper. -/
def lqIters (q base : ℕ) : ℕ := if base = 1 then q / 2 else q

/-- `opening_queries`' odd first query at `q` queries, at level 0 alone. -/
def lqOdd (q base : ℕ) : ℕ := if base = 1 then q % 2 else 0

/-- `level_queries`' body up to its `opening_queries` call, from the first value `o` past
`lqTabT`: the cap (`4·2^cd` cells) and its flags (`2·2^cd`) hinted, the cap checked to its root, the
cap's leaves and their flags offset past the levels above, where the rows read `lqTabT`'s buffer, then the
constants `g^iters` (`lqIters`), `odd_g` (`g^lqOdd`) and `g^(q - 1)`. The statements, then
`odd_g`'s, `g^iters`' and `g^(q - 1)`'s values, the leaves', the flags', the row's and the next free
value. -/
def lqHead (q base folds cd o : ℕ) : List Stmt × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c := lqRoot o + 2
  let w := eqwT (lqTabOff base folds) (c + 4)
  let k := w.2.2
  (osHeap (4 * 2 ^ cd) o ⧺
    [.atom (.hint (.witness "merkle_caps" (.heap (.n (lqCap o)) 0 (4 * 2 ^ cd))))] ⧺
    osHeap (2 ^ (cd + 1)) (o + 2) ⧺
    [.atom (.hint (.witness "merkle_cap_active" (.heap (.n (lqFlags o)) 0 (2 ^ (cd + 1)))))] ⧺
    [.call (merkleCapName cd) [.n (lqCap o), .n (lqFlags o)] [.n (lqRoot o), .n (lqRoot o + 1)],
      osCst c (gw (2 ^ (cd + 1))), osMul (c + 1) (lqCap o) c, osCst (c + 2) (gw (2 ^ cd)),
      osMul (c + 3) (lqFlags o) (c + 2)] ⧺
    w.1 ⧺ [osCst k (gw (lqIters q base)), osCst (k + 1) (gw (lqOdd q base)), osCst (k + 2) (gw (q - 1))],
   k + 1, k, k + 2, c + 1, c + 3, w.2.1, k + 3)

/-- `level_queries`' body but its return, and its returned values: what the rows fold by
(`lqTabT`), the head (`lqHead`), every query opened on the cap's leaves and their flags
(`opening_queries`), at the final level (`fin = 1`) the folds' checks (`final_folds`), the root
copied, `lam^q`. -/
def lqBodyR (q base folds leaf d cd mu fin : ℕ) : List Stmt × List ℕ :=
  let o := lqTabEnd base folds
  let h := lqHead q base folds cd o
  let e := h.2.2.2.2.2.2.2
  let f := e + fin
  let pw := osPowSteps 0 (osPowDigits q) 0 (f + 2)
  (lqTabT base folds ⧺ (h.1 ⧺
    ([.call (oqName base folds leaf (d - cd))
        [.n h.2.2.2.2.1, .n h.2.2.2.2.2.1, .n h.2.2.2.2.2.2.1, .n 3, .n 5, .n h.2.2.1, .n h.2.1,
          .n h.2.2.2.1, .n 4] []] ⧺
    ((if fin = 1 then [osCst e (gw q), .call (finalFoldsName mu) [.n 3, .n 2, .n e] []] else []) ⧺
    ([osCp f (lqRoot o), osCp (f + 1) (lqRoot o + 1)] ⧺
    (pw.1 ⧺ [osCp (f + 2 + osPowLen q) pw.2]))))),
   [f, f + 1, f + 2 + osPowLen q])

/-- `level_queries` at `q` queries of a level of base `base` (`1` at level 0), `folds` folds,
`leaf` cells a leaf, tree depth `d` and cap depth `cd` (and the final level's `mu`, `fin`), at
`lam, alphas, hs, queries, zeros, tabs` (values `0 .. 5`): `lqBodyR`, the root and `lam^q`
returned. -/
def lqBody (q base folds leaf d cd mu fin : ℕ) : List Stmt :=
  (lqBodyR q base folds leaf d cd mu fin).1 ⧺ [.ret ((lqBodyR q base folds leaf d cd mu fin).2.map V.n)]

/-- `level_residual`'s and `level_residual_sum`'s body up to the first returned value, at `np`
parameters (`5` and `6`): `positions`, the pointers and scalars `1 .. np - 3`, `batches_g, rest_g`
(values `np - 2`, `np - 1`), `n = b·B + r` queries for `b = resBatch`, `batches_g = g^B`,
`rest_g = g^r`: two chains (`HeapBuf((batches_g·rest_g·g)^2)` at `np + 4`) from `0` and `z`'s value
`np + 6`, the batches' loop `loop1`, the rest's chains `chain·batches_g^2` and positions
`positions·batches_g^b`, the rest's loop `loop2`, the first chain's last value. -/
def resBodyA (np : ℕ) (z : Stmt) (loop1 loop2 : FnId) : List Stmt :=
  let args := (List.range (np - 3)).map (· + 1)
  let pw := osPowSteps (np - 2) (osPowDigits resBatch) (np - 2) (np + 12)
  let k := np + 12 + osPowLen resBatch
  [osMul np (np - 2) (np - 1), osCst (np + 1) (gw 1), osMul (np + 2) np (np + 1),
    osMul (np + 3) (np + 2) (np + 2), .atom (.hint (.allocDyn (.n (np + 4)) (.n (np + 3)))),
    osCst (np + 5) (word 0 0), osLd (np + 5) (np + 4) 0, z, osLd (np + 6) (np + 4) 1] ⧺
    osLoopCallR loop1 0 (np - 2) (0 :: (np + 4) :: args) (np + 7) ⧺
    [osMul (np + 10) (np - 2) (np - 2), osMul (np + 11) (np + 4) (np + 10)] ⧺ pw.1 ⧺ [osMul k 0 pw.2] ⧺
    osLoopCallR loop2 0 (np - 1) ((np + 11) :: k :: args) (k + 1) ⧺
    [osMul (k + 4) (np - 1) (np - 1), osMul (k + 5) (np + 11) (k + 4), osLd (k + 6) (k + 5) 0]

/-- The first value `resBodyA np` leaves past the chains' end, the end's pointer one before. -/
abbrev resEnd (np : ℕ) : ℕ := np + 12 + osPowLen resBatch + 6

/-- `level_residual` over a column shape, at `positions, row_d, lam_inv, batches_g, rest_g`:
`resBodyA`, the chains from `0, 0`, both last values returned. -/
def lrBody (loop1 loop2 : FnId) : List Stmt :=
  resBodyA 5 (osCst 11 (word 0 0)) loop1 loop2 ⧺
    [osLd (resEnd 5 + 1) (resEnd 5 - 1) 1, .ret [.n (resEnd 5), .n (resEnd 5 + 1)]]

/-- A batches' loop of `np` parameters at `x, N, positions, chain, ..`, its steps `st` (statements,
the two last values, the next free value): `x^resBatch` (`osBatchPow`), the batch's positions
`positions·x^resBatch`, the chains' `chain[x]`, the steps, `chain[x·g]`, then the loop's tail. -/
def resLoop1Body (np : ℕ) (st : List Stmt × ℕ × ℕ × ℕ) (name : FnId) : List Stmt :=
  let y := np + batchLen
  (osBatchPow np).1 ⧺ [osMul y 2 (osBatchPow np).2, osMul (y + 1) 3 0, osMul (y + 2) (y + 1) 0,
    osLd (y + 3) (y + 2) 0, osLd (y + 4) (y + 2) 1] ⧺ st.1 ⧺
    [osLd st.2.1 (y + 2) 2, osLd st.2.2.1 (y + 2) 3] ⧺
    osLoopTail name np st.2.2.2

/-- `level_residual`'s batches' loop, at `x, N, positions, chain, row_d, mu`, for `cols` columns:
`resLoop1Body`, `resBatch` steps `h, hh ← (h + eq)·mu, (hh + fold)·mu`. -/
def lrLoop1Body (cols : ℕ) (name : FnId) : List Stmt :=
  resLoop1Body 6 (osResSteps (6 + batchLen) 4 0 (cols * (cols + 1) / 2) cols 5 (List.range resBatch)
    (6 + batchLen + 3) (6 + batchLen + 4) (6 + batchLen + 5)) name

/-- A rest's loop of `np` parameters at `x, N, rest, tail, ..`, its block `blk` from value `np + 4`
to `e`: `rest·x^2`, the position `tail[x]` at `np + 3`, the block (`rest[x·g]` from `rest[x]` and
the position), then the loop's tail. -/
def resLoop2Body (np : ℕ) (blk : List Stmt) (e : ℕ) (name : FnId) : List Stmt :=
  [osMul np 2 0, osMul (np + 1) np 0, osMul (np + 2) 3 0, osLd (np + 3) (np + 2) 0] ⧺ blk ⧺
    osLoopTail name np e

/-- `level_residual`'s rest's loop, at `x, N, rest, tail, row_d, mu`: `rest·x^2`, its `h` and the
position `tail[x]` loaded, the query's inline `residual_query`, `rest[x·g] = (h + eq)·mu,
(hh + fold)·mu`, the fold read from the query's cell, then the loop's tail. -/
def lrLoop2Body (cols : ℕ) (name : FnId) : List Stmt :=
  let q := osResQuery 10 4 0 (cols * (cols + 1) / 2) cols 11
  let e := q.2.2
  [osMul 6 2 0, osMul 7 6 0, osMul 8 3 0, osLd 9 7 0, osLd 10 8 0] ⧺ q.1 ⧺
    [osAdd e 9 q.2.1, osMul (e + 1) e 5, osLd (e + 1) 7 2, osLd (e + 2) 7 1, osLd (e + 3) 8 qFold,
      osAdd (e + 4) (e + 2) (e + 3), osMul (e + 5) (e + 4) 5, osLd (e + 5) 7 3] ⧺
    osLoopTail name 6 (e + 6)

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

/-- The chain of `final_folds`' loop over `mu` columns, from the position at value `5`: `W_i(x)` for
`i < mu`. -/
def ffC (mu : ℕ) : List Stmt × List ℕ × ℕ := ffChain (mu * (mu + 1) / 2) (mu - 1) 0 5 [5] 6

/-- The `novel_eval` of `final_folds`' loop: the `2^mu` coefficients at value `3` over the chain. -/
def ffNe (mu : ℕ) : List Stmt × ℕ × ℕ :=
  osNovelEval 3 0 (2 ^ mu) mu (ffC mu).2.1 ((ffC mu).2.2 + 1)

/-- `final_folds`' loop but its tail, at `x, N, queries, hs` (values `0 .. 3`), for a final level of
`mu` columns: the query `queries·x`, its position, the chain from it, its fold, `novel_eval` of the
polynomial over the chain, and their equality. -/
def ffLoopA (mu : ℕ) : List Stmt :=
  [osMul 4 2 0, osLd 5 4 0] ++ ((ffC mu).1 ++ (osLd (ffC mu).2.2 4 qFold :: ((ffNe mu).1 ++
    [.atom (.assertEq (.n (ffC mu).2.2) (.n (ffNe mu).2.1))])))

/-- `final_folds`' loop: `ffLoopA`, then the loop's tail. -/
def ffLoopBody (mu : ℕ) (name : FnId) : List Stmt :=
  ffLoopA mu ⧺ osLoopTail name 4 (ffNe mu).2.2

end
end LeanVM.Guest.B1.Whir
