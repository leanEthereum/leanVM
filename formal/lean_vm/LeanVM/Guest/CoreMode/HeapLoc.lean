/-
  LeanVM.Guest.CoreMode.HeapLoc

  The heap check's lean items: each witness and each value's monomial checked on its own, against rows of packed
  tables live at the item's position, and a walk of the body's positions tying the items to its statements.
-/

module

public import LeanVM.Guest.CoreMode.HeapC
public import LeanVM.Guest.Local.Fold
public import LeanVM.Guest.CoreMode.Fam.LoopFast

/-!
# Lean items of the heap check

The certificate of a function is a stream of **items** (one `ℕ` each) and a few **tables** (`HLoc.Tabs`), each a
lane vector (`LT`: chunks of `HLoc.chunk` lanes of 64 bits, the leaves of a binary tree), with their row counts. An
item cites table rows; its check (`HLoc.item`, context-free, a chunk of the stream by `HLoc.items`) reads only those
rows. The **walk** (`HLoc.walk`, over `Local.foldL`) visits the body's positions in pre-order and consumes the stream
in order: it ties each item to the statement at its position, defines the rows in order, and checks what an item
cannot see (the statement, the position's block, the branch conditions around it).

## Cells

A monomial (`CCell`) is one 64-bit number, its **cell**: `id * 2^32 + off`, where `id` interns its bases (`id = 0`:
no base, a constant) and `off < 2^32` is its offset. Bases ids are decoded by the tables `B` and `BE`: lane `id` of
`B` is `start * 256 + count`, and the bases are the `count` entries of `BE` from `start`, each `value * 2048 + exp`
(`value < 2^21`, `0 < exp < 2^11`), values ascending. The decoding is a definition, not a claim: `B` and `BE` need no
justification. A cell `< 2^32` is the constant `off`. A cell plus an offset `k` is the same `id` with `off + k`
(checked without carry; a bound plus or minus one is checked not to carry or borrow into the id). Bases id `0`
decodes to no base (`tabsOk`). Products are never computed: a product row of `M` states `C = A * B^S` on bases ids;
every row is justified by a merge walk, or, `C` extending `A` by `B`'s one base in place, by a few reads (`prodsOk`). Products are cited by a value defined as a product (kind 8) and
an index point of a run (kind 5). A value whose monomial has a larger exponent gets no row and is never read.

## Positions, scopes and rows

Positions are `Guest/Local/Pos.lean`'s (pre-order). Every item carries the position `p` of the statement it belongs
to. A row that can die carries a **scope** lane `lo + hi * 2^20 + b * 2^40`: live at `p` when `lo ≤ p < hi`
(`live`); `b` is the start of the block whose top level certified it. A row defined by the statement at `q` in the
block `[b, e)` has scope `(q + 1, e, b)` (`defSc`); a fact or a frame run cell at a return defined at `q` has
`(q, e, b)` (`factSc`); a join row after the branch at `t`, whose arms end at `fe`, in the block `[b, e)`, has
`(fe, e, b)`; an entry row `(0, 2^20 - 1, 0)` (`FULL`). A row means: on a path running a position in `[lo, hi)`, it
holds there; and if the block `[b, hi)` runs and falls through, it holds at its end.

Every row a check cites is below its table's count (`Tabs.n*`), and every row below the count is justified once:
`W`, `R`, `F`, `E`, `A`, `PF`, `Q`, `EQ` rows by the item that defines them, in order (the walk's counters, equal to the
counts at the end; an entry run of `R` by `preROk`, rows `0` to `|preR| - 1`); `P` rows by `preOk`; `M` rows by
`prodsOk`; `K` lanes by `keysGo`. The decoding tables `B`, `BE` need no count.

## Tables

Lanes per row, the row's lanes consecutive; what justifies a row.

* `W` write events, 3 lanes: cell, scope, `0` or `v + 1` (the word at the cell is value `v`'s). A load (kind 7), a
  join (16), a frame run cell at a return (7, no word, live at the return only: written for the guarantees).
* `P` preconditions, 1 lane: cell. `preOk`: row `k` is `sig.pre[k]`.
* `R` runs, 5 lanes: base cell, stride, lower bound cell, upper bound cell, scope. `preROk` (entry), a heap hint
  (15), a join (16), a guarantee run (21).
* `F` facts, 4 lanes: `a` cell, `b` cell, scope, `t`: `0` the exponent of `a` below `b`'s, `1` `a` has an exponent
  (`b` unused), plus `2 * G` under a guard (below). Kind 11.
* `M` products, 4 lanes: `C` id, `A` id, `B` id, `S`. `prodsOk`.
* `E` environment rows, 3 lanes: value, cell, scope. Kinds 8, 9, 10, 13, 14, 20, a read naming a ghost (7).
* `B` bases index, 1 lane: `start * 256 + count`. `BE` bases entries, 1 lane: `value * 2048 + exp`. (Decoding.)
* `A` sums `d = a + b`, 2 lanes: `pk3 d a b`, scope. An `add` (kind 24).
* `K` the reads' keys, 1 lane: the key of `H.reads[i]`. `keysGo`: the keys in order, increasing.
* `PF` pointer facts, 3 lanes: cell `a`, `k`, scope: the word at `a` points to written cells at the offsets
  `[0, k)`. `prePOk` (entry), a callee's `postP` (kind 28).
* `Q` pointer runs, 6 lanes: base cell, stride, lower bound cell, upper bound cell, `k`, scope: every cell of the run
  such a pointer. `preQOk` (entry), a callee's `postPR` (kind 19 `lv = 3`, then 29).
* `QR` offset ranges, 2 lanes: `a`, `b`: entry row `Q[k]`'s pointers point to written cells at `[a, b)`. `preQROk`.
* `EQ` equations, 3 lanes: cells `a`, `b`, scope: the words of `a` and `b` are one. A callee's equation at a call
  (kind 28, `hv = 1`).

## Item layout (bit offsets)

`kind` 0 (5 bits), `p` 5 (20 bits), `c` 25 (64 bits), `r1` 89, `r2` 109, `r3` 129, `r4` 149 (20 bits each), `J` 169,
`X` 233 (64 bits each), `lv` 297, `hv` 301 (4 bits each), `Y` 305 (64 bits), `Z` 369 (20 bits), `Vl` 389, `Vh` 421
(32 bits each). The kernel hashes a numeral by its low 64 bits: they hold the cell, so the items at a position hash
apart. `NONE = 2^20 - 1` is no row. Values packed in `c`: `pk2 a b = a + b * 2^21`,
`pk3 a b d = a + b * 2^21 + d * 2^42`, each value number below `2^21` (`pk2V`, `pk3V`).

## Item kinds

`item` checks the rows (first); the walk checks the rest (then). `X` is the scope of the row an item defines.

* 0 `ev`: `W[r1]` live, cell `= c`. A witness of the read `c`.
* 1 `pre`: `P[r1] = c`. Idem.
* 2 `runC`: `R[r1]` live, constant bounds, `c` in the run (`inRun`); `hv = 1`: `Q[r1]` in place of `R[r1]` (also
  kinds 3, 5). Idem; `hv = 1`: a cell of a pointer run (`Ex.mem`).
* 3 `runFC`: `R[r1]`, `F[r2]` live, constant lower bound, `F = (k, R.hi)` with `k` constant, `c` in the run below
  `k + 1`; `lv = 1`: `c * g^(S * J) = base * hi^S` (`M[r3]`, offsets), `1 ≤ J`, `J - 1 + lo ≤ k` (`J` indices below
  the upper bound). Idem. `hv = 2`: a run witnessed next in place of `R[r1]` (below).
* 4 `sub`: `R[r1]` live; its bounds' sides (`sideR`: `r3`, value `Y % 2^21`; `r4`, `Y / 2^21 % 2^21`). Idem;
  residual `r2`, on the path, is `sub` of the cell `c` in the run of `R[r1]`'s base and stride, the bounds by
  `idxOk`.
* 5 `idx`: `R[r1]`, `F[r2]` live; `c = base * J^S` (`M[r3]`, offsets); `F[r2] = (J, R.hi)`; `R.lo` is `0` or `J`, or
  `F[r4] = (R.lo, J + 1)`. Idem.
* 6 `cov`: the run `Q = (c, r3, J, X)` inside `R[r1]` (bounds by `lv`, `hv`, below). A witness of the run expected.
* 30 `pfr`: `Q[r1]`, `W[r2]` live; `W[r2]`'s word value `Y - 1`, `c` its base shifted below `Q[r1]`'s count;
  `hv = 1`: the pointer fact `PF[r1]` in place of `Q[r1]`, its cell `W[r2]`'s; `hv = 2`: in `QR[r1]`'s range
  (below). A witness of the cell `c`, past the word at a cell of the pointer run `Q[r1]`: `W[r2]`'s cell one of the
  run's by the witness next (`Ex.mem`); `hv = 1` nothing more.
* 31 `prep`: `c = Q * J^S` (`M[r3]`, offsets), `Q` the base of `R[r1]` (live) less its stride `S`, its lower bound
  `0` (`hv` 0, 1) or `1` (`hv = 2`); `J` below its upper bound plus one: `F[r2] = (J, hi + 1)` (`hv = 0`), or the
  same bases, a lower offset, `hi`'s exponent by `F[r2]`, `J`'s by `F[r4]` unless `J = hi` (`hasExp`). A witness of
  the cell `c`: those of `Q` (and `Q + S`, `hv = 2`) next. `hv = 3`: a run extended by the point after it (below).
* 18 `perm`: nothing. A witness of the cell `c`: residual `r2`, on the path under the item's guard `Y` (`pathY`), is
  `subP` of `c` among cells (`permJ`), a witness of each next. `lv` 1 to 5: a run's witness, derived, split, merged or rebased (sub-kinds below).
* 27 `pts`: nothing. In place of a `cov`: the run `(c, r3, J, X)`, constant bounds, then a witness of each of its
  cells in order (`ptsEx`, `ptsNext`); in place of a `qcov`: the pointer run `(c, r3, J, X)`, constant bounds, then
  each cell's pointer fact (kind 12, `Z` offsets, `ptsPEx`, `ptsPNext`). `lv = 1`: an empty run (below).
* 7 `load`: the cell `c` is the pointer's cell `+ r3` (`ptrIs`: `E[r1]` live, of value `r2`; `r1 = NONE`: the base
  `r2` `+ r3`), or (`lv = 1`) the constant `r3`, or (`lv = 2`) nothing (a product, its factors next). `r4 ≠ NONE`:
  `W[r4] = (c, X, Y)`. `hv = 2`: `E[Vl] = (Y - 1, GB + Vh's base, X)` (`ghostRow`). The walk: a `load d ptr r3`,
  `lv = 0`, `r2 = ptr`; `J = 1`: a witness of `c` follows; `J = 0`: not a read (`notRead`): `hv = 0`, `d` no read's
  key, `Z` keys of `K` below it; `hv = 1`, `d` key `Z`, its reads not naming `(ptr, r3)`; `J = 1`, `hv = 2`: the cell
  is the own parameter word `gw[Z]`'s, which names ghost `Vh`, `E[Vl]` the next `E` row (`gwOk`); `J = 1`,
  `hv = 3`: the word stored at the cell (below), `E[Vl]` the next `E` row. Or bit `r3 - off`
  of a `log2Ceil` of heap bits, `lv = 0`, `J = 1`. At a call or a return, a signature cell at the site (`sigCell`):
  a precondition or own guarantee (`J = 1`, a witness follows), a callee's guarantee `post[Z]` (`J = 0`). At a
  return, `J = 0`: the frame run cell `fas[Z]` (`fasItem`), `X = factSc`, no word. `W[r4]` the next `W` row,
  `X = defSc`, `Y` `0` or (a `load`) `d + 1`. At a loop's `ret`, `hv = 1` the exit slots, or an accumulated run's
  point (`hv = 0`).
* 8 `mul`: `E[r1] = (d, A * B, X)` (`M[r4]`, offsets added), `E[r2]`, `E[r3]` live, of values `a`, `b`
  (`c = pk3 d a b`). A `mul d a b`; `E[r1]` the next `E` row (also where `d` has a row: a second row of `d`).
* 9 `copy`: `E[r1] = (d, E[r2].cell, X)`, `E[r2]` live of value `s` (`c = pk2 d s`). A `copy` or `assertEq` of `d`
  and `s`, either way. `lv = 1`: a zero arm's equation (below).
* 10 `const`: `E[r1] = (J, c, X)`, `c < 2^32`. A `const J k`, `k = g^c` (`powOf`); `lv = 1`: a selector's word
  (below).
* 11 `fact`: `F[r1] = (a, b, X, t)`, sides by `lv` (below), `t % 2 = 1` iff `lv = 4`, `t / 2` the guard `Y`. `lv`
  0: `sig.term[r2]`; 1: residual `r2`, `lt`, on the path; 2: the path has arm `J` of `c`; 4: `a` a side of
  `sig.term[r2]` (`hv` 0, 1) or of residual `r2`'s `lt` on the path (`hv` 2, 3), first or second; `X = factSc`.
* 13 `base`: `E[r1]`'s cell is its value's base, its scope `FULL`. `E[r1]` the next `E` row.
* 14 `div`: `E[r1] = (q, E[r2].cell / E[r3].cell, X)`, `E[r3]` a constant at most `E[r2]`'s offset
  (`c = pk3 q d b`). A `mul d q b` or `mul d b q`.
* 15 `hint`: `R[r1] = (ptr cell + r3, 1, 0, J, X)`, ptr of value `c` as in kind 7 (`r2` its row). A heap hint
  `(c, r3, J)`; `R[r1]` the next `R` row.
* 19 `irun`: the run `(c, _, J, X)`: base `ptrIs` (`E[r1]`, value `Y % 2^21`, offset `r4`) or (`hv` odd) a product
  (its factors next), bounds sides (`sideO`: `E[r2]`/`E[r3]` of values `Y / 2^21 % 2^21`, `Y / 2^42`, plus the
  offsets `Vl`, `Vh`, or those constants). A signature run at the site (`sigRun`): a precondition or own guarantee
  (`lv = 0`, a run witness of kind 6 after it), a callee's `postR[Z]` (`lv = 1`, its row of kind 21 after it), at a
  conditional call with the bounds the guard's sum's operands. At a loop's `ret`, `hv / 2 = 1` the exit slots.
* 20 `iret`: `E[r1] = (J, c, X)`, `c` as kind 7 (`E[r2]`, value `Y`, offset `r3`; `lv = 1` the constant `r3`;
  `lv = 2` a product). A callee's `retM[Z] = (j, m)`: `rets[j] = J`, `m` at the arguments; `E[r1]` the next `E` row.
* 21 `rdef`: `R[r1] = (c, r3, J, X, Y)`. The run of the kind 19 before it, `R[r1]` the next `R` row, `Y = defSc`.
* 22 `retm`: `E[r1]` live, of value `J` and cell `c`, `c` as kind 20; `hv = 1`: also `E[r4]` live, of value `J` and
  the constant cell `X`. The own `retM[k] = (j, m)` in order: `vs[j] = J`, `m` at the parameters; `hv = 1`, after
  the guarantees over values: the own equation `retEq[k] = (a, b)` in order (`eqItem`), `a` at the slots, `b` the
  constant `X`.
* 23 `fac`: `c = J * (E[r1].cell * g^X)^Z` (`M[r2] = (c, J, E[r1].cell, Z)` on ids, offsets added below `2^32`),
  `E[r1]` live of value `Y`. The next factor `(slot value Y, slot offset X, exponent Z)` of the product before it,
  `J` the product so far (from the constant `cc.off`), the last `c` the product.
* 24 `add`: `A[r1] = (c, X)`. An `add d a b`, `c = pk3 d a b`; `A[r1]` the next `A` row.
* 25 `sum`: `A[r1]` live, `= pk3 d a b` (`c`), `E[r2]` live of value `a`, cell `J`, `E[r3]` live of value `b`, cell
  `X`. At a conditional call on `d`, once: the operands' cells for its guarantee runs.
* 12 `pfu`: `PF[r4]` live, of the cell `c` (as kind 7 by `lv % 4`; `lv / 4` a loop's exit slots), with at least `Z`
  offsets; `hv = 1`: `Q[r4]` live with at least `Z` offsets, `c` one of its cells by the witness next (`Ex.mem`);
  `hv = 2`: `W[r4]` live at `c`, of word value `Y - 1` whose cell is `J` (`ptrIs`, `E[X]`), the run `(J, 1, 0, Z)`
  next (`pfuEx`). A pointer fact needed (`preP` at a call, `postP` at a return) at the site, its offsets `[0, Z)`
  (`rngOf`).
* 26 `qcov`: the run `(c, r3, J, X)` inside `Q[r1]` (bounds as kind 6), live, at least `Z` offsets. After a pointer
  run needed (kind 19 `lv = 2`: `prePR` at a call, `postPR` at a return), its offsets `[Vl, Z)` (`Vl > 0`, `Vh = 1`:
  below).
* 28 `pfd`: `PF[r4] = (c, J, X)`, `c` as kind 7 by `lv`. A callee's `postP[Z]` at the call, `J` its offsets' count;
  `PF[r4]` the next `PF` row, `X = defSc`. `hv = 1`: a callee's equation (below).
* 29 `qd`: `Q[r1] = (c, r3, J, X, r4, Y)`. After a callee's `postPR[Z]` (kind 19 `lv = 3`): its row, `r4` its
  offsets' count; `Q[r1]` the next `Q` row, `Y = defSc`.
* 16 `join`: `W[r1]` (`lv = 0`, no value) or `R[r1]` (`lv = 1`) of scope `X`. After the branch at `J`, popped here:
  the next row; then a source per arm falling through.
* 17 `src`: `W[r2]` or `R[r2]` the same as row `r1`, of scope `(_, e, a)` where `c = e + a * 2^20`. The next
  falling-through arm `[a, e)` of the join.

Fact sides (`lv` 0, 1): `F.a` is the constant `c` (`r3 = NONE`), `E[r3]`'s cell, `E[r3]` live of value `c`, or
(`r3 = MONO = 2^20 - 2`) a monomial index, the walk comparing it with `F.a` (`sideR`, `idxOk`); `F.b` likewise from
`r4`, `J`. Path facts (`lv` 2), `m = E[r3]`'s cell, `E[r3]` live of value `c`, arm `J`: `hv` 0 `(g^(J-1), m)`, 1
`(m, g^(J+1))`; `m = b * g^t` a single base, `t ≤ J`: 2 `(g^(J-t-1), b)`, 3 `(b, g^(J-t+1))`. Exponent facts (`lv`
4): `F.a` as for `lv` 0, 1; `F.b` unused.

Guards: kinds 3, 5, 6, 11, 18, 26 and 31 carry a guard `Y`: `0`, or, at a conditional call on the value `v`, `v + 1`
(`guardOk`, `guardOf`). A fact row of guard `G > 0` has `t = 2 * G` (an order) or `2 * G + 1` (an exponent) and means
`σ v ≠ 0 →` the fact, justified on the path with `nonzero v`; its readers (`ltF`, `isF`, `hasExp`) accept it under
the same guard only, which only the conditional call's own items carry.

Coverage bounds (kind 6): lower `lv`: 0 `Q.lo = R.lo`; 1 both constant, `R.lo ≤ Q.lo`; 2 `Q.lo = R.lo + 1` and
`F[r2] = (R.lo, R.hi)`. Upper `hv`: 0 `Q.hi = R.hi`; 1 both constant, `Q.hi ≤ R.hi`; 2 `F[r4] = (Q.hi, R.hi)`; 3
`F[r4] = (Q.hi - 1, R.hi)`; 4 `F[r4] = (Q.hi, R.hi + 1)`; 5 `F[r4] = (k, R.hi)`, `k` constant, `Q.hi - 1 ≤ k`,
`Q.hi` constant.

## Sub-kinds for returns, ghost reads and pointer-fact reads: meanings

Each: what it means on a path, the walk conditions that pin every field, the soundness argument.

* **Frame run cell at a return** (kind 7, `J = 0`, at a `ret`, `fasItem`). Defines `W[r4]`: on a path reaching the
  return at `q`, the cell `c` is a frame run cell guaranteed at return, written for the return's guarantees (`FAW`).
  Pinned: `fas[Z] = (kp, i)` (`nth`, bounded), `r2 = kp`, `r3 = i`, `lv = 0`, `r4 = nW`, `X = factSc q c`, `Y = 0`;
  `r1` any live row of `kp` or `NONE` (`ptrIs`: `c` is `σ kp · g^i`). Sound: `faOk` (`preBody`) makes `fas[Z]` cell
  `i` of a frame run defined on every path that returns; the row carries no word and is live from the return to its
  block's end, a block with a top-level `ret`, so no join takes it as a source.
* **A read naming a ghost** (kind 7, `J = 1`, `hv = 2`, at a `load d ptr off`, `gwOk`). Defines `E[Vl]`: `σ d` is
  ghost `Vh`'s word. Pinned: `gw[Z] = (cc, Vh)` (`nth`, bounded), `c` is `cc` over the parameters (`cellV`),
  `Vl = nE`, `Y = d + 1`, `X = defSc q c`; `ghostRow` checks `E[Vl] = (d, GB + Vh's base, X)` (`Vl < nE`). Sound:
  `GwOk` (ghost `Vh`'s word is the word at `cc`) and the load (`rd (c.addr σ) = some (σ d)`), as `gwDef_ok`.
* **A read taking the word stored at its cell** (kind 7, `J = 1`, `hv = 3`, at a `load d ptr off`, `storedRow`).
  Defines `E[Vl]`: `σ d` is the word of the value `u` stored at the cell `c`. Pinned: `r4 ≠ NONE` (its `W` row the
  next), `Vl = nE`, `Y = d + 1`, `X = defSc q c`; the item check: `W[Vh]` live at `c`, of the word of `u` (lane
  `u + 1 > 0`), `E[Z]` live of value `u`, `E[Vl] = (d, E[Z].cell, X)`. Sound: memory is written once, so the load
  reads `σ u`, the word `W[Vh]` says is at `c` where it is live.
* **A return's equation** (kind 22, `hv = 1`, after the guarantees over values, `eqItem`). No row: `retEq[k] = (a, b)`
  holds at the slots. Pinned: `k` the equations met (`nth`, bounded; `retFin`: all met), `b` a constant, `X = b.off`,
  `c` is `a` at `retSlot` (`sigCellX`, its factors next for a product); `r1`, `r4` any live rows of the value `J`
  (`dRet`: cells `c` and `X`). Sound: `E[r1]` gives `σ J = a`, `E[r4]` gives `σ J = g^X = b`.
* **A read past a pointer fact's word** (kind 30, `hv = 1`). A witness that `c` is written. The item check pins it:
  `PF[r1]` live (the word at its cell `a` points to written cells at the offsets `[0, k)`), `W[r2]` live at `a` with
  the word of the value `v = Y - 1`, `c = v`'s base plus `o < k` (`isBase`). Sound: memory is written once, so the word
  at `a` is `σ v`.
* **A return's guarantees over values** (`Cur.pb`, `rb` at a return: `postN`, `postRN` in order, at `nvSlot`):
  items and witnesses as a return's `post`, `postR`, at the slots the values `nv` (`nth`, bounded).
* **Continuations in each branch** (`H.dups`): the walk is over `bodyC H.dups f.body`; `walk σ (bodyC ds b) = walk σ b`
  (`walk_bodyC`).

## Sub-kinds for runs split, merged, derived or empty, and for offset ranges: meanings

* **A cell of a run witnessed next** (kind 3, `hv = 2`, `derItem`, where a witness of the cell `c` is expected). Pinned
  by the item check: kind 3's membership (`lv` 0 or 1, `F[r2]` live under the guard `Y`, its first side a constant
  `k`) in the run `Q = (X, r4, Z, F[r2].b)` in place of `R[r1]`'s: lower bound the constant `Z`, upper bound the
  fact's second side. The walk: a witness of `Q` next. Sound: `c` is a cell of `Q` for the exponent of its upper
  bound the fact gives, and `Q`'s cells are written by its witness.

* **A cell of a run extended by the point after it** (kind 31, `hv = 3`, `dApp`, where a witness of the cell `c` is
  expected). Pinned by the item check: `R[r1]` live, of base `rb`, stride `S`, lower bound `0`, upper bound `hi`;
  `c = rb · J^S` (`M[r3]`, offsets added); `F[r2] = (J, hi + 1)` (`hi.off + 1 < 2^32`, under the guard `Y`);
  `X = rb · hi^S` (`M[r4]`, offsets added). The walk: a witness of the cell `X` next. Sound: the exponent of `J` is at
  most `hi`'s; below it, `c` is a cell of `R[r1]`'s run; equal, `J` and `hi` are one word and `c` is `X`.

* **A run inside a derived run** (kind 18, `lv = 1`, where a run `Q = (c0, S, lo, hi)` is expected, `subRJ`). A
  witness of `Q`. Pinned: residual `r2` (`nth`, bounded), on the path under the item's guard `Y` (`unU`, `pathY`: at
  a conditional call on `v`, `Y = v + 1` and `nonzero v` first, as for a fact), is `subR q r` with `q` the run `Q` and
  `r` the run `(c, r3, J, X)` (`runC`: base `cellV`, stride, each bound a constant, a value's base or a monomial,
  `idxV`); a witness of `(c, r3, J, X)` next. Sound: `subR q r` holds on the path (`Holds`): `q`'s cells are `r`'s,
  which the next witness gives written.
* **A run split at a symbolic index** (kind 18, `lv = 2`, `catJ`, where `Q = (c0, S, lo, hi)` is expected). A
  witness of `Q`. Pinned: `k = J`, `h = X`, `c` the second part's base: `M[r1]` says `kh = k · h` (ids; `kh`'s id
  `M[r1]`'s, its offset `k.off + h.off`, below `2^32`), and `kh = hi` (`hv = 0`) or one word with it (`hv = 1`:
  `E[Vl]`, `E[Vh]` live, of one value, cells `hi` and `kh`; `hv = 2`: `EQ[Vl]` live, of the cells `kh` and `hi`
  either way, `isEq`); `M[r3]` says `c = c0 · k^S` (ids;
  `c.off = c0.off + S · k.off`); `k` and `h` have exponents (`hasExp` by `F[r2]`, `F[r4]`, under the guard `Y`,
  `guardOk`); the witnesses of `(c0, S, lo, k)` then `(c, S, 0, h)` next. Sound: `Q`'s indices `[lo, hi)` are
  `[lo, k)` and `k` plus `[0, h)`, the exponents adding (`catM`'s soundness).
* **A run rebased** (kind 18, `lv = 5`, where `Q = (c0, S, lo, hi)` is expected). A witness of `Q`. Pinned: `X = hi`,
  `t = Z`, `c = c0 + S · t` (no carry), `lo` and `J` constants, `J + t ≤ lo`; a witness of `(c, S, J, hi)` next.
  Sound: `Q`'s cell `j` is that run's cell `j - t`, and `J ≤ j - t < hi - t ≤ hi` (`runRunS`).
* **A run split at a constant index** (kind 18, `lv = 4`, where `Q = (c0, S, lo, hi)` is expected). A witness of
  `Q`. Pinned: `k = J < 2^32`; the witnesses of `(c0, S, lo, k)` then `(c0, S, k, hi)` next. Sound: every index in
  `[lo, hi)` is below `k` or not.
* **A run merged from residues** (kind 18, `lv = 3`, `mrgJ`, where `Q = (c0, S, lo, hi)` is expected). A witness of
  `Q`. Pinned: `n = Z > 0`, `rt = J`: `M[r1]` says `hi = rt^n` (ids, from id `0`; `hi.off = n · rt.off`), `rt` has an
  exponent (`hasExp` by `F[r2]`, guard `Y`), `lo` a constant multiple of `n`; the witnesses of the `n` runs
  `(c0 · g^(S·i), S · n, lo / n, rt)`, `i < n`, next (`Ex.runs`, each base the last plus `S`, no carry). Sound: an
  index `j` in `[lo, hi)` is `n · j' + i`, `j'` in `[lo / n, rt)` (`mrg`'s soundness).
* **An empty run** (kind 27, `lv = 1`, where `Q = (c0, S, lo, hi)` is expected). A witness of `Q`. Pinned: `c = c0`,
  `r3 = S`, `J = lo`, `X = hi`; the item check: `E[r1]`, `E[r2]` live, of the one value `Y`, cells `X` and `J`.
  Sound: `hi` and `lo` are one word, so no index lies in `[lo, hi)`.
* **A callee's equation at a call** (kind 28, `hv = 1`, at a `call`, `callItem`). Defines `EQ[r4]`: the words of
  `c` and the constant `J` are one, from the call on. Pinned: `retEq[Z] = (a, b)` (`nth`, bounded), `b` a constant,
  `J = b.off`, `c` is `a` at the guarantee slots (`callSlot`, `sigCellX`: `lv` 0 or 1, or `lv = 2` and its factors
  next), `r4 = nEQ`, `X = defSc q c`; the item check (`dEqd`): `c` at the site (`siteCell`), `J < 2^32`,
  `EQ[r4] = (c, J, X)`. Sound: the callee's `retEq` holds at its slots when it returns, and values are defined once.
* **A second row of a value**: at a `mul d x y` or a `copy`/`assertEq` of `x` and `y` the certificate lists
  (`HCert.eqs`), a kind 8 or kind 9 row of `d` (or `y`) of the other side's cell, as any other row of those kinds.
* **An equation of a zero arm** (kind 9, `lv = 1`, among a position's free items, `eqOne`). Defines `E[r1]`: on the
  path, `σ a = σ b`. Pinned: `r1 = nE`, `r2 < nE` (a row defined before: two such rows at one position, live there
  from it, could otherwise name each other's cell, or one its own), `X = factSc q c`, the path has `zero J`; the item
  check: `c = pk2 a b`, `E[r1] = (a, E[r2].cell, X)`, `E[r2]` live of value `b`, `A[r3]` live, `pk3 J a b` or
  `pk3 J b a`, `J`, `a`, `b` below `2^21` (so `pk3` decodes to them). Sound: the sum `σ J = σ a + σ b` is `0` on
  the path, and the field has characteristic 2.
* **Offset ranges** (table `QR`, 2 lanes, `nQR` rows, `preQROk`). Row `k`: `QR[k] = (a, b)`, the entry pointer run
  `Q[k]`'s pointers point to written cells at the offsets `[a, b)`: `prePR[k]`'s list is that range (else `(0, 0)`).
  Sound: `prePR`'s meaning at entry. A needed pointer run's offsets `[a, b)`, `b < 2^20`, are expected as `qNeed`
  (`b` for `a = 0`, as `rngOf`; `a · 2^20 + b` for `a > 0`; another list as `2^52`, which no `Vl · 2^20 + Z` is); its
  coverage (kind 26) matches `Vl · 2^20 + Z`.
  * Kind 26, `Vl > 0`: the needed offsets `[Vl, Z)`, within `Q[r1]`'s `[0, Q.k)` (`Z ≤ Q.k`, unchanged).
  * Kind 26, `Vh = 1`: the offsets by `QR[r1]` (`r1 < nQR`): `QR.a ≤ Vl`, `Z ≤ QR.b` in place of `Z ≤ Q.k`.
  * Kind 30, `hv = 2`: as `hv = 0`, the offset `c.off` in `QR[r1]`'s `[a, b)` (`r1 < nQR`) in place of below
    `Q[r1].k`. Sound: as `hv = 0`, with `QR[r1]`'s range.

## Bodies with dispatches walked as matches: meanings

* **A dispatch as a match** (`okDisp`, `dispF`): `okBody` of the function with each top-level `dispatch x fs args rets`
  read as `match_ x` of the arms `[call fs[j] args rets]` (`dispL`), which have its events (`walk_dispL`): arm `j`'s
  call meets `fs[j]`'s preconditions under `arm x j`, its guarantees every arm gives are joined after the branch.
* **A dead arm's needs** (kind 18, `lv = 6`, in `preItem`, `dDead`). Its needed lists dropped. Pinned by the item
  check (`deadOk`, `r2`, `r3`, `r4`): `E[r4]` live at `p`, of the value `v` and the constant cell `j` (a selector's
  word, kind 10 `lv = 1`: the path has `arm v j`), `E[r2]` live at `p` of the value `v` and the cell `m`, `F[r3]`
  live at `p`, the order `(m, h)` unguarded, `h` a constant at most `j`. Sound: no path runs `p` (`dead_false`).
* **A dead arm's row** (kind 18, `lv = 7`, at a call, `deadItem`). Defines `W[r1]` (`hv = 0`) or `R[r1]` (`hv = 1`)
  of scope `X = defSc`, any content, the next of its table. Pinned: `deadOk` as above. Sound: its scope begins past
  `p`, which no path runs.
* **A run witnessed at a call** (kind 21, `hv = 1`, `drunItem`). Defines `R[r1] = (c, r3, J, X)` of scope `Y = defSc`
  (`dRdef`); the witness of that run next, at the call's position. Sound: the run is written before the call
  (`steps_obl`), so after it.
* **A source by an arm's selector** (kind 17, `lv = 1`, `hv = 1`, `srcSub`; `hv = 2`, of points, `srcPts`). The source
  of the join row `R[r1] = (b, S, lo, m + d)` in the arm `[a, e)` of a dispatch on `v`: `E[r3]` of scope ending at
  the arm, live at `a`, of the value `v` and the constant cell `j` (its selector's word), `E[r4]` live at `a`, of the
  value `v` and the cell `m`, `d = Z`; `hv = 1` a row `R[r2]` of the arm, the same base and stride, constant bounds
  around `[lo, d + j)`; `hv = 2` the `n = Vl` rows `W[r2 + i]` of the arm at the cells `b + S·i`, `lo = 0`,
  `d + j ≤ n`. Sound: where the arm runs to its end, `v` is `g^j` and `m`'s word `v`'s, so `m + d` is `g^(d + j)`.

## Bodies checked arm by arm at a dispatch's selector: meanings

* **A dispatch split** (`okSel x Ts`, `n = |Ts|` arms, the certificate `H` shared). Pinned (`selOk`): `0 < n ≤ 2^32`;
  every `match` and `dispatch` on `V.n x` of at most `n` arms (`armLeL`); a top-level `dispatch` on `V.n x` with no
  `ret` at any depth in a statement before it (`selRuns`); arm `r` checked by `okArm` with `Ts[r]`. Sound: on a
  returning walk the dispatch runs, so `σ (V.n x) = g^i` for an `i` below its arm count, at most `n`; `exists_sel` gives
  the `r < n` that is the only such index below `n`, so `i = r`; the body at arm `r` walks as the body (`walk_sel`), and
  its reads are `H`'s.
* **An arm's walk** (`okArm`): `okBody` of `selF x r f` by `H`, the walk's path holding `arm x r` from the root
  (`G.root`, by `gArm`; `pathG` wherever the path is read: path facts, residuals `under` it). Sound: given
  `σ (V.n x) = g^r` (`CCond.Holds`), which the split supplies. A root never holds a `zero` condition: a zero arm's
  equation (`eqOne`) is live in its arm only, which a root's condition would not bound.
* **A selector's word** (kind 10, `lv = 1`, a free item, `selOne`). Defines `E[r1] = (J, c, X)`: `σ (V.n J) = g^c`.
  Pinned: the path has `arm J c`, `r1 = nE`, `X = factSc q ctx`; the item check as kind 10 (`c < 2^32`). Sound: the
  path's condition (`CCond.Holds`), live where the path is.

## The walk

`Local.foldL (step g)` from the root context `⟨exit, NONE, 0⟩`, over the body with the continuations of the `ite`s
`H.dups` lists in each branch (`bodyC`). Its state (`WS`): the items left, the branch frames (`Fr`, innermost first)
and the counters of `W`, `R`, `F`, `E`, `A`, `PF`, `Q`, `EQ`. At position `q`, statement `s`, context `c`:

* **Frames.** The frames of branches the walk has left are popped (`popF`: those above the one at `c.t`), and the one
  at `c.t` enters its next nonempty arm when `c.a` changed (`Fr.enter`: the arms between are empty, passed, and mark
  the frame `emp`). Each frame on the stack is then an enclosing branch with the arm the walk is in: the path, after
  the root's conditions (`pathG`), the frames' (`pathOf`: `zero x`/`nonzero x` for an `ite`'s arms, `arm x j` for a
  `match`'s, `x` the guard's value number).
  Each arm entered is recorded with its start, end and whether it falls through (no top-level `ret`).
* **Items at `q`.** Every item of position `q` is consumed in order (`runGo`, each by `one`): the joins of the
  frames popped here (a join needs no `emp` and every arm entered; its sources one per falling-through arm, latest
  first), facts, bases, then the statement's own items (`SI`: `atomItems`, `callItem`, …); a read's witness right
  after its read item. `step` dispatches on the statement once (`stepWith`: its items, its lists, its obligations,
  its frame).
* **Obligations.** A `load` has its item; a `log2Ceil` of heap bits has a read item for each bit it reads
  (`atomFin`); a call or a conditional call meets each of its callee's preconditions, points, runs, pointer facts then
  pointer runs, in order, at its arguments and the monomials naming its ghosts (`gSlot`), each ghost named, none by a
  word at a cell (`callFin`); a return meets each own guarantee point, run, pointer fact, pointer run, `retM` entry,
  guarantee point and run over values (`postN`, `postRN`, at the values `nv`) and equation (`retEq`, its right side a
  constant), in order, and has no `postV` or `postQ` (`retFin`); a loop helper's return has no guarantee over values
  (`loopFin`). Offsets are ranges `[0, k)`: a needed list's `k` (`rngOf`, `2^20` for another list, no item's field;
  a needed pointer run's `[a, b)` by `qNeed`), a guaranteed list's (`rngGot`, `0` for another list: no offset). The
  signature lists a statement consumes are cursors (`Cur`): the needed ones in order, the offered ones by increasing
  index `Z` (`skipTo`); at a return, the equations met are counted by `k`.
* **Calls.** A signature cell or run is instantiated at the site by its slots (`argSlot`: a precondition's are the
  arguments; `callSlot`: a guarantee's are the arguments, then the returned words, each through the callee's `retM`
  when it lists it, one argument shifted; `retSlot`: the own guarantees' are the parameters, then the returned
  words; `nvSlot`: the guarantees over values' are the values `nv`): one slot to the first power, shifted, or a
  constant (`sigCell`), or any monomial over slots as a product of its slots' cells (`sigCellX`, kind 23 per base); a
  run's bounds a slot, shifted, or a constant (`sigIdx`). A callee's guarantees and returned words' monomials define
  rows only if the certificate wants them.
* **Conditional calls.** `callIf c f args` meets `f`'s preconditions at `args` (whatever `c`: stronger than needed);
  then, given the guard's sum `c = a + b` (kind 25, an `A` row from the `add`), it may define the rows of `f`'s
  guarantee runs and pointer runs whose bounds are the cells of `a` and `b`, either way: entered, `f` guarantees them;
  not entered, `a = b` and the run is empty.
* **Returns.** The frame run cells guaranteed at return (`HCert.fas`, checked by `faOk` in `preBody`) a return's
  guarantees cite are `W` rows its items define first (`fasItem`), live at the return only.
* **Loops** (`okLoop`): the shape `loopShape` (the tail `callIf c f (i' :: ps)`, `i' = i·g`, `c = i' + end`, then
  `ret []`), and the `ret` checked as `tailC` (`loopRetItem`): each own guarantee at the parameters, or, the end
  `ei` being parameter `1` and the guarantee not over the counter (slot `0`), at the exit slots (`exitSlot`: the end
  replaced by `i'`); a run `[counter, end)` over a base not over the counter is accumulated, its point at the counter
  witnessed, the rest guaranteed by the tail call.
* **Branches.** An `ite` or a `match` pushes its frame (`branchFr`).

At the entry (`entryOk`): id `0` no base, `n < 2^20 - 1`, no `W` row `NONE` (`tabsOk`), the products, the
preconditions' and entry runs' rows, the reads' keys, no token value (`HCert.wordOnly`: every atom of the pass's
kind). At the end (`walkOk`): the arm ends all used, the walk at
`exit`, the frames left popped at `exit` with their joins, the stream used up, and the counters at the tables' counts.

## Pieces

The entry points `okBody`, `okLoop` are `items T I` and the rest (`okBodyW`, `okLoopW`: `preBody` or `preLoop`, then
`walkOk` of the whole body). A certificate checks them in pieces, each its own declaration: one kernel check grows
superlinearly in its length. The stream is `glue Ps`: piece `P` its own items, then the first item after them, which
its walk leaves. A walk piece (`pieceOk`) covers top-level statements from a cut to the next: its state there is the
stream, the frames (`cut`; their arms not entered all empty) and the counters, and the arm ends it uses. The walk of
a piece, from the stream going on past what it reads, reaches the same state (`foldL_glue`, by `Local.foldL_sim`: the
stream left is a suffix of the stream before, and a step leaving some of it reads none after); `walkOk_piece` and
`walkOk_piece_nil` then chain the pieces into `walkOk` of the body (`List.take_append_drop`, `Local.foldL_append`),
and `items_glue_cons` the items.

A piece reads its statements from the chunk of the body holding them, never through the body's prefix: `guest-core`
writes a long body as chunks joined by `Core.flatR`, and the kernel reaches a statement deep in it past every
statement before it. The walk of the body is that of `c0.drop 0 ++ (c1 ++ (… ++ []))` (a rewriting, `chunks`); a piece
the next statements of its chunk from its `a`-th (`walkOk_chunk`, `walkOk_chunk_nil`), the next chunk's start past
a chunk's end (`walkOk_chunkNext`). A split's arm reads `F` of them, `F = selL x r` distributing over `++`
(`selL_append`); a body whose `ite`s' continuations `H.dups` lists reads the body's statements (`walkOk_piece`).

A body split at a selector (`HCert.arms`) is `okSplit`: HeapC's shared checks (`splitOk`), and each arm an `okBody`
certificate of its own, of the function at that arm (`selF`) by the arm's certificate (`armsGo`, chained by
`armsGo_cons`). A body checked arm by arm at a dispatch's selector is `okSel`: the selector's checks (`selOk`), and
each arm an `okArm` certificate of the shared `H` (`okArms`, chained by `okArms_cons`), read at the arm as a split's.

Each test is written with few kernel reduction steps: a statement's dispatch made once per position, a row's
counter set from the row its item names (a small term), states and frames destructured rather than projected,
recursors for the merge walk, the stream and the frames, and every kind's check its own small definition (`dLoad`,
…, `loadItem`, …, `facOne`, …): the kernel instantiates a definition's whole body at each use.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (natSeq PowTree)

/-- `kif c t e`, `cond c t e` as the kernel reduces it at once: `Bool.rec e t c`. The kernel unfolds `cond` through
its matcher, `Bool.casesOn` and a thunk at every evaluation. The checks here branch with `kif`; the proofs read it by
`simp`, which reduces it at a constructor, or `kif_eq`. -/
scoped macro "kif " c:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $c)
/-- `kif c t <| e`. -/
scoped macro "kif " c:term:max t:term:max " <| " e:term : term => `(Bool.rec (motive := fun _ => _) $e $t $c)

@[expose] public noncomputable section

theorem kif_eq {α : Sort _} (c : Bool) (t e : α) : kif c t e = cond c t e := by cases c <;> rfl

/-! ## Tables and fields -/

/-- `k b`, `b` evaluated once. -/
def bseq {α : Type} (b : Bool) (k : Bool → α) : α := kif b (k true) (k false)

/-- Lanes per chunk of a table. -/
def chunk : ℕ := 128

/-- A table: chunks of `chunk` lanes as the leaves of a binary tree routed by the chunk index's low bits (an even
index left, as `k / 2`); a missing chunk a leaf `0`. -/
inductive LT where
  | leaf (m : ℕ)
  | node (l r : LT)

/-- The leaf of a table holding its chunk `k`. -/
def leafAt (t : LT) (k : ℕ) : ℕ :=
  LT.rec (motive := fun _ => ℕ → ℕ) (fun m _ => m)
    (fun _ _ gl gr k => kif (Nat.beq (Nat.mod k 2) 0) (gl (Nat.div k 2)) (gr (Nat.div k 2))) t k

/-- **A cursor at lane `i`**: the lanes of `i`'s chunk from `i` on, lane `i` the low 64 bits. The chunk index is
evaluated first, so the reads of one chunk share the kernel's cached `leafAt`. -/
def cur (t : LT) (i : ℕ) : ℕ := natSeq (Nat.div i 128) fun k => Nat.shiftRight (leafAt t k) (Nat.mul 64 (Nat.mod i 128))

/-- Lane `i` (64 bits) of a table. -/
def lane (t : LT) (i : ℕ) : ℕ := Nat.mod (cur t i) 18446744073709551616

/-- The tables of a function's items, and their row counts. -/
structure Tabs where
  W : LT
  P : LT
  R : LT
  F : LT
  M : LT
  E : LT
  B : LT
  BE : LT
  A : LT
  K : LT
  PF : LT
  Q : LT
  QR : LT
  EQ : LT
  nW : ℕ
  nP : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ
  nM : ℕ
  nA : ℕ
  nK : ℕ
  nPF : ℕ
  nQ : ℕ
  nQR : ℕ
  nEQ : ℕ

/-- No row, no position: `2^20 - 1`. -/
def NONE : ℕ := 1048575

/-- The entry rows' scope, `(0, 2^20 - 1, 0)`. -/
def FULL : ℕ := 1099510579200

/-- Field `[o, o + 2^k)` of an item, `m = 2^k`. -/
def fld (x o m : ℕ) : ℕ := Nat.mod (Nat.shiftRight x o) m

/-- Two value numbers packed. -/
def pk2 (a b : ℕ) : ℕ := a + b * 2097152

/-- Three value numbers packed. -/
def pk3 (a b d : ℕ) : ℕ := a + b * 2097152 + d * 4398046511104

/-- A scope lane `lo + hi * 2^20 + b * 2^40` contains `p`. -/
def live (s p : ℕ) : Bool := Nat.ble (Nat.mod s 1048576) p && Nat.blt p (Nat.mod (Nat.div s 1048576) 1048576)

/-- `c` (cell) in the run of base cell `rb`, stride `S`, constant bounds `lo ≤ k < hi`: the same bases, an offset
`rb.off + S * k`. -/
def inRun (c rb S lo hi : ℕ) : Bool :=
  natSeq (Nat.sub (Nat.mod c 4294967296) (Nat.mod rb 4294967296)) fun d =>
    Nat.beq (Nat.div c 4294967296) (Nat.div rb 4294967296) && Nat.ble (Nat.mod rb 4294967296) (Nat.mod c 4294967296) &&
      Nat.blt 0 S && Nat.beq (Nat.mod d S) 0 && Nat.ble lo (Nat.div d S) && Nat.blt (Nat.div d S) hi

/-- `c` is the cell `a` plus the offset `k`, without carry. -/
def plus (a k c : ℕ) : Bool := Nat.beq (Nat.add a k) c && Nat.ble k (Nat.mod c 4294967296)

/-- Fact row `f` is an order, live at `p`: `t = 0`, or, under the guard `G > 0`, `t = 2 * G`. -/
def ltF (T : Tabs) (G f p : ℕ) : Bool :=
  natSeq (lane T.F (4 * f + 3)) fun t =>
    Nat.blt f T.nF && (Nat.beq t 0 || (Nat.blt 0 G && Nat.beq t (2 * G))) && live (lane T.F (4 * f + 2)) p

/-- Fact row `f` is `(a, b)`, an order, live at `p`, under the guard `G` (`ltF`). -/
def isF (T : Tabs) (G f p a b : ℕ) : Bool :=
  ltF T G f p && Nat.beq (lane T.F (4 * f)) a && Nat.beq (lane T.F (4 * f + 1)) b

/-- Environment row `r` is live at `p`, of value `v`. -/
def isE (T : Tabs) (r p v : ℕ) : Bool :=
  Nat.blt r T.nE && Nat.beq (lane T.E (3 * r)) v && live (lane T.E (3 * r + 2)) p

/-- Equation row `r` is live at `p`, of the cells `a` and `b`, either way. -/
def isEq (T : Tabs) (r p a b : ℕ) : Bool :=
  natSeq (lane T.EQ (3 * r)) fun ea => natSeq (lane T.EQ (3 * r + 1)) fun eb =>
    Nat.blt r T.nEQ && live (lane T.EQ (3 * r + 2)) p &&
      ((Nat.beq ea a && Nat.beq eb b) || (Nat.beq ea b && Nat.beq eb a))

/-- Bases entry `j` of the bases `start * 256 + count`, or `2^52` (above every entry) past the end. -/
def entry (T : Tabs) (b j : ℕ) : ℕ :=
  kif (Nat.blt j (Nat.mod b 256)) (lane T.BE (Nat.add (Nat.div b 256) j)) 4503599627370496

/-- The `n` remaining entries of `C` (from `ic`) are those of `A` (from `ia`) merged with those of `B` (from `ib`),
`B`'s exponents times `S`; then `A` and `B` are exhausted. -/
def mergeGo (T : Tabs) (a b c S : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ ia ib => Nat.beq ia (Nat.mod a 256) && Nat.beq ib (Nat.mod b 256))
    (fun _ r ic ia ib => natSeq (entry T c ic) fun ce => natSeq (entry T a ia) fun ae =>
      natSeq (entry T b ib) fun be =>
      kif (Nat.beq (Nat.div ae 2048) (Nat.div ce 2048))
        (kif (Nat.beq (Nat.div be 2048) (Nat.div ce 2048))
          (Nat.beq (Nat.mod ce 2048) (Nat.add (Nat.mod ae 2048) (Nat.mul S (Nat.mod be 2048))) &&
            r (ic + 1) (ia + 1) (ib + 1))
          (Nat.blt (Nat.div ce 2048) (Nat.div be 2048) && Nat.beq ce ae && r (ic + 1) (ia + 1) ib))
        (Nat.beq (Nat.div be 2048) (Nat.div ce 2048) && Nat.blt (Nat.div ce 2048) (Nat.div ae 2048) &&
          Nat.beq (Nat.mod ce 2048) (Nat.mul S (Nat.mod be 2048)) && r (ic + 1) ia (ib + 1))) n

/-- Product row `m`: the bases of id `C` are those of `A` times those of `B` to the `S`. -/
def mergeOk (T : Tabs) (m : ℕ) : Bool :=
  natSeq (lane T.B (lane T.M (4 * m))) fun c => natSeq (lane T.B (lane T.M (4 * m + 1))) fun a =>
  natSeq (lane T.B (lane T.M (4 * m + 2))) fun b =>
    mergeGo T a b c (lane T.M (4 * m + 3)) (Nat.mod c 256) 0 0 0

/-- The cursor `u` at lane `i` moved to lane `i + 1`: shifted, or the next chunk's leaf (`adv_cur`). -/
def adv (t : LT) (i u : ℕ) : ℕ :=
  kif (Nat.beq (Nat.mod (i + 1) 128) 0) (cur t (i + 1)) (Nat.div u 18446744073709551616)

/-- Entry `j` of bases with `n` entries, at the cursor `u`, or `2^52` past the end. -/
def ent (n j u : ℕ) : ℕ := kif (Nat.blt j n) (Nat.mod u 18446744073709551616) 4503599627370496

/-- **`mergeGo` reading the entries by cursors** `uc`, `ua`, `ub` (`mergeGoC_eq`): the lanes of `BE` read in order,
one chunk at a time. -/
def mergeGoC (T : Tabs) (a b c S : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ ia ib _ _ _ => Nat.beq ia (Nat.mod a 256) && Nat.beq ib (Nat.mod b 256))
    (fun _ r ic ia ib uc ua ub =>
      kif (Nat.beq (Nat.div (ent (Nat.mod a 256) ia ua) 2048) (Nat.div (ent (Nat.mod c 256) ic uc) 2048))
        (kif (Nat.beq (Nat.div (ent (Nat.mod b 256) ib ub) 2048) (Nat.div (ent (Nat.mod c 256) ic uc) 2048))
          (Nat.beq (Nat.mod (ent (Nat.mod c 256) ic uc) 2048)
              (Nat.add (Nat.mod (ent (Nat.mod a 256) ia ua) 2048)
                (Nat.mul S (Nat.mod (ent (Nat.mod b 256) ib ub) 2048))) &&
            r (ic + 1) (ia + 1) (ib + 1) (adv T.BE (Nat.div c 256 + ic) uc) (adv T.BE (Nat.div a 256 + ia) ua)
              (adv T.BE (Nat.div b 256 + ib) ub))
          (Nat.blt (Nat.div (ent (Nat.mod c 256) ic uc) 2048) (Nat.div (ent (Nat.mod b 256) ib ub) 2048) &&
            Nat.beq (ent (Nat.mod c 256) ic uc) (ent (Nat.mod a 256) ia ua) &&
            r (ic + 1) (ia + 1) ib (adv T.BE (Nat.div c 256 + ic) uc) (adv T.BE (Nat.div a 256 + ia) ua) ub))
        (Nat.beq (Nat.div (ent (Nat.mod b 256) ib ub) 2048) (Nat.div (ent (Nat.mod c 256) ic uc) 2048) &&
          Nat.blt (Nat.div (ent (Nat.mod c 256) ic uc) 2048) (Nat.div (ent (Nat.mod a 256) ia ua) 2048) &&
          Nat.beq (Nat.mod (ent (Nat.mod c 256) ic uc) 2048) (Nat.mul S (Nat.mod (ent (Nat.mod b 256) ib ub) 2048)) &&
          r (ic + 1) ia (ib + 1) (adv T.BE (Nat.div c 256 + ic) uc) ua (adv T.BE (Nat.div b 256 + ib) ub))) n

/-- A product row `(C, A, B, S)` by its merge walk (`mergeOk`'s, by cursors). -/
def mergeRow (T : Tabs) (C A B S : ℕ) : Bool :=
  natSeq (lane T.B C) fun c => natSeq (lane T.B A) fun a => natSeq (lane T.B B) fun b =>
    mergeGoC T a b c S (Nat.mod c 256) 0 0 0 (cur T.BE (Nat.div c 256)) (cur T.BE (Nat.div a 256))
      (cur T.BE (Nat.div b 256))

/-- `appRow`'s last entry `ce` of `C`: `B`'s one base, to `S` times its exponent; read only where `C` extends `A` in
place, so that another row pays two reads more than its merge walk. -/
def appEnd (T : Tabs) (B S ce : ℕ) : Bool :=
  natSeq (lane T.B B) fun b => natSeq (lane T.BE (Nat.div b 256)) fun be =>
    Nat.beq (Nat.mod b 256) 1 && Nat.beq (Nat.div ce 2048) (Nat.div be 2048) &&
      Nat.beq (Nat.mod ce 2048) (Nat.mul S (Nat.mod be 2048))

/-- **A product row `(C, A, B, S)` extending `A` by `B`'s one base**: the bases of `C` start at `A`'s and have one
more, the last `B`'s base to `S` times its exponent. A walk that builds a product a base at a time is checked in a
few reads, where its merge walk reads every base. -/
def appRow (T : Tabs) (C A B S : ℕ) : Bool :=
  natSeq (lane T.B C) fun c => natSeq (lane T.B A) fun a =>
    kif (Nat.beq (Nat.div c 256) (Nat.div a 256) && Nat.beq (Nat.mod c 256) (Nat.add (Nat.mod a 256) 1))
      (appEnd T B S (lane T.BE (Nat.add (Nat.div c 256) (Nat.mod a 256)))) false

/-- A product row by `appRow`, else by its merge walk. -/
def prodRow (T : Tabs) (C A B S : ℕ) : Bool := appRow T C A B S || mergeRow T C A B S

/-- The `n` product rows from row `m`, the cursor `u` at its first lane. -/
def prodsGo (T : Tabs) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ r m u => prodRow T (Nat.mod u 18446744073709551616)
        (Nat.mod (Nat.div u 18446744073709551616) 18446744073709551616)
        (Nat.mod (Nat.div u 340282366920938463463374607431768211456) 18446744073709551616)
        (Nat.mod (Nat.div u 6277101735386680763835789423207666416102355444464034512896) 18446744073709551616) &&
      r (m + 1) (kif (Nat.beq (Nat.mod (m + 1) 32) 0) (cur T.M (4 * (m + 1)))
        (Nat.div u 115792089237316195423570985008687907853269984665640564039457584007913129639936))) n

/-- **Every product row**, each by `prodRow` (`prodsOk_rowOk`): the rows of `M` read in order by a cursor. -/
def prodsOk (T : Tabs) : Bool := prodsGo T T.nM 0 (cur T.M 0)

/-! ### The cursors' reads -/

theorem lane_cur (t : LT) (i : ℕ) : lane t i = Nat.mod (cur t i) 18446744073709551616 := rfl

theorem cur_succ (t : LT) {i : ℕ} (h : Nat.mod (i + 1) 128 ≠ 0) :
    cur t (i + 1) = Nat.div (cur t i) 18446744073709551616 := by
  have h' : (i + 1) % 128 ≠ 0 := h
  have hd : Nat.div (i + 1) 128 = Nat.div i 128 := by show (i + 1) / 128 = i / 128; omega
  have hm : Nat.mod (i + 1) 128 = Nat.mod i 128 + 1 := by show (i + 1) % 128 = i % 128 + 1; omega
  unfold cur
  rw [Exec.natSeq_eq, Exec.natSeq_eq, hd, hm]
  show _ >>> (64 * (i % 128 + 1)) = (_ >>> (64 * (i % 128))) / 18446744073709551616
  rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]

theorem adv_cur (t : LT) (i : ℕ) : adv t i (cur t i) = cur t (i + 1) := by
  unfold adv
  cases h : Nat.beq (Nat.mod (i + 1) 128) 0
  · exact (cur_succ t (Nat.ne_of_beq_eq_false h)).symm
  · rfl

theorem ent_cur (T : Tabs) (b j : ℕ) :
    ent (Nat.mod b 256) j (cur T.BE (Nat.div b 256 + j)) = entry T b j := by
  unfold ent entry
  rw [lane_cur]
  rfl

theorem mergeGo_succ (T : Tabs) (a b c S n ic ia ib : ℕ) :
    mergeGo T a b c S (n + 1) ic ia ib =
      kif (Nat.beq (Nat.div (entry T a ia) 2048) (Nat.div (entry T c ic) 2048))
        (kif (Nat.beq (Nat.div (entry T b ib) 2048) (Nat.div (entry T c ic) 2048))
          (Nat.beq (Nat.mod (entry T c ic) 2048)
              (Nat.add (Nat.mod (entry T a ia) 2048) (Nat.mul S (Nat.mod (entry T b ib) 2048))) &&
            mergeGo T a b c S n (ic + 1) (ia + 1) (ib + 1))
          (Nat.blt (Nat.div (entry T c ic) 2048) (Nat.div (entry T b ib) 2048) &&
            Nat.beq (entry T c ic) (entry T a ia) &&
            mergeGo T a b c S n (ic + 1) (ia + 1) ib))
        (Nat.beq (Nat.div (entry T b ib) 2048) (Nat.div (entry T c ic) 2048) &&
          Nat.blt (Nat.div (entry T c ic) 2048) (Nat.div (entry T a ia) 2048) &&
          Nat.beq (Nat.mod (entry T c ic) 2048) (Nat.mul S (Nat.mod (entry T b ib) 2048)) &&
          mergeGo T a b c S n (ic + 1) ia (ib + 1)) := by
  delta mergeGo
  simp only [Exec.natSeq_eq]

theorem mergeGoC_succ (T : Tabs) (a b c S n ic ia ib uc ua ub : ℕ) :
    mergeGoC T a b c S (n + 1) ic ia ib uc ua ub =
      kif (Nat.beq (Nat.div (ent (Nat.mod a 256) ia ua) 2048) (Nat.div (ent (Nat.mod c 256) ic uc) 2048))
        (kif (Nat.beq (Nat.div (ent (Nat.mod b 256) ib ub) 2048) (Nat.div (ent (Nat.mod c 256) ic uc) 2048))
          (Nat.beq (Nat.mod (ent (Nat.mod c 256) ic uc) 2048)
              (Nat.add (Nat.mod (ent (Nat.mod a 256) ia ua) 2048)
                (Nat.mul S (Nat.mod (ent (Nat.mod b 256) ib ub) 2048))) &&
            mergeGoC T a b c S n (ic + 1) (ia + 1) (ib + 1) (adv T.BE (Nat.div c 256 + ic) uc)
              (adv T.BE (Nat.div a 256 + ia) ua) (adv T.BE (Nat.div b 256 + ib) ub))
          (Nat.blt (Nat.div (ent (Nat.mod c 256) ic uc) 2048) (Nat.div (ent (Nat.mod b 256) ib ub) 2048) &&
            Nat.beq (ent (Nat.mod c 256) ic uc) (ent (Nat.mod a 256) ia ua) &&
            mergeGoC T a b c S n (ic + 1) (ia + 1) ib (adv T.BE (Nat.div c 256 + ic) uc)
              (adv T.BE (Nat.div a 256 + ia) ua) ub))
        (Nat.beq (Nat.div (ent (Nat.mod b 256) ib ub) 2048) (Nat.div (ent (Nat.mod c 256) ic uc) 2048) &&
          Nat.blt (Nat.div (ent (Nat.mod c 256) ic uc) 2048) (Nat.div (ent (Nat.mod a 256) ia ua) 2048) &&
          Nat.beq (Nat.mod (ent (Nat.mod c 256) ic uc) 2048) (Nat.mul S (Nat.mod (ent (Nat.mod b 256) ib ub) 2048)) &&
          mergeGoC T a b c S n (ic + 1) ia (ib + 1) (adv T.BE (Nat.div c 256 + ic) uc) ua
            (adv T.BE (Nat.div b 256 + ib) ub)) := rfl

/-- **The merge walk by cursors** is `mergeGo`, the cursors at the entries' lanes. -/
theorem mergeGoC_eq (T : Tabs) (a b c S : ℕ) : ∀ (n ic ia ib : ℕ),
    mergeGoC T a b c S n ic ia ib (cur T.BE (Nat.div c 256 + ic)) (cur T.BE (Nat.div a 256 + ia))
      (cur T.BE (Nat.div b 256 + ib)) = mergeGo T a b c S n ic ia ib
  | 0, _, _, _ => rfl
  | n + 1, ic, ia, ib => by
    rw [mergeGoC_succ, mergeGo_succ, ent_cur, ent_cur, ent_cur, adv_cur, adv_cur, adv_cur]
    simp only [Nat.add_assoc, mergeGoC_eq T a b c S n]

theorem mergeOk_row (T : Tabs) (m : ℕ) :
    mergeOk T m = mergeRow T (lane T.M (4 * m))
        (lane T.M (4 * m + 1)) (lane T.M (4 * m + 2)) (lane T.M (4 * m + 3)) := by
  unfold mergeOk mergeRow
  simp only [Exec.natSeq_eq]
  rw [← mergeGoC_eq]
  simp only [Nat.add_zero]

theorem ndiv_ndiv (x a b : ℕ) : Nat.div (Nat.div x a) b = Nat.div x (a * b) := Nat.div_div_eq_div_mul x a b

/-- Product row `m` by `prodRow`. -/
def rowOk (T : Tabs) (m : ℕ) : Bool :=
  prodRow T (lane T.M (4 * m)) (lane T.M (4 * m + 1)) (lane T.M (4 * m + 2)) (lane T.M (4 * m + 3))

theorem prodsGo_spec (T : Tabs) : ∀ (n m : ℕ), Nat.mod (4 * m) 128 + 3 < 128 →
    prodsGo T n m (cur T.M (4 * m)) = true → ∀ k, m ≤ k → k < m + n → rowOk T k = true
  | 0, m, _, _, k, h1, h2 => by omega
  | n + 1, m, hm, h, k, h1, h2 => by
    change (prodRow T _ _ _ _ && prodsGo T n (m + 1) _) = true at h
    rw [Bool.and_eq_true] at h
    have hm' : (4 * m) % 128 + 3 < 128 := hm
    have c1 : cur T.M (4 * m + 1) = Nat.div (cur T.M (4 * m)) 18446744073709551616 :=
      cur_succ T.M (by show (4 * m + 1) % 128 ≠ 0; omega)
    have c2 : cur T.M (4 * m + 1 + 1) = Nat.div (cur T.M (4 * m + 1)) 18446744073709551616 :=
      cur_succ T.M (by show (4 * m + 1 + 1) % 128 ≠ 0; omega)
    have c3 : cur T.M (4 * m + 2 + 1) = Nat.div (cur T.M (4 * m + 2)) 18446744073709551616 :=
      cur_succ T.M (by show (4 * m + 2 + 1) % 128 ≠ 0; omega)
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [rowOk, lane_cur, lane_cur, lane_cur, lane_cur, show 4 * m + 3 = 4 * m + 2 + 1 from rfl, c3,
        show 4 * m + 2 = 4 * m + 1 + 1 from rfl, c2, c1]
      simp only [ndiv_ndiv, Nat.reduceMul]
      exact h.1
    · refine prodsGo_spec T n (m + 1) (by show (4 * (m + 1)) % 128 + 3 < 128; omega) ?_ k (by omega) (by omega)
      have hn : kif (Nat.beq (Nat.mod (m + 1) 32) 0) (cur T.M (4 * (m + 1)))
          (Nat.div (cur T.M (4 * m)) 115792089237316195423570985008687907853269984665640564039457584007913129639936) =
          cur T.M (4 * (m + 1)) := by
        cases hb : Nat.beq (Nat.mod (m + 1) 32) 0
        · have hb' : (m + 1) % 32 ≠ 0 := Nat.ne_of_beq_eq_false hb
          have h4 : cur T.M (4 * m + 3 + 1) = Nat.div (cur T.M (4 * m + 3)) 18446744073709551616 :=
            cur_succ T.M (by show (4 * m + 3 + 1) % 128 ≠ 0; omega)
          rw [show 4 * (m + 1) = 4 * m + 3 + 1 by omega, h4, show 4 * m + 3 = 4 * m + 2 + 1 from rfl, c3,
            show 4 * m + 2 = 4 * m + 1 + 1 from rfl, c2, c1]
          simp only [ndiv_ndiv, Nat.reduceMul]
        · rfl
      rw [← hn]
      exact h.2

/-- **The product rows**: `prodsOk` checks `rowOk` of every row below `nM`. -/
theorem prodsOk_rowOk {T : Tabs} (h : prodsOk T = true) {m : ℕ} (hm : m < T.nM) : rowOk T m = true :=
  prodsGo_spec T T.nM 0 (by decide) h m (Nat.zero_le _) (by omega)

/-- Product row `m` is `(C, A, B, S)` on the bases of the cells `c`, `a`, `b`. -/
def isM (T : Tabs) (m c a b S : ℕ) : Bool :=
  Nat.blt m T.nM && Nat.beq (lane T.M (4 * m)) (Nat.div c 4294967296) &&
    Nat.beq (lane T.M (4 * m + 1)) (Nat.div a 4294967296) &&
    Nat.beq (lane T.M (4 * m + 2)) (Nat.div b 4294967296) && Nat.beq (lane T.M (4 * m + 3)) S

/-- The cell `c` is the base `v` (exponent 1) shifted by `off`. -/
def isBase (T : Tabs) (c v off : ℕ) : Bool :=
  natSeq (lane T.B (Nat.div c 4294967296)) fun b =>
    Nat.beq (Nat.mod b 256) 1 && Nat.beq (lane T.BE (Nat.div b 256)) (Nat.add (Nat.mul v 2048) 1) &&
      Nat.beq (Nat.mod c 4294967296) off

/-- The cell `c` is the pointer of value `v` plus `off`: its environment row `r` live at `p`, or (`r = NONE`) its
base. -/
def ptrIs (T : Tabs) (p r v off c : ℕ) : Bool :=
  kif (Nat.beq r 1048575) (isBase T c v off) (isE T r p v && plus (lane T.E (3 * r + 1)) off c)

/-- A fact's side `f`: the constant `v` (`r = NONE`), or the cell of environment row `r`, live at `p`, of value `v`. -/
def side (T : Tabs) (p r v f : ℕ) : Bool :=
  kif (Nat.beq r 1048575) (Nat.blt v 4294967296 && Nat.beq f v) (isE T r p v && Nat.beq (lane T.E (3 * r + 1)) f)

/-- A run bound's side `f`: the constant `v` (`r = NONE`), or the cell of environment row `r`, live at `p`, of value
`v`, plus `o` (without carry). -/
def sideO (T : Tabs) (p r v o f : ℕ) : Bool :=
  kif (Nat.beq r 1048575) (Nat.blt v 4294967296 && Nat.beq f v) (isE T r p v && plus (lane T.E (3 * r + 1)) o f)

/-- No row, a side the walk reads as a monomial: `2^20 - 2`. -/
def MONO : ℕ := 1048574

/-- A residual's or termination fact's side `f`: `side`, or (`r = MONO`) a monomial the walk checks (`idxOk`). -/
def sideR (T : Tabs) (p r v f : ℕ) : Bool := Nat.beq r 1048574 || side T p r v f

/-- **A path fact** `(a, b)`: arm `j` of the selector of value `v`, environment row `r` (live at `p`); `hv` picks
the fact (the module doc). -/
def pathFact (T : Tabs) (p r v j hv a b : ℕ) : Bool :=
  natSeq (lane T.E (3 * r + 1)) fun m =>
  isE T r p v && Nat.blt (j + 1) 4294967296 &&
  kif (Nat.beq hv 0) (Nat.blt 0 j && Nat.beq a (j - 1) && Nat.beq b m)
  (kif (Nat.beq hv 1) (Nat.beq a m && Nat.beq b (j + 1))
  (natSeq (Nat.mod m 4294967296) fun t => natSeq (Nat.mul (Nat.div m 4294967296) 4294967296) fun bc =>
    natSeq (lane T.B (Nat.div m 4294967296)) fun bi =>
    Nat.ble t j && Nat.beq (Nat.mod bi 256) 1 && Nat.beq (Nat.mod (lane T.BE (Nat.div bi 256)) 2048) 1 &&
    kif (Nat.beq hv 2) (Nat.blt t j && Nat.beq a (j - t - 1) && Nat.beq b bc)
      (Nat.beq hv 3 && Nat.beq a bc && Nat.beq b (j - t + 1))))

/-! ## The items' checks -/

/-- Kinds 5 and 6: an item citing the run `R[r1]` (base `rb`, stride `rS`, bounds `rlo`, `rhi`). -/
def runItem (T : Tabs) (x k p r2 c rb rS rlo rhi : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun G =>
  natSeq (fld x 129 1048576) fun r3 => natSeq (fld x 149 1048576) fun r4 =>
  natSeq (fld x 169 18446744073709551616) fun J =>
  kif (Nat.beq k 5)
    (isM T r3 c rb J rS &&
      Nat.beq (Nat.mod c 4294967296) (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod J 4294967296))) &&
      isF T G r2 p J rhi &&
      (Nat.beq rlo 0 || Nat.beq rlo J || (Nat.blt (Nat.mod J 4294967296) 4294967295 && isF T G r4 p rlo (Nat.add J 1))))
    (natSeq (fld x 233 18446744073709551616) fun qh => natSeq (fld x 297 16) fun lv => natSeq (fld x 301 16) fun hv =>
      Nat.beq k 6 && Nat.beq c rb && Nat.beq r3 rS &&
      kif (Nat.beq lv 0) (Nat.beq J rlo) (kif (Nat.beq lv 1) (Nat.blt J 4294967296 && Nat.ble rlo J)
        (Nat.beq lv 2 && Nat.blt (Nat.mod rlo 4294967296) 4294967295 && Nat.beq J (Nat.add rlo 1) &&
          isF T G r2 p rlo rhi)) &&
      kif (Nat.beq hv 0) (Nat.beq qh rhi) (kif (Nat.beq hv 1) (Nat.blt rhi 4294967296 && Nat.ble qh rhi)
        (kif (Nat.beq hv 2) (isF T G r4 p qh rhi)
          (kif (Nat.beq hv 3) (Nat.ble 1 (Nat.mod qh 4294967296) && isF T G r4 p (Nat.sub qh 1) rhi)
        (kif (Nat.beq hv 4) (Nat.blt (Nat.mod rhi 4294967296) 4294967295 && isF T G r4 p qh (Nat.add rhi 1))
        (natSeq (lane T.F (4 * r4)) fun fa => Nat.beq hv 5 && ltF T G r4 p && Nat.blt qh 4294967296 &&
          Nat.blt fa 4294967296 && Nat.ble (Nat.sub qh 1) fa && Nat.beq (lane T.F (4 * r4 + 1)) rhi))))))

/-- Lane `i` of the runs, `Q`'s (`q`) or `R`'s. -/
def runLane (T : Tabs) (q : Bool) (i : ℕ) : ℕ := kif q (lane T.Q i) (lane T.R i)

/-- Kind 3 with `hv = 2`, a cell of a run witnessed next: kind 3's membership in the run of base cell `X`, stride
`r4`, the constant lower bound `Z`, the upper bound `F[r2]`'s second side. -/
def derItem (T : Tabs) (x p r2 c : ℕ) : Bool :=
  natSeq (fld x 233 18446744073709551616) fun rb => natSeq (fld x 149 1048576) fun rS =>
  natSeq (fld x 369 1048576) fun rlo => natSeq (lane T.F (4 * r2)) fun fa => natSeq (lane T.F (4 * r2 + 1)) fun rhi =>
    ltF T (fld x 305 18446744073709551616) r2 p && Nat.blt fa 4294967296 &&
    kif (Nat.beq (fld x 297 16) 0) (inRun c rb rS rlo (Nat.add fa 1))
      (natSeq (fld x 169 18446744073709551616) fun k =>
        Nat.beq (fld x 297 16) 1 && Nat.ble 1 k && Nat.ble (Nat.add (Nat.sub k 1) rlo) fa &&
          isM T (fld x 129 1048576) c rb rhi rS &&
          Nat.beq (Nat.add (Nat.mod c 4294967296) (Nat.mul rS k))
            (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod rhi 4294967296))))

/-- Kinds 0 to 6: the witnesses. -/
def witItem (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  kif (Nat.beq k 0) (Nat.blt r1 T.nW && Nat.beq (lane T.W (3 * r1)) c && live (lane T.W (3 * r1 + 1)) p)
  (kif (Nat.beq k 1) (Nat.blt r1 T.nP && Nat.beq (lane T.P r1) c)
  (natSeq (fld x 109 1048576) fun r2 =>
  kif (Nat.beq k 3 && Nat.beq (fld x 301 16) 2) (derItem T x p r2 c)
  (bseq (Nat.beq (fld x 301 16) 1 && !Nat.beq k 6) fun q =>
  natSeq (kif q (6 * r1) (5 * r1)) fun i =>
  (natSeq (runLane T q i) fun rb => natSeq (runLane T q (i + 1)) fun rS =>
   natSeq (runLane T q (i + 2)) fun rlo => natSeq (runLane T q (i + 3)) fun rhi =>
   Nat.blt r1 (kif q T.nQ T.nR) && live (runLane T q (kif q (i + 5) (i + 4))) p &&
   kif (Nat.beq k 2) (Nat.blt rlo 4294967296 && Nat.blt rhi 4294967296 && inRun c rb rS rlo rhi)
   (kif (Nat.beq k 3)
     (natSeq (lane T.F (4 * r2)) fun fa =>
       ltF T (fld x 305 18446744073709551616) r2 p && Nat.blt rlo 4294967296 && Nat.blt fa 4294967296 &&
       Nat.beq (lane T.F (4 * r2 + 1)) rhi &&
       kif (Nat.beq (fld x 297 16) 0) (inRun c rb rS rlo (Nat.add fa 1))
         (natSeq (fld x 169 18446744073709551616) fun k =>
           Nat.beq (fld x 297 16) 1 && Nat.ble 1 k && Nat.ble (Nat.add (Nat.sub k 1) rlo) fa &&
             isM T (fld x 129 1048576) c rb rhi rS &&
             Nat.beq (Nat.add (Nat.mod c 4294967296) (Nat.mul rS k))
               (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod rhi 4294967296)))))
   (kif (Nat.beq k 4)
     (natSeq (fld x 305 18446744073709551616) fun Y =>
       sideR T p (fld x 129 1048576) (Nat.mod Y 2097152) rlo &&
         sideR T p (fld x 149 1048576) (Nat.mod (Nat.div Y 2097152) 2097152) rhi)
     (runItem T x k p r2 c rb rS rlo rhi)))))))

/-! Each kind's check its own definition: the kernel instantiates a definition's whole body at each use. -/

/-- Kind 7 with `hv = 2`, a read naming a ghost: `E[e]` is the value `d`'s, of scope `X`, its cell ghost `j`'s base
(`GB + j`). -/
def ghostRow (T : Tabs) (e d j X : ℕ) : Bool :=
  Nat.blt e T.nE && Nat.beq (lane T.E (3 * e)) d && isBase T (lane T.E (3 * e + 1)) (Nat.add GB j) 0 &&
    Nat.beq (lane T.E (3 * e + 2)) X

/-- Kind 7 with `hv = 3`, a read taking the word stored at its cell: `W[w]` live at the cell `c`, of the word of value
`u` (`E[z]` live, of value `u`); `E[e]` is the value `d`'s, of `u`'s cell, of scope `X`. -/
def storedRow (T : Tabs) (p e w z d c X : ℕ) : Bool :=
  natSeq (lane T.W (3 * w + 2)) fun u =>
    Nat.blt w T.nW && Nat.beq (lane T.W (3 * w)) c && live (lane T.W (3 * w + 1)) p && Nat.blt 0 u &&
      isE T z p (Nat.sub u 1) && Nat.blt e T.nE && Nat.beq (lane T.E (3 * e)) d &&
      Nat.beq (lane T.E (3 * e + 1)) (lane T.E (3 * z + 1)) && Nat.beq (lane T.E (3 * e + 2)) X

set_option linter.unusedVariables false in
/-- Kind 7. -/
def dLoad (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 => natSeq (fld x 305 18446744073709551616) fun Y =>
    natSeq (fld x 297 16) (fun lv =>
      kif (Nat.beq lv 1) (Nat.blt r3 4294967296 && Nat.beq c r3) (Nat.beq lv 2 || ptrIs T p r1 r2 r3 c)) &&
    (Nat.beq r4 1048575 || (Nat.blt r4 T.nW && Nat.beq (lane T.W (3 * r4)) c && Nat.beq (lane T.W (3 * r4 + 1)) X &&
      Nat.beq (lane T.W (3 * r4 + 2)) Y)) &&
    (!Nat.beq (fld x 301 16) 2 || (Nat.blt 0 Y &&
        ghostRow T (fld x 389 4294967296) (Nat.sub Y 1) (fld x 421 4294967296) X)) &&
    (!Nat.beq (fld x 301 16) 3 || (Nat.blt 0 Y &&
        storedRow T p (fld x 389 4294967296) (fld x 421 4294967296) (fld x 369 1048576) (Nat.sub Y 1) c X))

/-- A signature cell's cell `c` at a site (kinds 7, 12, 28): the pointer's cell `+ off` (`lv = 0`, `ptrIs`), the
constant `off` (`lv = 1`), or a product, its factors next (`lv = 2`). -/
def siteCell (T : Tabs) (p r1 v off lv c : ℕ) : Bool :=
  kif (Nat.beq lv 1) (Nat.blt off 4294967296 && Nat.beq c off) (Nat.beq lv 2 || ptrIs T p r1 v off c)

set_option linter.unusedVariables false in
/-- Kind 12: a pointer fact used, `PF[r4]` live at the cell `c` with at least `Z` offsets, (`hv = 1`) the pointer
run `Q[r4]` live with at least `Z` offsets, or (`hv = 2`) `W[r4]` live at the cell `c`, its word value `Y - 1`, whose
cell is `J` (`E[X]` live, or `X = NONE` its base). -/
def dPf (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 =>
    siteCell T p r1 r2 r3 (Nat.mod (fld x 297 16) 4) c &&
      kif (Nat.beq (fld x 301 16) 1)
        (Nat.blt r4 T.nQ && Nat.ble (fld x 369 1048576) (lane T.Q (6 * r4 + 4)) && live (lane T.Q (6 * r4 + 5)) p)
      (kif (Nat.beq (fld x 301 16) 2)
        (natSeq (fld x 305 18446744073709551616) fun Y => natSeq (fld x 169 18446744073709551616) fun J =>
          Nat.blt r4 T.nW && Nat.beq (lane T.W (3 * r4)) c && live (lane T.W (3 * r4 + 1)) p && Nat.blt 0 Y &&
            Nat.beq (lane T.W (3 * r4 + 2)) Y && ptrIs T p X (Nat.sub Y 1) 0 J)
        (Nat.blt r4 T.nPF && Nat.beq (lane T.PF (3 * r4)) c && Nat.ble (fld x 369 1048576) (lane T.PF (3 * r4 + 1)) &&
          live (lane T.PF (3 * r4 + 2)) p))

/-- The word of the cell `m` has an exponent: `m` a constant, or a side of the fact `F[r]` (its first, of an exponent
fact), live at `p`, unguarded or under the guard `G`. -/
def hasExp (T : Tabs) (G p r m : ℕ) : Bool :=
  natSeq (lane T.F (4 * r + 3)) fun t =>
  Nat.blt m 4294967296 ||
    (Nat.blt r T.nF && live (lane T.F (4 * r + 2)) p &&
      (Nat.beq (Nat.div t 2) 0 || (Nat.blt 0 G && Nat.beq (Nat.div t 2) G)) &&
      (Nat.beq (lane T.F (4 * r)) m || (Nat.beq (Nat.mod t 2) 0 && Nat.beq (lane T.F (4 * r + 1)) m)))

set_option linter.unusedVariables false in
/-- Kind 31: the cell `c` is `Q * J^S`, `Q` the base of `R[r1]` (live) shifted back by its stride `S`, its lower bound
`0` (`hv` 0, 1) or `1` (`hv = 2`); `J` at most its upper bound `hi`: `F[r2] = (J, hi + 1)` (`hv = 0`), or the same
bases, a lower offset, `hi`'s exponent by `F[r2]`, `J`'s by `F[r4]` unless `J = hi`. -/
def dPrep (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (lane T.R (5 * r1)) fun rb => natSeq (lane T.R (5 * r1 + 1)) fun S => natSeq (lane T.R (5 * r1 + 3)) fun hi =>
  natSeq (fld x 169 18446744073709551616) fun J => natSeq (fld x 301 16) fun hv =>
  natSeq (fld x 305 18446744073709551616) fun G =>
    Nat.blt r1 T.nR && live (lane T.R (5 * r1 + 4)) p && Nat.beq (lane T.R (5 * r1 + 2)) (kif (Nat.beq hv 2) 1 0) &&
      Nat.ble S (Nat.mod rb 4294967296) && isM T r3 c (Nat.sub rb S) J S &&
      Nat.beq (Nat.mod c 4294967296) (Nat.add (Nat.sub (Nat.mod rb 4294967296) S) (Nat.mul S (Nat.mod J 4294967296))) &&
      kif (Nat.beq hv 0) (Nat.blt (Nat.mod hi 4294967296) 4294967295 && isF T G r2 p J (Nat.add hi 1))
        (Nat.beq (Nat.div J 4294967296) (Nat.div hi 4294967296) &&
          Nat.ble (Nat.mod J 4294967296) (Nat.mod hi 4294967296) &&
          hasExp T G p r2 hi && (Nat.beq J hi || hasExp T G p (fld x 149 1048576) J))

set_option linter.unusedVariables false in
/-- Kind 31 with `hv = 3`: the cell `c` is `rb * J^S`, `rb` the base of `R[r1]` (live), its lower bound `0`; `J` at
most its upper bound `hi`: `F[r2] = (J, hi + 1)`; the point after the run `X = rb * hi^S` (`M[r4]`). -/
def dApp (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (lane T.R (5 * r1)) fun rb => natSeq (lane T.R (5 * r1 + 1)) fun S => natSeq (lane T.R (5 * r1 + 3)) fun hi =>
  natSeq (fld x 169 18446744073709551616) fun J =>
    Nat.blt r1 T.nR && live (lane T.R (5 * r1 + 4)) p && Nat.beq (lane T.R (5 * r1 + 2)) 0 &&
      isM T r3 c rb J S &&
      Nat.beq (Nat.mod c 4294967296) (Nat.add (Nat.mod rb 4294967296) (Nat.mul S (Nat.mod J 4294967296))) &&
      Nat.blt (Nat.mod hi 4294967296) 4294967295 && isF T (fld x 305 18446744073709551616) r2 p J (Nat.add hi 1) &&
      isM T (fld x 149 1048576) X rb hi S &&
      Nat.beq (Nat.mod X 4294967296) (Nat.add (Nat.mod rb 4294967296) (Nat.mul S (Nat.mod hi 4294967296)))

set_option linter.unusedVariables false in
/-- Kind 30: the cell `c` is the word `Y - 1` of `W[r2]` (live) shifted by an offset below the count of the pointer
run `Q[r1]` (live), or in `QR[r1]`'s range (`hv = 2`), or (`hv = 1`) below the pointer fact `PF[r1]`'s (live) at
`W[r2]`'s cell. -/
def dPfr (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun Y =>
    kif (Nat.beq (fld x 301 16) 1)
      (Nat.blt r1 T.nPF && live (lane T.PF (3 * r1 + 2)) p &&
        Nat.blt (Nat.mod c 4294967296) (lane T.PF (3 * r1 + 1)) && Nat.beq (lane T.PF (3 * r1)) (lane T.W (3 * r2)))
      (Nat.blt r1 T.nQ && live (lane T.Q (6 * r1 + 5)) p &&
        kif (Nat.beq (fld x 301 16) 2)
          (Nat.blt r1 T.nQR && Nat.ble (lane T.QR (2 * r1)) (Nat.mod c 4294967296) &&
            Nat.blt (Nat.mod c 4294967296) (lane T.QR (2 * r1 + 1)))
          (Nat.blt (Nat.mod c 4294967296) (lane T.Q (6 * r1 + 4)))) &&
      Nat.blt r2 T.nW && live (lane T.W (3 * r2 + 1)) p && Nat.blt 0 Y && Nat.beq (lane T.W (3 * r2 + 2)) Y &&
      isBase T c (Nat.sub Y 1) (Nat.mod c 4294967296)

set_option linter.unusedVariables false in
/-- Kind 26: the run `(c, r3, J, X)` inside the pointer run `Q[r1]` (bounds as kind 6), at least `Z` offsets, or
(`Vh = 1`) the offsets `[Vl, Z)` within `QR[r1]`'s range. -/
def dQcov (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nQ && live (lane T.Q (6 * r1 + 5)) p &&
    kif (Nat.beq (fld x 421 4294967296) 1)
      (Nat.blt r1 T.nQR && Nat.ble (lane T.QR (2 * r1)) (fld x 389 4294967296) &&
        Nat.ble (fld x 369 1048576) (lane T.QR (2 * r1 + 1)))
      (Nat.ble (fld x 369 1048576) (lane T.Q (6 * r1 + 4))) &&
    runItem T x 6 p r2 c (lane T.Q (6 * r1)) (lane T.Q (6 * r1 + 1)) (lane T.Q (6 * r1 + 2)) (lane T.Q (6 * r1 + 3))

set_option linter.unusedVariables false in
/-- Kind 28: a callee's guarantee pointer fact, `PF[r4] = (c, J, X)`. -/
def dPfd (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 =>
    siteCell T p r1 r2 r3 (fld x 297 16) c && Nat.blt r4 T.nPF && Nat.beq (lane T.PF (3 * r4)) c &&
      Nat.beq (lane T.PF (3 * r4 + 1)) (fld x 169 18446744073709551616) && Nat.beq (lane T.PF (3 * r4 + 2)) X

set_option linter.unusedVariables false in
/-- Kind 28 with `hv = 1`, a callee's equation at the call: `EQ[r4] = (c, J, X)`, `J` a constant cell. -/
def dEqd (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 => natSeq (fld x 169 18446744073709551616) fun J =>
    siteCell T p r1 r2 r3 (fld x 297 16) c && Nat.blt J 4294967296 && Nat.blt r4 T.nEQ &&
      Nat.beq (lane T.EQ (3 * r4)) c && Nat.beq (lane T.EQ (3 * r4 + 1)) J && Nat.beq (lane T.EQ (3 * r4 + 2)) X

set_option linter.unusedVariables false in
/-- Kind 29: `Q[r1] = (c, r3, J, X, r4, Y)`. -/
def dQd (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nQ && Nat.beq (lane T.Q (6 * r1)) c && Nat.beq (lane T.Q (6 * r1 + 1)) r3 &&
    Nat.beq (lane T.Q (6 * r1 + 2)) (fld x 169 18446744073709551616) && Nat.beq (lane T.Q (6 * r1 + 3)) X &&
    Nat.beq (lane T.Q (6 * r1 + 4)) (fld x 149 1048576) &&
    Nat.beq (lane T.Q (6 * r1 + 5)) (fld x 305 18446744073709551616)

set_option linter.unusedVariables false in
/-- Kind 8. -/
def dMul (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 =>
    natSeq (lane T.E (3 * r1 + 1)) fun d =>
      natSeq (lane T.E (3 * r2 + 1)) fun a => natSeq (lane T.E (3 * r3 + 1)) fun b =>
    Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
      isE T r2 p (Nat.mod (Nat.div c 2097152) 2097152) && isE T r3 p (Nat.div c 4398046511104) &&
      isM T r4 d a b 1 && Nat.beq (Nat.mod d 4294967296) (Nat.add (Nat.mod a 4294967296) (Nat.mod b 4294967296))

set_option linter.unusedVariables false in
/-- Kind 9; `lv = 1`, a zero arm's equation, also `A[r3]` live, the sum of the two values to `J`, the three below
`2^21`. -/
def dCopy (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
    isE T r2 p (Nat.div c 2097152) && Nat.beq (lane T.E (3 * r1 + 1)) (lane T.E (3 * r2 + 1)) &&
    (!Nat.beq (fld x 297 16) 1 || natSeq (fld x 169 18446744073709551616) fun J =>
      Nat.blt J 2097152 && Nat.blt c 4398046511104 && Nat.blt r3 T.nA && live (lane T.A (2 * r3 + 1)) p &&
        (Nat.beq (lane T.A (2 * r3)) (pk3 J (Nat.mod c 2097152) (Nat.div c 2097152)) ||
          Nat.beq (lane T.A (2 * r3)) (pk3 J (Nat.div c 2097152) (Nat.mod c 2097152))))

set_option linter.unusedVariables false in
/-- Kind 10. -/
def dConst (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.blt c 4294967296 &&
    Nat.beq (lane T.E (3 * r1 + 1)) c && Nat.beq (lane T.E (3 * r1)) (fld x 169 18446744073709551616)

set_option linter.unusedVariables false in
/-- Kind 11. -/
def dFact (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (lane T.F (4 * r1)) fun fa => natSeq (lane T.F (4 * r1 + 1)) fun fb =>
    natSeq (fld x 169 18446744073709551616) fun J => natSeq (fld x 297 16) fun lv =>
     Nat.blt r1 T.nF && Nat.beq (lane T.F (4 * r1 + 2)) X &&
     Nat.beq (lane T.F (4 * r1 + 3)) (kif (Nat.beq lv 4) 1 0 + 2 * fld x 305 18446744073709551616) &&
     kif (Nat.beq lv 2) (pathFact T p r3 c J (fld x 301 16) fa fb)
       (sideR T p r3 c fa && (Nat.beq lv 4 || sideR T p (fld x 149 1048576) J fb))

set_option linter.unusedVariables false in
/-- Kind 13. -/
def dBase (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nE && isBase T (lane T.E (3 * r1 + 1)) (lane T.E (3 * r1)) 0 &&
    Nat.beq (lane T.E (3 * r1 + 2)) FULL

set_option linter.unusedVariables false in
/-- Kind 14. -/
def dDiv (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (lane T.E (3 * r3 + 1)) fun b =>
    Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
    isE T r2 p (Nat.mod (Nat.div c 2097152) 2097152) && isE T r3 p (Nat.div c 4398046511104) &&
    Nat.blt b 4294967296 && plus (lane T.E (3 * r1 + 1)) b (lane T.E (3 * r2 + 1))

set_option linter.unusedVariables false in
/-- Kind 15. -/
def dHint (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nR && ptrIs T p r2 c r3 (lane T.R (5 * r1)) && Nat.beq (lane T.R (5 * r1 + 1)) 1 &&
    Nat.beq (lane T.R (5 * r1 + 2)) 0 && natSeq (fld x 169 18446744073709551616) (fun J =>
    Nat.blt J 4294967296 && Nat.beq (lane T.R (5 * r1 + 3)) J) && Nat.beq (lane T.R (5 * r1 + 4)) X

set_option linter.unusedVariables false in
/-- Kind 19. -/
def dRun (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun Y => natSeq (fld x 149 1048576) fun r4 =>
    (Nat.beq (Nat.mod (fld x 301 16) 2) 1 || ptrIs T p r1 (Nat.mod Y 2097152) r4 c) &&
      sideO T p r2 (Nat.mod (Nat.div Y 2097152) 2097152) (fld x 389 4294967296) (fld x 169 18446744073709551616) &&
      sideO T p r3 (Nat.div Y 4398046511104) (fld x 421 4294967296) X

set_option linter.unusedVariables false in
/-- Kinds 20 and 22; kind 22 with `hv = 1` also `E[r4]` live, of the value `J` and the constant cell `X`. -/
def dRet (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun Y => natSeq (fld x 169 18446744073709551616) fun J =>
    natSeq (fld x 297 16) (fun lv =>
      kif (Nat.beq lv 1) (Nat.blt r3 4294967296 && Nat.beq c r3) (Nat.beq lv 2 || ptrIs T p r2 Y r3 c)) &&
    Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1)) J && Nat.beq (lane T.E (3 * r1 + 1)) c &&
    kif (Nat.beq (Nat.mod x 32) 20) (Nat.beq (lane T.E (3 * r1 + 2)) X)
      (live (lane T.E (3 * r1 + 2)) p && (!Nat.beq (fld x 301 16) 1 || natSeq (fld x 149 1048576) fun r4 =>
        Nat.blt X 4294967296 && isE T r4 p J && Nat.beq (lane T.E (3 * r4 + 1)) X))

set_option linter.unusedVariables false in
/-- Kind 21. -/
def dRdef (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nR && Nat.beq (lane T.R (5 * r1)) c && Nat.beq (lane T.R (5 * r1 + 1)) r3 &&
    Nat.beq (lane T.R (5 * r1 + 2)) (fld x 169 18446744073709551616) && Nat.beq (lane T.R (5 * r1 + 3)) X &&
    Nat.beq (lane T.R (5 * r1 + 4)) (fld x 305 18446744073709551616)

set_option linter.unusedVariables false in
/-- Kind 23. -/
def dFac (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 169 18446744073709551616) fun J => natSeq (lane T.E (3 * r1 + 1)) fun w =>
    natSeq (fld x 369 1048576) fun e =>
    natSeq (Nat.add (Nat.mod J 4294967296) (Nat.mul e (Nat.add (Nat.mod w 4294967296) X))) fun o =>
    isE T r1 p (fld x 305 18446744073709551616) && isM T r2 c J w e && Nat.blt o 4294967296 &&
      Nat.beq (Nat.mod c 4294967296) o

set_option linter.unusedVariables false in
/-- Kind 24. -/
def dAdd (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nA && Nat.beq (lane T.A (2 * r1)) c && Nat.beq (lane T.A (2 * r1 + 1)) X

set_option linter.unusedVariables false in
/-- Kind 25. -/
def dSum (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nA && Nat.beq (lane T.A (2 * r1)) c && live (lane T.A (2 * r1 + 1)) p &&
    isE T r2 p (Nat.mod (Nat.div c 2097152) 2097152) &&
    Nat.beq (lane T.E (3 * r2 + 1)) (fld x 169 18446744073709551616) &&
    isE T r3 p (Nat.div c 4398046511104) && Nat.beq (lane T.E (3 * r3 + 1)) X

set_option linter.unusedVariables false in
/-- Kind 16. -/
def dJoin (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  kif (Nat.beq (fld x 297 16) 0)
    (Nat.blt r1 T.nW && Nat.beq (lane T.W (3 * r1 + 1)) X && Nat.beq (lane T.W (3 * r1 + 2)) 0)
    (Nat.blt r1 T.nR && Nat.beq (lane T.R (5 * r1 + 4)) X)

/-- **A source by an arm's selector** (kind 17, `lv = 1`, `hv = 1`): in the arm `[a, e)` (`c = e + a * 2^20`) of a
dispatch on the value `v`, `E[r3]` live at `a`, of scope ending at the arm, of the value `v` and the constant cell `j`
(a selector's word: `v` is `g^j` there), `E[r4]` live at `a`, of the value `v` and the cell `m`; the join row `R[r1]`
of upper bound `m` plus `d` (`Z`), its lower bound a constant; the source `R[r2]`, of scope ending at the arm, the same
base and stride, constant bounds around `[R[r1].lo, d + j)`. -/
def srcSub (T : Tabs) (x r1 c r2 r3 : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 => natSeq (fld x 369 1048576) fun d =>
  natSeq (lane T.E (3 * r3)) fun v => natSeq (lane T.E (3 * r3 + 1)) fun j =>
    Nat.blt r1 T.nR && Nat.blt r2 T.nR && Nat.blt r3 T.nE && Nat.blt j 4294967296 &&
    Nat.beq (Nat.div (lane T.E (3 * r3 + 2)) 1048576) c && live (lane T.E (3 * r3 + 2)) (Nat.div c 1048576) &&
    isE T r4 (Nat.div c 1048576) v && plus (lane T.E (3 * r4 + 1)) d (lane T.R (5 * r1 + 3)) &&
    Nat.beq (lane T.R (5 * r2)) (lane T.R (5 * r1)) && Nat.beq (lane T.R (5 * r2 + 1)) (lane T.R (5 * r1 + 1)) &&
    Nat.blt (lane T.R (5 * r1 + 2)) 4294967296 && Nat.ble (lane T.R (5 * r2 + 2)) (lane T.R (5 * r1 + 2)) &&
    Nat.blt (lane T.R (5 * r2 + 3)) 4294967296 && Nat.ble (d + j) (lane T.R (5 * r2 + 3)) &&
    Nat.beq (Nat.div (lane T.R (5 * r2 + 4)) 1048576) c

/-- `W` rows `r`, … `r + n - 1`: of scope ending `c`, row `r + i` of the cell `b` plus `S * i` (without carry). -/
def ptsGo (T : Tabs) (c b S r : ℕ) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && Nat.blt (r + i) T.nW &&
    plus b (S * i) (lane T.W (3 * (r + i))) && Nat.beq (Nat.div (lane T.W (3 * (r + i) + 1)) 1048576) c) n

/-- **A source by an arm's selector, of points** (kind 17, `lv = 1`, `hv = 2`): as `srcSub`, the join row's lower
bound `0`, the source `n` (`Vl`) consecutive `W` rows from `r2` of scope ending at the arm, the cells of the join
row's base and stride at the indices below `n`, `d + j ≤ n`. -/
def srcPts (T : Tabs) (x r1 c r2 r3 : ℕ) : Bool :=
  natSeq (fld x 149 1048576) fun r4 => natSeq (fld x 369 1048576) fun d => natSeq (fld x 389 4294967296) fun n =>
  natSeq (lane T.E (3 * r3)) fun v => natSeq (lane T.E (3 * r3 + 1)) fun j =>
    Nat.blt r1 T.nR && Nat.blt r3 T.nE && Nat.blt j 4294967296 &&
    Nat.beq (Nat.div (lane T.E (3 * r3 + 2)) 1048576) c && live (lane T.E (3 * r3 + 2)) (Nat.div c 1048576) &&
    isE T r4 (Nat.div c 1048576) v && plus (lane T.E (3 * r4 + 1)) d (lane T.R (5 * r1 + 3)) &&
    Nat.beq (lane T.R (5 * r1 + 2)) 0 &&
    Nat.ble (d + j) n && ptsGo T c (lane T.R (5 * r1)) (lane T.R (5 * r1 + 1)) r2 n

set_option linter.unusedVariables false in
/-- Kind 17. -/
def dSrc (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  kif (Nat.beq (fld x 297 16) 0)
    (Nat.blt r1 T.nW && Nat.blt r2 T.nW && Nat.beq (lane T.W (3 * r2)) (lane T.W (3 * r1)) &&
      Nat.beq (Nat.div (lane T.W (3 * r2 + 1)) 1048576) c)
    (kif (Nat.beq (fld x 301 16) 0)
      (Nat.blt r1 T.nR && Nat.blt r2 T.nR && Nat.beq (lane T.R (5 * r2)) (lane T.R (5 * r1)) &&
        Nat.beq (lane T.R (5 * r2 + 1)) (lane T.R (5 * r1 + 1)) &&
          Nat.beq (lane T.R (5 * r2 + 2)) (lane T.R (5 * r1 + 2)) &&
        Nat.beq (lane T.R (5 * r2 + 3)) (lane T.R (5 * r1 + 3)) &&
        Nat.beq (Nat.div (lane T.R (5 * r2 + 4)) 1048576) c)
      (kif (Nat.beq (fld x 301 16) 1) (srcSub T x r1 c r2 r3) (srcPts T x r1 c r2 r3)))

/-- **The path cannot be at `p`**: `E[r4]` live at `p`, of the value `v` and the constant cell `j` (`v` is `g^j`),
`E[r2]` live at `p`, of the value `v` and the cell `m`, `F[r3]` live at `p`, the order `(m, h)` unguarded, `h` a
constant at most `j`. -/
def deadOk (T : Tabs) (p r2 r3 r4 : ℕ) : Bool :=
  natSeq (lane T.E (3 * r4)) fun v => natSeq (lane T.E (3 * r4 + 1)) fun j =>
    isE T r4 p v && Nat.blt j 4294967296 && isE T r2 p v &&
      isF T 0 r3 p (lane T.E (3 * r2 + 1)) (lane T.F (4 * r3 + 1)) && Nat.ble (lane T.F (4 * r3 + 1)) j

set_option linter.unusedVariables false in
/-- Kind 18, `lv` 6 or 7: a dead arm's (`deadOk`, `r4` the selector's word's row); `lv = 7` a row `W[r1]`
(`hv = 0`) or `R[r1]` (`hv = 1`) of scope `X`. -/
def dDead (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  deadOk T p r2 r3 (fld x 149 1048576) &&
    (Nat.beq (fld x 297 16) 6 ||
      (Nat.beq (fld x 297 16) 7 && kif (Nat.beq (fld x 301 16) 0)
        (Nat.blt r1 T.nW && Nat.beq (lane T.W (3 * r1 + 1)) X)
        (Nat.beq (fld x 301 16) 1 && Nat.blt r1 T.nR && Nat.beq (lane T.R (5 * r1 + 4)) X)))

set_option linter.unusedVariables false in
/-- Kind 27 with `lv = 1`: `E[r1]`, `E[r2]` live, of the one value `Y`, cells `X` and `J`. -/
def dEmpty (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun Y =>
    isE T r1 p Y && isE T r2 p Y && Nat.beq (lane T.E (3 * r1 + 1)) X &&
      Nat.beq (lane T.E (3 * r2 + 1)) (fld x 169 18446744073709551616)

/-- Kinds 7 to 31: reads, rows defined, joins, marks the walk checks. -/
def defItem (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  natSeq (fld x 109 1048576) fun r2 => natSeq (fld x 129 1048576) fun r3 =>
  natSeq (fld x 233 18446744073709551616) fun X =>
  kif (Nat.beq k 7) (dLoad T x p r1 c r2 r3 X)
  (kif (Nat.beq k 8) (dMul T x p r1 c r2 r3 X)
  (kif (Nat.beq k 9) (dCopy T x p r1 c r2 r3 X)
  (kif (Nat.beq k 10) (dConst T x p r1 c r2 r3 X)
  (kif (Nat.beq k 11) (dFact T x p r1 c r2 r3 X)
  (kif (Nat.beq k 13) (dBase T x p r1 c r2 r3 X)
  (kif (Nat.beq k 14) (dDiv T x p r1 c r2 r3 X)
  (kif (Nat.beq k 15) (dHint T x p r1 c r2 r3 X)
  (kif (Nat.beq k 19) (dRun T x p r1 c r2 r3 X)
  (kif (Nat.beq k 20 || Nat.beq k 22) (dRet T x p r1 c r2 r3 X)
  (kif (Nat.beq k 21) (dRdef T x p r1 c r2 r3 X)
  (kif (Nat.beq k 23) (dFac T x p r1 c r2 r3 X)
  (kif (Nat.beq k 24) (dAdd T x p r1 c r2 r3 X)
  (kif (Nat.beq k 25) (dSum T x p r1 c r2 r3 X)
  (kif (Nat.beq k 16) (dJoin T x p r1 c r2 r3 X)
  (kif (Nat.beq k 12) (dPf T x p r1 c r2 r3 X)
  (kif (Nat.beq k 26) (dQcov T x p r1 c r2 r3 X)
  (kif (Nat.beq k 28) (kif (Nat.beq (fld x 301 16) 1) (dEqd T x p r1 c r2 r3 X) (dPfd T x p r1 c r2 r3 X))
  (kif (Nat.beq k 29) (dQd T x p r1 c r2 r3 X)
  (kif (Nat.beq k 30) (dPfr T x p r1 c r2 r3 X)
  (kif (Nat.beq k 31) (kif (Nat.beq (fld x 301 16) 3) (dApp T x p r1 c r2 r3 X) (dPrep T x p r1 c r2 r3 X))
  (kif (Nat.beq k 27) (!Nat.beq (fld x 297 16) 1 || dEmpty T x p r1 c r2 r3 X)
    (kif (Nat.beq k 18) (!Nat.ble 6 (fld x 297 16) || dDead T x p r1 c r2 r3 X)
      (Nat.beq k 17 && dSrc T x p r1 c r2 r3 X)))))))))))))))))))))))

/-- **One item**, against the tables. -/
def item (T : Tabs) (x : ℕ) : Bool :=
  natSeq (Nat.mod x 32) fun k => natSeq (fld x 5 1048576) fun p => natSeq (fld x 89 1048576) fun r1 =>
  natSeq (fld x 25 18446744073709551616) fun c =>
  kif (Nat.blt k 7) (witItem T x k p r1 c) (defItem T x k p r1 c)

/-- Every item of a chunk of the stream. -/
def items (T : Tabs) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => kif (item T x) r false) L

/-! ## Entry rows -/

/-- Signature slot `b` as a value number: a parameter (`b < m`), else ghost `b - m` (`GB + b - m`, `b < m + gh`). -/
def slotV (m b : ℕ) : ℕ := kif (Nat.blt b m) b (Nat.add GB (Nat.sub b m))

/-- The bases entries of `BE` from `j` are `l`'s, slots as values (`slotV`, below `m + gh`). -/
def basesIs (T : Tabs) (m gh : ℕ) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun be _ r j => Nat.blt be.1 (Nat.add m gh) && Nat.blt 0 be.2 && Nat.blt be.2 2048 &&
      Nat.beq (lane T.BE j) (Nat.add (Nat.mul (slotV m be.1) 2048) be.2) && r (j + 1)) l

/-- **`basesIs` reading `BE` by a cursor** `u` at lane `j` (`basesIsC_eq`): the entries in order, a shift each, one
descent of the table's tree per chunk, where `lane` descends it per entry. -/
def basesIsC (T : Tabs) (m gh : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun be _ r j u => Nat.blt be.1 (Nat.add m gh) && Nat.blt 0 be.2 && Nat.blt be.2 2048 &&
      Nat.beq (Nat.mod u 18446744073709551616) (Nat.add (Nat.mul (slotV m be.1) 2048) be.2) &&
      r (j + 1) (adv T.BE j u)) l

theorem basesIsC_eq (T : Tabs) (m gh : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (j : ℕ), basesIsC T m gh l j (cur T.BE j) = basesIs T m gh l j
  | [], _ => rfl
  | be :: l, j => by
    show (_ && Nat.beq (Nat.mod (cur T.BE j) 18446744073709551616) _ && basesIsC T m gh l (j + 1) (adv T.BE j _)) =
      (_ && Nat.beq (lane T.BE j) _ && basesIs T m gh l (j + 1))
    rw [adv_cur, basesIsC_eq T m gh l (j + 1), lane_cur]

/-- The cell `c` is the signature cell `cc` at the slots (`slotV`): its bases read by a cursor (`basesIsC`). -/
def cellIs (T : Tabs) (m gh c : ℕ) (cc : CCell) : Bool :=
  natSeq (lane T.B (Nat.div c 4294967296)) fun bi =>
    Nat.beq (Nat.mod c 4294967296) cc.off && Nat.blt cc.off 4294967296 &&
      Nat.beq (Nat.mod bi 256) cc.bases.length && basesIsC T m gh cc.bases (Nat.div bi 256) (cur T.BE (Nat.div bi 256))

/-- The cell `c` is the monomial `cc` over values (below `2^21`, each its own slot). -/
def cellV (T : Tabs) (c : ℕ) (cc : CCell) : Bool := cellIs T 2097152 0 c cc

/-- The cell `c` is the signature index `i` at the slots. -/
def idxIs (T : Tabs) (m gh c : ℕ) : CIdx → Bool
  | .num n => Nat.blt n 4294967296 && Nat.beq c n
  | .val v => cellIs T m gh c ⟨[(v, 1)], 0⟩
  | .mono cc => cellIs T m gh c cc

/-- **The preconditions' rows**: `P[k]` is `pre[k]` at the parameters, `nP` of them. -/
def preOk (T : Tabs) (m : ℕ) (pre : List CCell) : Bool :=
  Nat.beq T.nP pre.length &&
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun cc _ r k => cellIs T m 0 (lane T.P k) cc && r (k + 1)) pre 0

/-- **The entry runs' rows**: `R[k]` is `preR[k]` at the parameters and ghosts, live everywhere. -/
def preROk (T : Tabs) (m gh : ℕ) (preR : List CRun) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun q _ r k => cellIs T m gh (lane T.R (5 * k)) q.base && Nat.beq (lane T.R (5 * k + 1)) q.stride &&
      idxIs T m gh (lane T.R (5 * k + 2)) q.lo && idxIs T m gh (lane T.R (5 * k + 3)) q.hi &&
      Nat.beq (lane T.R (5 * k + 4)) FULL && r (k + 1)) preR 0

/-- `l` is the offsets `[0, k)`, from `i`. -/
def isRange (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun o _ r i => Nat.beq o i && r (i + 1)) l

/-- The offsets `[0, k)` as `k`, other lists as `2^20` (no item's field). -/
def rngOf (l : List ℕ) : ℕ := kif (isRange l 0) l.length 1048576

/-- The offsets `[0, k)` a guaranteed list gives, as `k`: its length if it is that range, else `0` (none). -/
def rngGot (l : List ℕ) : ℕ := kif (isRange l 0) l.length 0

/-- The range `[a, b)` a list is, as `(a, b)`, else `(0, 0)` (none). -/
def rngAB (l : List ℕ) : ℕ × ℕ :=
  match l with
  | a :: _ => kif (isRange l a) (a, a + l.length) (0, 0)
  | [] => (0, 0)

/-- A needed pointer run's offsets: `[0, k)` as `k` (`rngOf`), `[a, b)` with `0 < a` as `a * 2^20 + b`, both with
`b < 2^20`; another list as `2^52`, above every item's `Vl * 2^20 + Z`. -/
def qNeed (l : List ℕ) : ℕ :=
  kif (isRange l 0 && Nat.blt l.length 1048576) l.length
    (match l with
    | a :: _ => kif (isRange l a && Nat.blt (a + l.length) 1048576) (a * 1048576 + (a + l.length)) 4503599627370496
    | [] => 4503599627370496)

/-- **The entry pointer runs' offset ranges**: `QR[k]` is `prePR[k]`'s range (`rngAB`), `nQR` of them. -/
def preQROk (T : Tabs) (prePR : List (CRun × List ℕ)) : Bool :=
  Nat.beq T.nQR prePR.length &&
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ r k => Nat.beq (lane T.QR (2 * k)) (rngAB p.2).1 && Nat.beq (lane T.QR (2 * k + 1)) (rngAB p.2).2 &&
      r (k + 1)) prePR 0

/-- **The pointer facts' entry rows**: `PF[k]` is `preP[k]` at the parameters and ghosts, live everywhere. -/
def prePOk (T : Tabs) (m gh : ℕ) (preP : List (CCell × List ℕ)) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ r k => cellIs T m gh (lane T.PF (3 * k)) p.1 && Nat.beq (lane T.PF (3 * k + 1)) (rngGot p.2) &&
      Nat.beq (lane T.PF (3 * k + 2)) FULL && r (k + 1)) preP 0

/-- **The pointer runs' entry rows**: `Q[k]` is `prePR[k]` at the parameters and ghosts, live everywhere. -/
def preQOk (T : Tabs) (m gh : ℕ) (prePR : List (CRun × List ℕ)) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ r k => cellIs T m gh (lane T.Q (6 * k)) p.1.base && Nat.beq (lane T.Q (6 * k + 1)) p.1.stride &&
      idxIs T m gh (lane T.Q (6 * k + 2)) p.1.lo && idxIs T m gh (lane T.Q (6 * k + 3)) p.1.hi &&
      Nat.beq (lane T.Q (6 * k + 4)) (rngGot p.2) && Nat.beq (lane T.Q (6 * k + 5)) FULL && r (k + 1)) prePR 0

/-! ## The walk -/

/-- A block that returns: a `ret` at its top level (`endsRet`, by the recursor). -/
def endsRetR (ss : List Stmt) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun s _ r => match s with
    | .ret _ => true
    | _ => r) ss

/-- **A branch frame**: the branch at `t` on the value `x` (its number, if one), an `ite` or a `match`; the arms not
entered `rest` (`nx` of them before), the arm the walk is in (index `j`, start `a`, `NONE` before the first); the
branch's block `[pa, pe)`; the arms entered, latest first (start, end, falls through); an empty arm passed. -/
structure Fr where
  t : ℕ
  x : Option ℕ
  ite : Bool
  rest : List (List Stmt)
  nx : ℕ
  j : ℕ
  a : ℕ
  pa : ℕ
  pe : ℕ
  arms : List (ℕ × ℕ × Bool)
  emp : Bool

/-- **The frame entering its next nonempty arm**, from `a` to `e`: the empty arms before it passed. -/
def Fr.enter (f : Fr) (a e : ℕ) : Option Fr :=
  match f with
  | ⟨t, x, ite, rest, nx, _, _, pa, pe, arms, emp⟩ =>
    List.rec (motive := fun _ => ℕ → Bool → Option Fr) (fun _ _ => none)
      (fun arm rest r nx emp => List.rec (motive := fun _ => Option Fr) (r (nx + 1) true)
        (fun _ _ _ => some ⟨t, x, ite, rest, nx + 1, nx, a, pa, pe, (a, e, !endsRetR arm) :: arms, emp⟩) arm)
      rest nx emp

/-- The frames of the branches left (above the one at `t`), and the rest. -/
def popF (t : ℕ) (fs : List Fr) : List Fr × List Fr :=
  List.rec (motive := fun _ => List Fr × List Fr) ([], [])
    (fun f fs' r => kif (Nat.beq f.t t) ([], f :: fs') (f :: r.1, r.2)) fs

/-- The frame at `c.t` in its arm at `c.a`. -/
def advance (c : Local.Ctx) : List Fr → Option (List Fr)
  | [] => some []
  | f :: fs => kif (Nat.beq f.t c.t)
      (kif (Nat.beq f.a c.a) (some (f :: fs)) ((f.enter c.a c.e).map (· :: fs))) (some (f :: fs))

/-- **The branch conditions** of the frames. -/
def pathOf (fs : List Fr) : List CCond :=
  List.rec (motive := fun _ => List CCond) []
    (fun f _ r => match f.x with
      | some x => (kif f.ite (kif (Nat.beq f.j 0) (.zero x) (.nonzero x)) (.arm x f.j)) :: r
      | none => r) fs

/-- The frame of the branch at `t` among `fs`. -/
def frAt (t : ℕ) (fs : List Fr) : Option Fr :=
  List.rec (motive := fun _ => Option Fr) none (fun f _ r => kif (Nat.beq f.t t) (some f) r) fs

/-- Where the frame's arms end: its last arm's end. -/
def Fr.fe (f : Fr) : ℕ :=
  match f.arms with
  | [] => f.t + 1
  | (_, e, _) :: _ => e

/-- The arms left that fall through. -/
def ftArms (l : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × Bool) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × Bool)) [] (fun a l r => kif a.2.2 (a :: l) r) l

/-- What the walk reads; `lp` a loop helper's tail: its next counter's value and its end; `fas` the frame run cells
guaranteed at return; `root` the branch conditions holding from the root (`gArm`: a dispatch arm's), never a `zero`
condition (a zero arm's equation, `eqOne`, holds only inside its arm); `resT` and `fasT` the tries of `res` and `fas`
that `resAt` and `fasAt` read, built from them (`gOf`) or literals equal to them (`gOfL`). -/
structure G where
  T : Tabs
  pows : PowTree
  res : List CRes
  term : List (CIdx × CIdx)
  sigOf : FnId → HSig
  own : HSig
  m : ℕ
  ga : List (FnId × List ℕ × List CCell)
  lp : Option (ℕ × CIdx)
  reads : List (ℕ × List (ℕ × ℕ × Wit))
  fas : List (ℕ × ℕ)
  root : List CCond
  resT : Exec.Trie CRes
  resT_eq : resT = trieFrom res 0 .nil
  fasT : Exec.Trie (ℕ × ℕ)
  fasT_eq : fasT = trieFrom fas 0 .nil

/-- **The branch conditions at a position**: the root's, then the frames'. -/
def pathG (g : G) (fs : List Fr) : List CCond := g.root ++ pathOf fs

/-- **Residual `i`** of the walk's certificate, read from a trie (`G.resT`) because `nth` would walk the list at
every item. -/
def resAt (g : G) (i : ℕ) : Option CRes := Check.getF g.resT i

/-- **Frame run cell `i` guaranteed at return** (`fas[i]`), from a trie of them, as `resAt`. -/
def fasAt (g : G) (i : ℕ) : Option (ℕ × ℕ) := Check.getF g.fasT i

/-- The walk's state: the items left, the frames, the rows of `W`, `R`, `F`, `E`, `A`, `PF`, `Q`, `EQ` defined. -/
structure WS where
  I : List ℕ
  fr : List Fr
  nW : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ
  nA : ℕ
  nPF : ℕ
  nQ : ℕ
  nEQ : ℕ

/-- The counters at a position, its statement's items seen (`k`), and a conditional call's sum (`s`: `0`, or
`1 + a + b * 2^64` for the operands' cells `a`, `b`). An item defining a row sets its counter to the row it names plus
one, so the counters stay small terms. -/
structure Cn where
  nW : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ
  nA : ℕ
  nPF : ℕ
  nQ : ℕ
  nEQ : ℕ
  k : ℕ
  s : ℕ

/-! Updates destructure the counters and lists: a field built as a projection of the old structure would grow a chain
of projections, item after item, which the kernel reduces again at each read. -/

/-- The counter of `W` set. -/
def Cn.setW (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨_, nR, nF, nE, nA, p, q, u, k, s⟩ => ⟨v, nR, nF, nE, nA, p, q, u, k, s⟩

/-- The counter of `R` set. -/
def Cn.setR (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, _, nF, nE, nA, p, q, u, k, s⟩ => ⟨nW, v, nF, nE, nA, p, q, u, k, s⟩

/-- The counter of `F` set. -/
def Cn.setF (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, _, nE, nA, p, q, u, k, s⟩ => ⟨nW, nR, v, nE, nA, p, q, u, k, s⟩

/-- The counter of `E` set. -/
def Cn.setE (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, _, nA, p, q, u, k, s⟩ => ⟨nW, nR, nF, v, nA, p, q, u, k, s⟩

/-- The counter of `A` set. -/
def Cn.setA (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, nE, _, p, q, u, k, s⟩ => ⟨nW, nR, nF, nE, v, p, q, u, k, s⟩

/-- The counter of `PF` set. -/
def Cn.setPF (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, nE, nA, _, q, u, k, s⟩ => ⟨nW, nR, nF, nE, nA, v, q, u, k, s⟩

/-- The counter of `Q` set. -/
def Cn.setQ (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, nE, nA, p, _, u, k, s⟩ => ⟨nW, nR, nF, nE, nA, p, v, u, k, s⟩

/-- The counter of `EQ` set. -/
def Cn.setEQ (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, nE, nA, p, q, _, k, s⟩ => ⟨nW, nR, nF, nE, nA, p, q, v, k, s⟩

/-- The statement's items seen set. -/
def Cn.setK (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, nE, nA, p, q, u, _, s⟩ => ⟨nW, nR, nF, nE, nA, p, q, u, v, s⟩

/-- The conditional call's sum set. -/
def Cn.setS (cn : Cn) (v : ℕ) : Cn :=
  match cn with | ⟨nW, nR, nF, nE, nA, p, q, u, k, _⟩ => ⟨nW, nR, nF, nE, nA, p, q, u, k, v⟩

/-- What the next item must be: anything, a witness of the cell `c`, the sources of join row `r` (table `lv`) in
these arms, a run witness then `nx`, a guarantee run's row, the factors `(value, offset, exponent)` of a product from
`acc` to `fin` then `nx`, the witnesses of `n` cells from `c`, `S` apart, then `nx`, the pointer facts with the offsets
`[0, k)` of `n` cells from `c`, `S` apart, the witnesses of the cells `l` then `nx`, the cell `c` one of the pointer
run `Q[r]`'s (kinds 2, 3, 5, `hv = 1`) then `nx`, or the witnesses of the `n` runs `(c + d * i, S, lo, hi)` then `nx`.
-/
inductive Ex where
  | none
  | wit (c : ℕ)
  | src (r lv : ℕ) (arms : List (ℕ × ℕ × Bool))
  | witR (c S lo hi : ℕ) (nx : Ex)
  | rdef (c S lo hi : ℕ)
  | fac (l : List (ℕ × ℕ × ℕ)) (acc fin : ℕ) (nx : Ex)
  | witQ (c S lo hi k : ℕ)
  | qdef (c S lo hi k : ℕ)
  | pts (c S n : ℕ) (nx : Ex)
  | ptsP (c S n k : ℕ)
  | cells (l : List CCell) (nx : Ex)
  | mem (c r : ℕ) (nx : Ex)
  | runs (c S lo hi d n : ℕ) (nx : Ex)

/-- Nothing expected. -/
def Ex.isNone : Ex → Bool
  | .none => true
  | _ => false

/-- `Ex.isNone` by the constructor's index, which the kernel reads without a match (`Ex.noneB_eq`). -/
def Ex.noneB (ex : Ex) : Bool := Nat.beq ex.ctorIdx 0

theorem Ex.noneB_eq (ex : Ex) : ex.noneB = ex.isNone := by cases ex <;> rfl

/-- **A run of constant bounds `[lo, hi)` met point by point** (kind 27), its base cell `c` and stride `S`: the
witnesses of its cells next, the first `c + S * lo` (without carry), then `nx`. -/
def ptsEx (c S lo hi : ℕ) (nx : Ex) : Option Ex :=
  kif (Nat.ble hi lo) (some nx)
    (natSeq (Nat.mul S lo) fun k =>
      kif (plus c k (Nat.add c k)) (some (.pts (Nat.add c k) S (Nat.sub hi lo) nx)) none)

/-- After the witness of the cell `c`, one of `n` cells `S` apart: the next, `c + S` (without carry), or `nx`. -/
def ptsNext (c S n : ℕ) (nx : Ex) : Option Ex :=
  kif (Nat.beq n 1) (some nx) (kif (plus c S (Nat.add c S)) (some (.pts (Nat.add c S) S (Nat.sub n 1) nx)) none)

/-- **A pointer run of constant bounds `[lo, hi)` met cell by cell** (kind 27), its base cell `c` and stride `S`: the
pointer fact with the offsets `[0, kk)` of each cell next (kind 12), the first `c + S * lo` (without carry). -/
def ptsPEx (c S lo hi kk : ℕ) : Option Ex :=
  kif (Nat.ble hi lo) (some .none)
    (natSeq (Nat.mul S lo) fun k =>
      kif (plus c k (Nat.add c k)) (some (.ptsP (Nat.add c k) S (Nat.sub hi lo) kk)) none)

/-- After the pointer fact of the cell `c`, one of `n` cells `S` apart: the next, `c + S` (without carry), or
nothing. -/
def ptsPNext (c S n kk : ℕ) : Option Ex :=
  kif (Nat.beq n 1) (some .none) (kif (plus c S (Nat.add c S)) (some (.ptsP (Nat.add c S) S (Nat.sub n 1) kk)) none)

/-- After a pointer fact needed (kind 12), then `nx`: by a pointer fact row, nothing more (`hv = 0`); by a pointer
run, the cell's membership (`hv = 1`); by the word stored at the cell, the run `[0, Z)` past its cell `J` (`hv = 2`). -/
def pfuEx (x : ℕ) (nx : Ex) : Ex :=
  kif (Nat.beq (fld x 301 16) 1) (.mem (fld x 25 18446744073709551616) (fld x 149 1048576) nx)
    (kif (Nat.beq (fld x 301 16) 2) (.witR (fld x 169 18446744073709551616) 1 0 (fld x 369 1048576) nx) nx)

/-- After a join row or a source: the sources left, or none. -/
def srcEx (r lv : ℕ) (arms : List (ℕ × ℕ × Bool)) : Ex :=
  match ftArms arms with
  | [] => .none
  | l => .src r lv l

/-- An index as a side (`sideR`) of cell `f`: the constant `v` (`r = NONE`), a value `v` (its row `r`), or a
monomial (`r = MONO`, `f` its cell). -/
def idxOk (T : Tabs) (r v f : ℕ) : CIdx → Bool
  | .num n => Nat.beq r 1048575 && Nat.beq v n
  | .val w => !Nat.beq r 1048575 && !Nat.beq r 1048574 && Nat.beq v w
  | .mono cc => Nat.beq r 1048574 && cellV T f cc

/-- A value's number is `k`. -/
def vIs (v : V) (k : ℕ) : Bool :=
  match vnum v with
  | some n => Nat.beq n k
  | none => false

/-- Three value numbers below `2^21`, packed as `c`. -/
def pk3V (d a b : V) (c : ℕ) : Bool :=
  match vnum d, vnum a, vnum b with
  | some d, some a, some b => Nat.blt d 2097152 && Nat.blt a 2097152 && Nat.blt b 2097152 && Nat.beq c (pk3 d a b)
  | _, _, _ => false

/-- Two value numbers below `2^21`, packed as `c`. -/
def pk2V (d s : V) (c : ℕ) : Bool :=
  match vnum d, vnum s with
  | some d, some s => Nat.blt d 2097152 && Nat.blt s 2097152 && Nat.beq c (pk2 d s)
  | _, _ => false

/-- The scope of a row defined at `q` in the block `c`. -/
def defSc (q : ℕ) (c : Local.Ctx) : ℕ := (q + 1) + c.e * 1048576 + c.a * 1099511627776

/-- The scope of a fact defined at `q` in the block `c`. -/
def factSc (q : ℕ) (c : Local.Ctx) : ℕ := q + c.e * 1048576 + c.a * 1099511627776

/-- A call's precondition slot `b` (an argument) as a value number and an offset. -/
def argSlot (args : List V) (b : ℕ) : Option (ℕ × ℕ) :=
  match nth args b with
  | some v => (vnum v).map fun n => (n, 0)
  | none => none

/-- A call's precondition slot `b`: an argument, else its ghost `b - args.length`, named by a monomial `ga` lists of
one value, no word at a cell (`[DB, GB)`), to the first power, shifted. -/
def gSlot (args : List V) (ga : List CCell) (b : ℕ) : Option (ℕ × ℕ) :=
  match nth args b with
  | some v => (vnum v).map fun n => (n, 0)
  | none => match nth ga (b - args.length) with
    | some ⟨[(v, 1)], o⟩ => kif (Nat.blt v DB || Nat.ble GB v) (some (v, o)) none
    | _ => none

/-- A call's guarantee slot `b`: an argument, or returned word `j`, through its callee's `retM` when it lists `j` (one
argument, exponent 1, shifted), else itself. -/
def callSlot (args rets : List V) (retM : List (ℕ × CCell)) (b : ℕ) : Option (ℕ × ℕ) :=
  match nth args b with
  | some v => (vnum v).map fun n => (n, 0)
  | none => match retM.find? fun p => Nat.beq p.1 (b - args.length) with
    | some (_, cc) => match cc.bases with
      | [(a, 1)] => (argSlot args a).map fun p => (p.1, p.2 + cc.off)
      | _ => none
    | none => (nth rets (b - args.length)).bind fun v => (vnum v).map fun n => (n, 0)

/-- A return's slot `b`: parameter `b` (`b < m`), else returned word `b - m`. -/
def retSlot (m : ℕ) (vs : List V) (b : ℕ) : Option (ℕ × ℕ) :=
  kif (Nat.blt b m) (some (b, 0)) ((nth vs (b - m)).bind fun v => (vnum v).map fun n => (n, 0))

/-- A loop's exit slot `b`: the next counter `ip` for the end (slot `1`), else parameter `b`. -/
def exitSlot (m ip b : ℕ) : Option (ℕ × ℕ) :=
  kif (Nat.beq b 1) (some (ip, 0)) (kif (Nat.blt b m) (some (b, 0)) none)

/-- **A signature cell at a site**, the item's fields: a constant (`lv = 1`, offset `off`), or one slot to the first
power (`lv = 0`, the slot's value `v`, the offset plus the slot's). -/
def sigCell (sl : ℕ → Option (ℕ × ℕ)) (cc : CCell) (lv v off : ℕ) : Bool :=
  match cc.bases with
  | [] => Nat.beq lv 1 && Nat.beq off cc.off
  | [(b, 1)] => Nat.beq lv 0 && match sl b with
    | some (w, o) => Nat.beq v w && Nat.beq off (cc.off + o)
    | none => false
  | _ => false

/-- **`sigCell` by the recursors** (`sigCellK_eq`), what `sigCellX` evaluates: one dispatch per constructor, where
`sigCell`'s `match` unfolds its matcher and a case per pattern. -/
def sigCellK (sl : ℕ → Option (ℕ × ℕ)) (cc : CCell) (lv v off : ℕ) : Bool :=
  CCell.rec (motive := fun _ => Bool) (fun bs o =>
    List.rec (motive := fun _ => Bool) (Nat.beq lv 1 && Nat.beq off o)
      (fun be t _ => List.rec (motive := fun _ => Bool)
        (Prod.rec (motive := fun _ => Bool) (fun b e => kif (Nat.beq e 1) (kif (Nat.beq lv 0)
          (Option.rec (motive := fun _ => Bool) false
            (fun wo => Prod.rec (motive := fun _ => Bool) (fun w so => Nat.beq v w && Nat.beq off (Nat.add o so)) wo)
            (sl b)) false) false) be)
        (fun _ _ _ => false) t) bs) cc

/-- The kernel's `sigCellK` is `sigCell`. -/
theorem sigCellK_eq : sigCellK = sigCell := by
  funext sl cc lv v off
  obtain ⟨bs, o⟩ := cc
  rcases bs with _ | ⟨⟨b, e⟩, _ | ⟨be, t⟩⟩
  · rfl
  · rcases e with _ | _ | e
    · rfl
    · show sigCellK sl ⟨[(b, 1)], o⟩ lv v off = sigCell sl ⟨[(b, 1)], o⟩ lv v off
      cases h : sl b with
      | none => simp [sigCellK, sigCell, h]; cases Nat.beq lv 0 <;> rfl
      | some wo => obtain ⟨w, so⟩ := wo; simp [sigCellK, sigCell, h]; cases Nat.beq lv 0 <;> rfl
    · rfl
  · rcases e with _ | _ | e <;> rfl

/-- A signature cell's factors at a site: per base, its slot's value and offset, and its exponent. -/
def facsOf (sl : ℕ → Option (ℕ × ℕ)) (l : List (ℕ × ℕ)) : Option (List (ℕ × ℕ × ℕ)) :=
  List.rec (motive := fun _ => Option (List (ℕ × ℕ × ℕ))) (some [])
    (fun be _ r => match sl be.1, r with
      | some (v, o), some t => some ((v, o, be.2) :: t)
      | _, _ => none) l

/-- **A signature cell at a site, then `nx`**: `sigCell` (`lv` 0, 1), or (`lv = 2`) the cell `c` a product, its
factors (kind 23) next, from the constant `cc.off`. -/
def sigCellX (sl : ℕ → Option (ℕ × ℕ)) (cc : CCell) (lv v off c : ℕ) (nx : Ex) : Option Ex :=
  kif (Nat.beq lv 2)
    (kif (Nat.blt cc.off 4294967296)
      (match facsOf sl cc.bases with
      | some (f :: l) => some (.fac (f :: l) cc.off c nx)
      | _ => none) none)
    (kif (sigCellK sl cc lv v off) (some nx) none)

/-- A signature index at a site: the constant `v` (row `NONE`), or a slot's value `v` (to the first power, shifted:
`o` the offset). -/
def sigIdx (sl : ℕ → Option (ℕ × ℕ)) (i : CIdx) (r v o : ℕ) : Bool :=
  match i with
  | .num n => Nat.beq r 1048575 && Nat.beq v n
  | .val b => !Nat.beq r 1048575 && match sl b with
    | some (w, so) => Nat.beq v w && Nat.beq o so
    | none => false
  | .mono cc => !Nat.beq r 1048575 && match cc.bases with
    | [(b, 1)] => match sl b with
      | some (w, so) => Nat.beq v w && Nat.beq o (cc.off + so)
      | none => false
    | _ => false

/-- **`sigIdx` by the recursors** (`sigIdxK_eq`), what `sigRun` evaluates; a monomial's case is `sigCellK`'s of a slot
to the first power. -/
def sigIdxK (sl : ℕ → Option (ℕ × ℕ)) (i : CIdx) (r v o : ℕ) : Bool :=
  CIdx.rec (motive := fun _ => Bool) (fun n => kif (Nat.beq r 1048575) (Nat.beq v n) false)
    (fun b => kif (Nat.beq r 1048575) false (Option.rec (motive := fun _ => Bool) false
      (fun wo => Prod.rec (motive := fun _ => Bool) (fun w so => Nat.beq v w && Nat.beq o so) wo) (sl b)))
    (fun cc => kif (Nat.beq r 1048575) false (sigCellK sl cc 0 v o)) i

/-- The kernel's `sigIdxK` is `sigIdx`. -/
theorem sigIdxK_eq : sigIdxK = sigIdx := by
  funext sl i r v o
  cases i with
  | num n => cases Nat.beq r 1048575 <;> rfl
  | val b =>
    cases h1 : Nat.beq r 1048575 <;> cases h2 : sl b <;> simp [sigIdxK, sigIdx, h1, h2]
  | mono cc =>
    obtain ⟨bs, off⟩ := cc
    unfold sigIdxK sigIdx
    rcases bs with _ | ⟨⟨b, e⟩, _ | ⟨be, t⟩⟩
    · cases Nat.beq r 1048575 <;> rfl
    · rcases e with _ | _ | e
      · cases Nat.beq r 1048575 <;> rfl
      · show sigIdxK sl (.mono ⟨[(b, 1)], off⟩) r v o = sigIdx sl (.mono ⟨[(b, 1)], off⟩) r v o
        cases h : sl b with
        | none => cases h1 : Nat.beq r 1048575 <;> simp [sigIdxK, sigIdx, sigCellK, h, h1]
        | some wo => obtain ⟨w, so⟩ := wo; cases h1 : Nat.beq r 1048575 <;> simp [sigIdxK, sigIdx, sigCellK, h, h1]
      · cases Nat.beq r 1048575 <;> rfl
    · rcases e with _ | _ | e <;> cases Nat.beq r 1048575 <;> rfl

/-- **A signature run at a site**, kind 19's fields, then `nx`: the bounds a slot or a constant, the base one slot
(`hv` even) or a product (`hv` odd, its factors next). -/
def sigRun (sl : ℕ → Option (ℕ × ℕ)) (q : CRun) (x : ℕ) (nx : Ex) : Option Ex :=
  kif (sigIdxK sl q.lo (fld x 109 1048576) (Nat.mod (Nat.div (fld x 305 18446744073709551616) 2097152) 2097152)
        (fld x 389 4294967296) &&
      sigIdxK sl q.hi (fld x 129 1048576)
        (Nat.div (fld x 305 18446744073709551616) 4398046511104) (fld x 421 4294967296))
    (sigCellX sl q.base (kif (Nat.beq (Nat.mod (fld x 301 16) 2) 1) 2 0)
      (Nat.mod (fld x 305 18446744073709551616) 2097152) (fld x 149 1048576) (fld x 25 18446744073709551616) nx) none

/-- **A statement's signature lists left**: the points and runs it needs, in order (`pa`, `ra`); the guarantee points,
runs and returned words' monomials it may define, by increasing index (`pb` from index `ib`, `rb` from `jb`, `mb` from
`kb`), or, at a return, the monomials and the guarantees over values it needs, in order (`mb`, `pb`, `rb`). -/
structure Cur where
  pa : List CCell
  ra : List CRun
  pb : List CCell
  ib : ℕ
  rb : List CRun
  jb : ℕ
  mb : List (ℕ × CCell)
  kb : ℕ
  pp : List (CCell × List ℕ)
  qa : List (CRun × List ℕ)
  fb : List (CCell × List ℕ)
  jf : ℕ
  qb : List (CRun × List ℕ)
  jq : ℕ

/-- No list. -/
def Cur.e : Cur := ⟨[], [], [], 0, [], 0, [], 0, [], [], [], 0, [], 0⟩

/-- The points needed left. -/
def Cur.setPa (cu : Cur) (pa : List CCell) : Cur :=
  match cu with
  | ⟨_, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The runs needed left. -/
def Cur.setRa (cu : Cur) (ra : List CRun) : Cur :=
  match cu with
  | ⟨pa, _, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The guarantee points offered left, from index `ib`. -/
def Cur.setPb (cu : Cur) (pb : List CCell) (ib : ℕ) : Cur :=
  match cu with
  | ⟨pa, ra, _, _, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The guarantee runs offered left, from index `jb`. -/
def Cur.setRb (cu : Cur) (rb : List CRun) (jb : ℕ) : Cur :=
  match cu with
  | ⟨pa, ra, pb, ib, _, _, mb, kb, pp, qa, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The returned words' monomials offered left, from index `kb`. -/
def Cur.setMb (cu : Cur) (mb : List (ℕ × CCell)) (kb : ℕ) : Cur :=
  match cu with
  | ⟨pa, ra, pb, ib, rb, jb, _, _, pp, qa, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The pointer facts needed left. -/
def Cur.setPp (cu : Cur) (pp : List (CCell × List ℕ)) : Cur :=
  match cu with
  | ⟨pa, ra, pb, ib, rb, jb, mb, kb, _, qa, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The pointer runs needed left. -/
def Cur.setQa (cu : Cur) (qa : List (CRun × List ℕ)) : Cur :=
  match cu with
  | ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, _, fb, jf, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The guarantee pointer facts offered left, from index `jf`. -/
def Cur.setFb (cu : Cur) (fb : List (CCell × List ℕ)) (jf : ℕ) : Cur :=
  match cu with
  | ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, _, _, qb, jq⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- The guarantee pointer runs offered left, from index `jq`. -/
def Cur.setQb (cu : Cur) (qb : List (CRun × List ℕ)) (jq : ℕ) : Cur :=
  match cu with
  | ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, _, _⟩ =>
    ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩

/-- Entry `Z` of `l`, whose head is entry `i` (`i ≤ Z`), and the entries after it. -/
def skipTo {α : Type} (l : List α) (i Z : ℕ) : Option (α × List α) :=
  kif (Nat.ble i Z)
    (Nat.rec (motive := fun _ => List α → Option (α × List α))
      (fun l => match l with
        | a :: t => some (a, t)
        | [] => none)
      (fun _ r l => match l with
        | _ :: t => r t
        | [] => none) (Z - i) l) none

/-- What an item leaves: the counters, the lists, what the next item must be. -/
abbrev Out := Option (Cn × Cur × Ex)

/-- The needed lists used up. -/
def Cur.done (cu : Cur) : Bool := cu.pa.isEmpty && cu.ra.isEmpty && cu.pp.isEmpty && cu.qa.isEmpty

/-- **A needed point or run's items**: the next point of `pa` (kind 7, a witness after it), else the next run of `ra`
(kind 19, a run witness after it), at the slots `sl`; or, at a dead arm (kind 18, `lv = 6`, `dDead`), none left. -/
def preItem (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 18 && Nat.beq (fld x 297 16) 6) (some (cn, (((cu.setPa []).setRa []).setPp []).setQa [], .none)) <|
  match cu.pa with
  | s :: pa => kif (Nat.beq k 7 && Nat.beq (fld x 169 18446744073709551616) 1 && Nat.beq (fld x 149 1048576) 1048575)
      ((sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (.wit (fld x 25 18446744073709551616))).map
        fun e => (cn, cu.setPa pa, e)) none
  | [] => match cu.ra with
    | s :: ra => kif (Nat.beq k 19 && Nat.beq (fld x 297 16) 0)
        ((sigRun sl s x (.witR (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
          (fld x 233 18446744073709551616) .none)).map fun e => (cn, cu.setRa ra, e))
        none
    | [] => match cu.pp with
      | (s, offs) :: pp => kif (Nat.beq k 12 && Nat.beq (fld x 369 1048576) (rngOf offs))
          ((sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
            (pfuEx x .none)).map
            fun e => (cn, cu.setPp pp, e)) none
      | [] => match cu.qa with
        | (s, offs) :: qa => kif (Nat.beq k 19 && Nat.beq (fld x 297 16) 2)
            ((sigRun sl s x (.witQ (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
              (fld x 233 18446744073709551616) (qNeed offs))).map fun e => (cn, cu.setQa qa, e)) none
        | [] => none

/-- **A dead arm's row** (kind 18, `lv = 7`, `dDead`): the next row of `W` (`hv = 0`) or `R` (`hv = 1`), of scope
`defSc`. -/
def deadItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (Nat.beq (fld x 233 18446744073709551616) (defSc q c))
    (kif (Nat.beq (fld x 301 16) 0 && Nat.beq (fld x 89 1048576) cn.nW)
      (some (cn.setW (fld x 89 1048576 + 1), cu, .none))
      (kif (Nat.beq (fld x 301 16) 1 && Nat.beq (fld x 89 1048576) cn.nR)
        (some (cn.setR (fld x 89 1048576 + 1), cu, .none)) none)) none

/-- **A run witnessed at a call** (kind 21, `hv = 1`, `dRdef`): `R[r1] = (c, r3, J, X)`, the next `R` row, of scope
`defSc`, its witness next, at the call's position. -/
def drunItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (Nat.beq (fld x 301 16) 1 && Nat.beq (fld x 89 1048576) cn.nR &&
      Nat.beq (fld x 305 18446744073709551616) (defSc q c))
    (some (cn.setR (fld x 89 1048576 + 1), cu, .witR (fld x 25 18446744073709551616) (fld x 129 1048576)
      (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) .none)) none

/-- **A call's items**: a dead arm's (kind 18, `deadItem`), a run witnessed there (kind 21, `drunItem`); its
preconditions (`preItem`) in order; then any returned word's monomial (kind 20, the next `E`
row), guarantee point (kind 7, `J = 0`, the next `W` row) or guarantee run (kind 19, `lv = 1`, then its `R` row, kind
21), each by its index `Z`, increasing, and any equation `retEq[Z]` with a constant right side (kind 28, `hv = 1`, the
next `EQ` row). -/
def callItem (q : ℕ) (c : Local.Ctx) (args rets : List V) (retM : List (ℕ × CCell)) (retEq : List (CCell × CCell))
    (ga : List CCell) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 18 && Nat.beq (fld x 297 16) 7) (deadItem q c cn cu x) <|
  kif (Nat.beq k 21) (drunItem q c cn cu x) <|
  kif cu.done
    (kif (Nat.beq k 7)
      (match skipTo cu.pb cu.ib (fld x 369 1048576) with
      | some (s, pb) =>
        kif (Nat.beq (fld x 169 18446744073709551616) 0 && Nat.beq (fld x 149 1048576) cn.nW &&
            Nat.beq (fld x 305 18446744073709551616) 0 &&
            Nat.beq (fld x 233 18446744073709551616) (defSc q c))
          ((sigCellX (callSlot args rets retM) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map
            fun e => (cn.setW (fld x 149 1048576 + 1), cu.setPb pb (fld x 369 1048576 + 1), e)) none
      | none => none)
    (kif (Nat.beq k 19)
      (kif (Nat.beq (fld x 297 16) 1)
        (match skipTo cu.rb cu.jb (fld x 369 1048576) with
        | some (s, rb) =>
          (sigRun (callSlot args rets retM) s x (.rdef (fld x 25 18446744073709551616) s.stride
            (fld x 169 18446744073709551616) (fld x 233 18446744073709551616))).map
            fun e => (cn, cu.setRb rb (fld x 369 1048576 + 1), e)
        | none => none)
        (match skipTo cu.qb cu.jq (fld x 369 1048576) with
        | some ((s, offs), qb) => kif (Nat.beq (fld x 297 16) 3)
          ((sigRun (callSlot args rets retM) s x (.qdef (fld x 25 18446744073709551616) s.stride
            (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) (rngGot offs))).map
            fun e => (cn, cu.setQb qb (fld x 369 1048576 + 1), e)) none
        | none => none))
    (kif (Nat.beq k 28 && Nat.beq (fld x 301 16) 1)
      (match nth retEq (fld x 369 1048576) with
      | some (a, b) =>
        kif (b.bases.isEmpty && Nat.beq (fld x 169 18446744073709551616) b.off &&
            Nat.beq (fld x 149 1048576) cn.nEQ && Nat.beq (fld x 233 18446744073709551616) (defSc q c))
          ((sigCellX (callSlot args rets retM) a (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map
            fun e => (cn.setEQ (fld x 149 1048576 + 1), cu, e)) none
      | none => none)
    (kif (Nat.beq k 28)
      (match skipTo cu.fb cu.jf (fld x 369 1048576) with
      | some ((s, offs), fb) =>
        kif (Nat.beq (fld x 169 18446744073709551616) (rngGot offs) && Nat.beq (fld x 149 1048576) cn.nPF &&
            Nat.beq (fld x 233 18446744073709551616) (defSc q c))
          ((sigCellX (callSlot args rets retM) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map
            fun e => (cn.setPF (fld x 149 1048576 + 1), cu.setFb fb (fld x 369 1048576 + 1), e)) none
      | none => none)
    (kif (Nat.beq k 20)
      (match skipTo cu.mb cu.kb (fld x 369 1048576) with
      | some ((j, s), mb) => match nth rets j with
        | some v => kif (Nat.beq (fld x 89 1048576) cn.nE && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
              vIs v (fld x 169 18446744073709551616))
            ((sigCellX (argSlot args) s (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
              (fld x 25 18446744073709551616) .none).map
              fun e => (cn.setE (fld x 89 1048576 + 1), cu.setMb mb (fld x 369 1048576 + 1), e)) none
        | none => none
      | none => none) none)))))
    (preItem (gSlot args ga) cn cu x k)

/-- **A conditional call's items**: its preconditions (`preItem`) in order; then the guard's sum (kind 25: an `A` row
of the guard, the operands' cells `J`, `X`) and guarantee runs and pointer runs with those bounds, either way (kind 19,
`lv` 1 or 3, by increasing index `Z`, then its `R` row, kind 21, or `Q` row, kind 29): where the call is not entered,
the guard is `0`, the bounds one word. -/
def callIfItem (cv : V) (args : List V) (ga : List CCell) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif cu.done
    (kif (Nat.beq k 25)
      (kif (Nat.beq cn.s 0 && vIs cv (Nat.mod (fld x 25 18446744073709551616) 2097152))
        (some (cn.setS (1 + fld x 169 18446744073709551616 + fld x 233 18446744073709551616 * 18446744073709551616), cu,
          .none)) none)
    (kif (Nat.beq k 19 && !Nat.beq cn.s 0 &&
        (Nat.beq cn.s (1 + fld x 169 18446744073709551616 + fld x 233 18446744073709551616 * 18446744073709551616) ||
          Nat.beq cn.s (1 + fld x 233 18446744073709551616 + fld x 169 18446744073709551616 * 18446744073709551616)))
      (kif (Nat.beq (fld x 297 16) 1)
        (match skipTo cu.rb cu.jb (fld x 369 1048576) with
        | some (s, rb) => (sigRun (argSlot args) s x (.rdef (fld x 25 18446744073709551616) s.stride
              (fld x 169 18446744073709551616) (fld x 233 18446744073709551616))).map
            fun e => (cn, cu.setRb rb (fld x 369 1048576 + 1), e)
        | none => none)
        (match skipTo cu.qb cu.jq (fld x 369 1048576) with
        | some ((s, offs), qb) => kif (Nat.beq (fld x 297 16) 3)
          ((sigRun (argSlot args) s x (.qdef (fld x 25 18446744073709551616) s.stride
            (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) (rngGot offs))).map
            fun e => (cn, cu.setQb qb (fld x 369 1048576 + 1), e)) none
        | none => none)) none))
    (preItem (gSlot args ga) cn cu x k)

/-- A guarantee over values' slot `b`: the value `nv[b]`. -/
def nvSlot (nv : List ℕ) (b : ℕ) : Option (ℕ × ℕ) := (nth nv b).map fun n => (n, 0)

/-- **A frame run cell guaranteed at return** (kind 7, `J = 0`): `fas[Z] = (kp, i)`, the cell `V.n kp · g^i` (`lv = 0`,
the value `kp`, the offset `i`), no word, the next `W` row, live at the return (`factSc`). -/
def fasItem (g : G) (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  match fasAt g (fld x 369 1048576) with
  | some (kp, i) =>
    kif (Nat.beq (fld x 297 16) 0 && Nat.beq (fld x 109 1048576) kp && Nat.beq (fld x 129 1048576) i &&
        Nat.beq (fld x 149 1048576) cn.nW && Nat.beq (fld x 233 18446744073709551616) (factSc q c) &&
        Nat.beq (fld x 305 18446744073709551616) 0)
      (some (cn.setW (fld x 149 1048576 + 1), cu, .none)) none
  | none => none

/-- **A return's own equation** `retEq[k] = (a, b)`, `b` a constant (kind 22, `hv = 1`): `a` at the slots is the cell
of a live row of the value whose other live row is the constant `b` (`dRet`). -/
def eqItem (g : G) (vs : List V) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  match nth g.own.retEq cn.k with
  | some (a, b) => kif (Nat.beq k 22 && Nat.beq (fld x 301 16) 1 && b.bases.isEmpty &&
        Nat.beq (fld x 233 18446744073709551616) b.off)
      ((sigCellX (retSlot g.m vs) a (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none).map fun e => (cn.setK (cn.k + 1), cu, e)) none
  | none => none

/-- **A return's items**: the frame run cells guaranteed at return it uses (`fasItem`), anywhere; then, in order, each
own guarantee point (kind 7, a witness after it), run (kind 19, a run witness after it), pointer fact and pointer run
(`preItem`); each returned word's monomial (kind 22: the returned value's live row is `retM`'s cell at the
parameters); each guarantee over values, points (`pb`) then runs (`rb`), at `nvSlot`; each own equation (`eqItem`). -/
def retItem (g : G) (q : ℕ) (c : Local.Ctx) (vs : List V) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 7 && Nat.beq (fld x 169 18446744073709551616) 0) (fasItem g q c cn cu x)
  (kif cu.done
    (match cu.mb with
    | (j, s) :: mb => match nth vs j with
      | some v => kif (Nat.beq k 22 && vIs v (fld x 169 18446744073709551616))
          ((sigCellX (retSlot g.m []) s (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map fun e => (cn, cu.setMb mb 0, e))
          none
      | none => none
    | [] => match cu.pb with
      | s :: pb => kif (Nat.beq k 7 && Nat.beq (fld x 169 18446744073709551616) 1 &&
          Nat.beq (fld x 149 1048576) 1048575)
          ((sigCellX (nvSlot g.own.nv) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616))).map
            fun e => (cn, cu.setPb pb 0, e)) none
      | [] => match cu.rb with
        | s :: rb => kif (Nat.beq k 19 && Nat.beq (fld x 297 16) 0)
            ((sigRun (nvSlot g.own.nv) s x (.witR (fld x 25 18446744073709551616) s.stride
              (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) .none)).map
              fun e => (cn, cu.setRb rb 0, e)) none
        | [] => eqItem g vs cn cu x k)
    (preItem (retSlot g.m vs) cn cu x k))

/-- **A loop helper's `ret []` after its tail call**, the next counter `ip`, the end `ei`: each own guarantee point
(kind 7, a witness after it) at the parameters (`hv = 0`) or, the end being parameter `1` and the cell not over the
counter, at the exit slots (`hv = 1`, `exitSlot`); each run (kind 19, a run witness after it) likewise (`hv / 2`), or,
`[counter, end)` over a base not over the counter, accumulated: its point at the counter (kind 7, a witness after it),
the rest from the tail call; then each own guarantee pointer fact (kind 12, at the parameters, `lv / 4 = 0`, or the exit
slots, `lv / 4 = 1`) and pointer run (kind 19, `lv = 2`, slots by `hv / 2`, or accumulated: the pointer fact at the
counter, kind 12). -/
def loopRetItem (m ip : ℕ) (ei : CIdx) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  bseq (Nat.beq k 7 && Nat.beq (fld x 169 18446744073709551616) 1 && Nat.beq (fld x 149 1048576) 1048575) fun pt =>
  match cu.pa with
  | s :: pa => kif (pt && (Nat.beq (fld x 301 16) 0 ||
      (Nat.beq (fld x 301 16) 1 && CIdx.beq ei (.val 1) && noSlot0 s)))
      ((sigCellX (kif (Nat.beq (fld x 301 16) 0) (retSlot m []) (exitSlot m ip)) s (fld x 297 16) (fld x 109 1048576)
        (fld x 129 1048576) (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616))).map
        fun e => (cn, cu.setPa pa, e)) none
  | [] => match cu.ra with
    | s :: ra => kif (Nat.beq k 19)
        (kif (Nat.beq (fld x 297 16) 0 && (Nat.beq (Nat.div (fld x 301 16) 2) 0 ||
            (Nat.beq (Nat.div (fld x 301 16) 2) 1 && CIdx.beq ei (.val 1) && noSlot0R s)))
          ((sigRun (kif (Nat.beq (Nat.div (fld x 301 16) 2) 0) (retSlot m []) (exitSlot m ip)) s x
            (.witR (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
              (fld x 233 18446744073709551616) .none)).map
            fun e => (cn, cu.setRa ra, e)) none)
        (kif (pt && Nat.beq (fld x 301 16) 0 && CIdx.beq s.lo (.val 0) && CIdx.beq s.hi ei && noSlot0 s.base)
          ((sigCellX (retSlot m []) ⟨(0, s.stride) :: s.base.bases, s.base.off⟩ (fld x 297 16) (fld x 109 1048576)
            (fld x 129 1048576) (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616))).map
            fun e => (cn, cu.setRa ra, e)) none)
    | [] => match cu.pp with
      | (s, offs) :: pp => natSeq (Nat.div (fld x 297 16) 4) fun md =>
          kif (Nat.beq k 12 && Nat.beq (fld x 369 1048576) (rngOf offs) &&
              (Nat.beq md 0 || (Nat.beq md 1 && CIdx.beq ei (.val 1) && noSlot0 s)))
            ((sigCellX (kif (Nat.beq md 0) (retSlot m []) (exitSlot m ip)) s (Nat.mod (fld x 297 16) 4)
              (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616) (pfuEx x .none)).map
              fun e => (cn, cu.setPp pp, e)) none
      | [] => match cu.qa with
        | (s, offs) :: qa => kif (Nat.beq k 19)
            (kif (Nat.beq (fld x 297 16) 2 && (Nat.beq (Nat.div (fld x 301 16) 2) 0 ||
                (Nat.beq (Nat.div (fld x 301 16) 2) 1 && CIdx.beq ei (.val 1) && noSlot0R s)))
              ((sigRun (kif (Nat.beq (Nat.div (fld x 301 16) 2) 0) (retSlot m []) (exitSlot m ip)) s x
                (.witQ (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
                  (fld x 233 18446744073709551616) (qNeed offs))).map fun e => (cn, cu.setQa qa, e)) none)
            (kif (Nat.beq k 12 && Nat.beq (fld x 369 1048576) (rngOf offs) && Nat.blt (fld x 297 16) 4 &&
                CIdx.beq s.lo (.val 0) && CIdx.beq s.hi ei && noSlot0 s.base)
              ((sigCellX (retSlot m []) ⟨(0, s.stride) :: s.base.bases, s.base.off⟩ (fld x 297 16)
                (fld x 109 1048576)
                (fld x 129 1048576) (fld x 25 18446744073709551616) (pfuEx x .none)).map
                fun e => (cn, cu.setQa qa, e)) none)
        | [] => none

/-- **A load `load d ptr off` not a read**: `d` is no key of the reads, `i` keys of `K` below it, the others above
(`hv = 0`); or `d` is key `i`, whose reads do not name `(ptr, off)` (`hv = 1`). -/
def notRead (g : G) (d ptr : V) (off i hv : ℕ) : Bool :=
  match vnum d with
  | some n => kif (Nat.beq hv 0)
      (Nat.ble i g.T.nK && (Nat.beq i 0 || Nat.blt (lane g.T.K (i - 1)) n) &&
        (Nat.beq i g.T.nK || Nat.blt n (lane g.T.K i)))
      (Nat.blt i g.T.nK && Nat.beq (lane g.T.K i) n && match nth g.reads i, vnum ptr with
        | some (_, l), some p => (findRead p off l).isNone
        | _, _ => false)
  | none => false

/-- A read of an own parameter word (kind 7, `hv = 2`): its cell `gw[Z]`'s, over the parameters, the ghost it names
`Vh`, the loaded value's row the next `E` row, `Vl`. -/
def gwOk (g : G) (cn : Cn) (x : ℕ) : Bool :=
  match nth g.own.gw (fld x 369 1048576) with
  | some (cc, j) => Nat.beq (fld x 421 4294967296) j && Nat.beq (fld x 389 4294967296) cn.nE &&
      cellV g.T (fld x 25 18446744073709551616) cc
  | none => false

/-- A `load d ptr off`'s item (kind 7, `lv = 0`): a read (`J = 1`, a witness next) or not (`J = 0`, `notRead` by
`Z` and `hv`), its `W` row the next or none; a read of an own parameter word with its row (`hv = 2`, `gwOk`) or a
read taking the word stored at its cell (`hv = 3`), also the next `E` row. -/
def loadItem (g : G) (q : ℕ) (c : Local.Ctx) (d ptr : V) (off : ℕ) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 7 && Nat.beq cn.k 0 && Nat.beq (fld x 297 16) 0 && vIs ptr (fld x 109 1048576) &&
      Nat.beq (fld x 129 1048576) off && (Nat.beq (fld x 169 18446744073709551616) 1 ||
        (Nat.beq (fld x 169 18446744073709551616) 0 && notRead g d ptr off (fld x 369 1048576) (fld x 301 16))))
    (kif (Nat.beq (fld x 149 1048576) 1048575)
      (some (cn.setK 1, cu,
        kif (Nat.beq (fld x 169 18446744073709551616) 1) (.wit (fld x 25 18446744073709551616)) .none))
      (kif (Nat.beq (fld x 149 1048576) cn.nW && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
          (Nat.beq (fld x 305 18446744073709551616) 0 || vIs d (Nat.sub (fld x 305 18446744073709551616) 1)))
        (bseq (Nat.beq (fld x 169 18446744073709551616) 1 && (Nat.beq (fld x 301 16) 2 || Nat.beq (fld x 301 16) 3))
          fun gh =>
          kif (!gh || kif (Nat.beq (fld x 301 16) 2) (gwOk g cn x) (Nat.beq (fld x 389 4294967296) cn.nE))
            (some (kif gh (((cn.setW (fld x 149 1048576 + 1)).setK 1).setE (fld x 389 4294967296 + 1))
                ((cn.setW (fld x 149 1048576 + 1)).setK 1), cu,
              kif (Nat.beq (fld x 169 18446744073709551616) 1) (.wit (fld x 25 18446744073709551616)) .none)) none)
        none))
    none

/-- A `log2Ceil` of heap bits' next read item (kind 7, `lv = 0`, a witness next). -/
def bitItem (ptr : V) (off len nbits : ℕ) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 7 && Nat.blt cn.k (min nbits len) && Nat.beq (fld x 297 16) 0 && vIs ptr (fld x 109 1048576) &&
      Nat.beq (fld x 129 1048576) (off + cn.k) && Nat.beq (fld x 169 18446744073709551616) 1 &&
      Nat.beq (fld x 149 1048576) 1048575)
    (some (cn.setK (fld x 129 1048576 - off + 1), cu, .wit (fld x 25 18446744073709551616))) none

/-- An item defining the next `E` row, `E[r1]`, when `b`. -/
def eItem (b : Bool) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (b && Nat.beq (fld x 89 1048576) cn.nE)
    (some (cn.setE (fld x 89 1048576 + 1), cu, .none)) none

/-- A `mul d a b`'s item: a product (kind 8) or a quotient (kind 14), the next `E` row. -/
def mulItem (q : ℕ) (c : Local.Ctx) (d a b : V) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  eItem (Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
    ((Nat.beq k 8 && pk3V d a b (fld x 25 18446744073709551616)) ||
      (Nat.beq k 14 && (pk3V a d b (fld x 25 18446744073709551616) || pk3V b d a (fld x 25 18446744073709551616)))))
    cn cu x

/-- A `copy` or `assertEq` of `a` and `b`'s item (kind 9), either way, the next `E` row. -/
def copyItem (q : ℕ) (c : Local.Ctx) (a b : V) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  eItem (Nat.beq k 9 && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
    (pk2V a b (fld x 25 18446744073709551616) || pk2V b a (fld x 25 18446744073709551616))) cn cu x

/-- A `const d e`'s item (kind 10), the next `E` row. -/
def constItem (g : G) (q : ℕ) (c : Local.Ctx) (d : V) (e : LeanVM.Parameters.E)
    (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  eItem (Nat.beq k 10 && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
    vIs d (fld x 169 18446744073709551616) && (match powOf g.pows e with
      | some n => Nat.beq n (fld x 25 18446744073709551616)
      | none => false)) cn cu x

/-- An `add d a b`'s item (kind 24), at most one, the next `A` row. -/
def addItem (q : ℕ) (c : Local.Ctx) (d a b : V) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 24 && Nat.beq cn.k 0 && Nat.beq (fld x 89 1048576) cn.nA &&
      Nat.beq (fld x 233 18446744073709551616) (defSc q c) && pk3V d a b (fld x 25 18446744073709551616))
    (some ((cn.setA (fld x 89 1048576 + 1)).setK 1, cu, .none)) none

/-- A heap hint's item (kind 15) writing `len` words from `ptr + off`, the next `R` row. -/
def hintItem (q : ℕ) (c : Local.Ctx) (ptr : V) (off len : ℕ) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 15 && Nat.beq (fld x 89 1048576) cn.nR && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
      vIs ptr (fld x 25 18446744073709551616) && Nat.beq (fld x 129 1048576) off &&
      Nat.beq (fld x 169 18446744073709551616) len)
    (some (cn.setR (fld x 89 1048576 + 1), cu, .none)) none

/-- A statement's own items: the counters, the lists, the item and its kind. -/
abbrev SI := Cn → Cur → ℕ → ℕ → Out

/-- No item of the statement's own. -/
def noItem : SI := fun _ _ _ _ => none

/-- **An atom's items** (kinds 7, 8, 9, 10, 14, 15, 24), against the atom at `q`, the row it defines the next one. -/
def atomItems (g : G) (q : ℕ) (c : Local.Ctx) : Atom → SI
  | .load d ptr off => loadItem g q c d ptr off
  | .hint (.log2Ceil (.heap ptr off len) nbits _ _) => bitItem ptr off len nbits
  | .mul d a b => mulItem q c d a b
  | .copy d s0 => copyItem q c d s0
  | .assertEq a b => copyItem q c a b
  | .const d e => constItem g q c d e
  | .add d a b => addItem q c d a b
  | .hint h => match hintHeap h with
    | some (ptr, off, len) => hintItem q c ptr off len
    | none => noItem
  | _ => noItem

/-- **An atom's obligations** after its items: a `load`'s item, every heap bit of a `log2Ceil` read. -/
def atomFin : Atom → ℕ → Bool
  | .load .. => fun k => !Nat.beq k 0
  | .hint (.log2Ceil (.heap _ _ len) nbits _ _) => fun k => Nat.beq k (min nbits len)
  | _ => fun _ => true

/-- A fact item's sides are the indices `a` and `b` (`idxOk`, against its row's cells). -/
def sidesOk (T : Tabs) (x : ℕ) (a b : CIdx) : Bool :=
  natSeq (fld x 89 1048576) fun r1 =>
    idxOk T (fld x 129 1048576) (fld x 25 18446744073709551616) (lane T.F (4 * r1)) a &&
      idxOk T (fld x 149 1048576) (fld x 169 18446744073709551616) (lane T.F (4 * r1 + 1)) b

/-- An exponent fact item's side is the index `a` (`idxOk`, against its row's first cell). -/
def sideOk (T : Tabs) (x : ℕ) (a : CIdx) : Bool :=
  idxOk T (fld x 129 1048576) (fld x 25 18446744073709551616) (lane T.F (4 * fld x 89 1048576)) a

/-- **A fact's justification** (kind 11, `lv`): a termination fact, a residual `lt` on the path, an arm of the path,
or a side of either (an exponent fact). -/
def factJ (g : G) (path : List CCond) (x : ℕ) : Bool :=
  kif (Nat.beq (fld x 297 16) 0)
    (match nth g.term (fld x 109 1048576) with
    | some (a, b) => sidesOk g.T x a b
    | none => false)
  (kif (Nat.beq (fld x 297 16) 1)
    (match resAt g (fld x 109 1048576) with
    | some r => match unU path r with
      | some (.lt a b) => sidesOk g.T x a b
      | _ => false
    | none => false)
    (kif (Nat.beq (fld x 297 16) 2)
      (path.any (CCond.beq (.arm (fld x 25 18446744073709551616) (fld x 169 18446744073709551616))))
      (Nat.beq (fld x 297 16) 4 && natSeq (fld x 301 16) fun hv =>
        kif (Nat.blt hv 2)
          (match nth g.term (fld x 109 1048576) with
          | some (a, b) => sideOk g.T x (kif (Nat.beq hv 0) a b)
          | none => false)
          (match resAt g (fld x 109 1048576) with
          | some r => match unU path r with
            | some (.lt a b) => sideOk g.T x (kif (Nat.beq hv 2) a b)
            | _ => false
          | none => false))))

/-- **The path at an item of guard `Y`** (`guardOk`): under a conditional call's guard `v + 1`, `nonzero v` first. -/
def pathY (g : G) (fs : List Fr) (x : ℕ) : List CCond :=
  kif (Nat.beq (fld x 305 18446744073709551616) 0) (pathG g fs)
    (.nonzero (Nat.sub (fld x 305 18446744073709551616) 1) :: pathG g fs)

/-- **A cell in a residual's run** (kind 4): residual `r2`, on the path, is `sub` of the cell `c` in the run of
`R[r1]`'s base and stride, its bounds the item's sides (`idxOk`). -/
def subJ (g : G) (path : List CCond) (x : ℕ) : Bool :=
  match resAt g (fld x 109 1048576) with
  | some r => match unU path r with
    | some (.sub cc q) => natSeq (fld x 89 1048576) fun r1 => natSeq (fld x 305 18446744073709551616) fun Y =>
        cellV g.T (fld x 25 18446744073709551616) cc && cellV g.T (lane g.T.R (5 * r1)) q.base &&
        Nat.beq (lane g.T.R (5 * r1 + 1)) q.stride &&
        idxOk g.T (fld x 129 1048576) (Nat.mod Y 2097152) (lane g.T.R (5 * r1 + 2)) q.lo &&
        idxOk g.T (fld x 149 1048576) (Nat.mod (Nat.div Y 2097152) 2097152) (lane g.T.R (5 * r1 + 3)) q.hi
    | _ => false
  | none => false

/-- **A read's witness of the cell `cw`** (kinds 0 to 5), at the frames `fs`. -/
def witOne (g : G) (fs : List Fr) (x cw : ℕ) : Bool :=
  natSeq (Nat.mod x 32) fun k =>
    Nat.blt k 6 && Nat.beq (fld x 301 16) 0 && Nat.beq (fld x 25 18446744073709551616) cw &&
      (!Nat.beq k 4 || subJ g (pathG g fs) x)

/-- **A cell among cells** (kind 18): residual `r2`, on the path, is `subP` of the cell `c` among cells; those cells,
whose witnesses come next. -/
def permJ (g : G) (path : List CCond) (x : ℕ) : Option (List CCell) :=
  match resAt g (fld x 109 1048576) with
  | some r => match unU path r with
    | some (.subP cc cs) => kif (cellV g.T (fld x 25 18446744073709551616) cc) (some cs) none
    | _ => none
  | none => none

/-- The witnesses of the cells `l` expected, then `nx`. -/
def cellsEx (l : List CCell) (nx : Ex) : Ex :=
  match l with
  | [] => nx
  | _ :: _ => .cells l nx

/-- **A witness of the cell `cw`**, then `nx`: a read's witness (`witOne`), a cell among cells (kind 18), their
witnesses next, a cell past the word at a pointer run's cell (kind 30), that cell's membership next, a cell of a
run extended by the points before it (kind 31), their witnesses next, or a cell of a run witnessed next (kind 3,
`hv = 2`). -/
def witAt (g : G) (fs : List Fr) (x cw : ℕ) (nx : Ex) : Option Ex :=
  kif (witOne g fs x cw) (some nx)
    (kif (Nat.beq (fld x 25 18446744073709551616) cw)
      (kif (Nat.beq (Nat.mod x 32) 18) ((permJ g (pathY g fs x) x).map fun l => cellsEx l nx)
        (kif (Nat.beq (Nat.mod x 32) 30)
          (kif (Nat.beq (fld x 301 16) 1) (some nx)
            (some (.mem (lane g.T.W (3 * fld x 109 1048576)) (fld x 89 1048576) nx)))
        (kif (Nat.beq (Nat.mod x 32) 31)
          (kif (Nat.beq (fld x 301 16) 3) (some (.pts (fld x 233 18446744073709551616) 1 1 nx))
          (natSeq (lane g.T.R (5 * fld x 89 1048576 + 1)) fun S =>
            some (.pts (Nat.sub (lane g.T.R (5 * fld x 89 1048576)) S) S (kif (Nat.beq (fld x 301 16) 2) 2 1) nx)))
          (kif (Nat.beq (Nat.mod x 32) 3 && Nat.beq (fld x 301 16) 2)
            (some (.witR (fld x 233 18446744073709551616) (fld x 149 1048576) (fld x 369 1048576)
              (lane g.T.F (4 * fld x 109 1048576 + 1)) nx))
            none)))) none)

/-- A fact (kind 11), the next `F` row. -/
def factOne (g : G) (q : ℕ) (c : Local.Ctx) (fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (Nat.beq (fld x 89 1048576) cn.nF && Nat.beq (fld x 233 18446744073709551616) (factSc q c) &&
      factJ g (pathY g fs x) x)
    (some (cn.setF (fld x 89 1048576 + 1), cu, .none)) none

/-- An item expected to define a guarantee run's row (kind 21), the run `(c0, S, lo, hi)`. -/
def rdefOne (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x c0 S lo hi : ℕ) : Out :=
  kif (Nat.beq (Nat.mod x 32) 21 && Nat.beq (fld x 89 1048576) cn.nR &&
      Nat.beq (fld x 25 18446744073709551616) c0 && Nat.beq (fld x 129 1048576) S &&
      Nat.beq (fld x 169 18446744073709551616) lo && Nat.beq (fld x 233 18446744073709551616) hi &&
      Nat.beq (fld x 305 18446744073709551616) (defSc q c))
    (some (cn.setR (fld x 89 1048576 + 1), cu, .none)) none

/-- An item expected to define a guarantee pointer run's row (kind 29), the run `(c0, S, lo, hi)` with offsets
`[0, kk)`. -/
def qdefOne (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x c0 S lo hi kk : ℕ) : Out :=
  kif (Nat.beq (Nat.mod x 32) 29 && Nat.beq (fld x 89 1048576) cn.nQ &&
      Nat.beq (fld x 25 18446744073709551616) c0 && Nat.beq (fld x 129 1048576) S &&
      Nat.beq (fld x 169 18446744073709551616) lo && Nat.beq (fld x 233 18446744073709551616) hi &&
      Nat.beq (fld x 149 1048576) kk && Nat.beq (fld x 305 18446744073709551616) (defSc q c))
    (some (cn.setQ (fld x 89 1048576 + 1), cu, .none)) none

/-- An item expected to be the next factor `(v, o, e)` of a product (kind 23), from `acc`, the rest `l'`, to `fin`. -/
def facOne (cn : Cn) (cu : Cur) (x v o e acc fin : ℕ) (l' : List (ℕ × ℕ × ℕ)) (nx : Ex) : Out :=
  kif (Nat.beq (Nat.mod x 32) 23 && Nat.beq (fld x 305 18446744073709551616) v &&
      Nat.beq (fld x 233 18446744073709551616) o && Nat.beq (fld x 369 1048576) e &&
      Nat.beq (fld x 169 18446744073709551616) acc)
    (match l' with
    | [] => kif (Nat.beq (fld x 25 18446744073709551616) fin) (some (cn, cu, nx)) none
    | _ :: _ => some (cn, cu, .fac l' (fld x 25 18446744073709551616) fin nx)) none

/-- An item expected to be a join's next source (kind 17). -/
def srcOne (cn : Cn) (cu : Cur) (x r lv : ℕ) (arms : List (ℕ × ℕ × Bool)) : Out :=
  match ftArms arms with
  | (a, e, _) :: l => kif (Nat.beq (Nat.mod x 32) 17 && Nat.beq (fld x 89 1048576) r && Nat.beq (fld x 297 16) lv &&
        Nat.beq (fld x 25 18446744073709551616) (e + a * 1048576)) (some (cn, cu, srcEx r lv l)) none
  | [] => none

/-- A join's row (kind 16) of the branch at `J` popped here. -/
def joinOne (pp : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  match frAt (fld x 169 18446744073709551616) pp with
  | some f =>
    kif (!f.emp && f.rest.isEmpty &&
        Nat.beq (fld x 233 18446744073709551616) (f.fe + f.pe * 1048576 + f.pa * 1099511627776))
      (kif (Nat.beq (fld x 297 16) 0)
        (kif (Nat.beq (fld x 89 1048576) cn.nW)
          (some (cn.setW (fld x 89 1048576 + 1), cu, srcEx (fld x 89 1048576) 0 f.arms))
          none)
        (kif (Nat.beq (fld x 297 16) 1 && Nat.beq (fld x 89 1048576) cn.nR)
          (some (cn.setR (fld x 89 1048576 + 1), cu, srcEx (fld x 89 1048576) 1 f.arms))
          none))
      none
  | none => none

/-- **An item's guard** `Y` (kinds 3, 5, 6, 11, 18, 26, 31, citing or defining fact rows): none, or the conditional
call's at `q`, `gq` (its guarded fact rows hold where the call is entered). -/
def guardOk (gq x : ℕ) : Bool :=
  natSeq (Nat.mod x 32) fun k =>
    !(Nat.beq k 3 || Nat.beq k 5 || Nat.beq k 6 || Nat.beq k 11 || Nat.beq k 18 || Nat.beq k 26 ||
        Nat.beq k 31) ||
      Nat.beq (fld x 305 18446744073709551616) 0 || Nat.beq (fld x 305 18446744073709551616) gq

/-- Kind 27 for the run of base cell `c0`, stride `S`, constant bounds `lo`, `hi`. -/
def ptsIs (x c0 S lo hi : ℕ) : Bool :=
  Nat.beq (Nat.mod x 32) 27 && Nat.beq (fld x 25 18446744073709551616) c0 && Nat.beq (fld x 129 1048576) S &&
    Nat.blt lo 4294967296 && Nat.blt hi 4294967296

/-- A run bound's cell `f` is the residual's index `i`: a constant, a value's base, or a monomial. -/
def idxV (T : Tabs) (f : ℕ) : CIdx → Bool
  | .num n => Nat.blt n 4294967296 && Nat.beq f n
  | .val w => cellV T f ⟨[(w, 1)], 0⟩
  | .mono cc => cellV T f cc

/-- The run `(c, S, lo, hi)` is the residual's run `q`. -/
def runC (T : Tabs) (c S lo hi : ℕ) (q : CRun) : Bool :=
  cellV T c q.base && Nat.beq S q.stride && idxV T lo q.lo && idxV T hi q.hi

/-- **A run inside a derived run** (kind 18, `lv = 1`): residual `r2`, on the path, is `subR` of the run expected
`(c0, S, lo, hi)` inside the run `(c, r3, J, X)`. -/
def subRJ (g : G) (path : List CCond) (x c0 S lo hi : ℕ) : Bool :=
  match resAt g (fld x 109 1048576) with
  | some r => match unU path r with
    | some (.subR q r') => runC g.T c0 S lo hi q &&
        runC g.T (fld x 25 18446744073709551616) (fld x 129 1048576) (fld x 169 18446744073709551616)
          (fld x 233 18446744073709551616) r'
    | _ => false
  | none => false

/-- **A run split at a symbolic index** (kind 18, `lv = 2`), the run expected `(c0, S, lo, hi)` at `p`: `kh = k * h`
(`M[r1]`), `kh = hi` or one word with it (`hv = 1`: `E[Vl]`, `E[Vh]`; `hv = 2`: `EQ[Vl]`), the second part's base
`c = c0 * k^S` (`M[r3]`), `k` and `h` with exponents (`F[r2]`, `F[r4]`, guard `Y`). -/
def catJ (T : Tabs) (p x c0 S hi : ℕ) : Bool :=
  natSeq (fld x 169 18446744073709551616) fun k => natSeq (fld x 233 18446744073709551616) fun h =>
  natSeq (fld x 25 18446744073709551616) fun c => natSeq (fld x 305 18446744073709551616) fun G =>
  natSeq (fld x 89 1048576) fun m => natSeq (Nat.add (Nat.mod k 4294967296) (Nat.mod h 4294967296)) fun o =>
  natSeq (Nat.add (Nat.mul (lane T.M (4 * m)) 4294967296) o) fun kh =>
    Nat.blt o 4294967296 && isM T m kh k h 1 &&
      kif (Nat.beq (fld x 301 16) 1)
        (natSeq (fld x 389 4294967296) fun ra => natSeq (fld x 421 4294967296) fun rb =>
          isE T ra p (lane T.E (3 * ra)) && isE T rb p (lane T.E (3 * ra)) && Nat.beq (lane T.E (3 * ra + 1)) hi &&
            Nat.beq (lane T.E (3 * rb + 1)) kh)
        (kif (Nat.beq (fld x 301 16) 2) (isEq T (fld x 389 4294967296) p kh hi) (Nat.beq kh hi)) &&
      isM T (fld x 129 1048576) c c0 k S &&
      Nat.beq (Nat.mod c 4294967296) (Nat.add (Nat.mod c0 4294967296) (Nat.mul S (Nat.mod k 4294967296))) &&
      hasExp T G p (fld x 109 1048576) k && hasExp T G p (fld x 149 1048576) h

/-- **A run merged from residues** (kind 18, `lv = 3`), the run expected `(_, _, lo, hi)` at `p`: `n = Z > 0`,
`hi = rt^n` (`M[r1]`, `rt = J`), `rt` with an exponent (`F[r2]`, guard `Y`), `lo` a constant multiple of `n`. -/
def mrgJ (T : Tabs) (p x lo hi : ℕ) : Bool :=
  natSeq (fld x 369 1048576) fun n => natSeq (fld x 169 18446744073709551616) fun rt =>
    Nat.blt 0 n && isM T (fld x 89 1048576) hi 0 rt n &&
      Nat.beq (Nat.mod hi 4294967296) (Nat.mul n (Nat.mod rt 4294967296)) &&
      Nat.blt lo 4294967296 && Nat.beq (Nat.mod lo n) 0 &&
      hasExp T (fld x 305 18446744073709551616) p (fld x 109 1048576) rt

/-- After a run's witness, one of `n` runs `(c, S, lo, hi)`, the next `d` past: the next, `c + d` (without carry), or
`nx`. -/
def runsNext (c S lo hi d n : ℕ) (nx : Ex) : Option Ex :=
  kif (Nat.beq n 1) (some nx)
    (kif (plus c d (Nat.add c d)) (some (.runs (Nat.add c d) S lo hi d (Nat.sub n 1) nx)) none)

/-- **A witness of the run `(c0, S, lo, hi)`**, then `nx`: inside a run in scope (kind 6), met point by point
(kind 27), empty (kind 27, `lv = 1`), inside a derived run (kind 18, `lv = 1`), split at a symbolic index (`lv = 2`)
or a constant (`lv = 4`), merged (`lv = 3`) or rebased (`lv = 5`), their witnesses next. -/
def witROne (g : G) (q : ℕ) (fs : List Fr) (cn : Cn) (cu : Cur) (x c0 S lo hi : ℕ) (nx : Ex) : Out :=
  natSeq (Nat.mod x 32) fun k => natSeq (fld x 297 16) fun lv =>
  kif (Nat.beq k 6 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, cu, nx))
  (kif (Nat.beq k 27 && Nat.beq lv 1 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, cu, nx))
  (kif (ptsIs x c0 S lo hi) ((ptsEx c0 S lo hi nx).map fun e => (cn, cu, e))
  (kif (Nat.beq k 18 && Nat.beq lv 1 && subRJ g (pathY g fs x) x c0 S lo hi)
    (some (cn, cu, .witR (fld x 25 18446744073709551616) (fld x 129 1048576) (fld x 169 18446744073709551616)
      (fld x 233 18446744073709551616) nx))
  (kif (Nat.beq k 18 && Nat.beq lv 2 && catJ g.T q x c0 S hi)
    (some (cn, cu, .witR c0 S lo (fld x 169 18446744073709551616)
      (.witR (fld x 25 18446744073709551616) S 0 (fld x 233 18446744073709551616) nx)))
  (kif (Nat.beq k 18 && Nat.beq lv 3 && mrgJ g.T q x lo hi)
    (natSeq (fld x 369 1048576) fun n =>
      some (cn, cu, .runs c0 (Nat.mul S n) (Nat.div lo n) (fld x 169 18446744073709551616) S n nx))
  (kif (Nat.beq k 18 && Nat.beq lv 4 && Nat.blt (fld x 169 18446744073709551616) 4294967296)
    (some (cn, cu, .witR c0 S lo (fld x 169 18446744073709551616)
      (.witR c0 S (fld x 169 18446744073709551616) hi nx)))
  (kif (Nat.beq k 18 && Nat.beq lv 5 && Nat.beq (fld x 233 18446744073709551616) hi && Nat.blt lo 4294967296 &&
      Nat.blt (fld x 169 18446744073709551616) 4294967296 &&
      Nat.ble (Nat.add (fld x 169 18446744073709551616) (fld x 369 1048576)) lo &&
      plus c0 (Nat.mul S (fld x 369 1048576)) (fld x 25 18446744073709551616))
    (some (cn, cu, .witR (fld x 25 18446744073709551616) S (fld x 169 18446744073709551616) hi nx)) none)))))))

/-- **An equation of a zero arm** (kind 9, `lv = 1`): the path has `zero J`, the next `E` row, live from `q`, of the
cell of a row defined before it (`r2 < nE`). -/
def eqOne (g : G) (q : ℕ) (c : Local.Ctx) (fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (Nat.beq (fld x 89 1048576) cn.nE && Nat.blt (fld x 109 1048576) cn.nE &&
      Nat.beq (fld x 233 18446744073709551616) (factSc q c) &&
      (pathG g fs).any (CCond.beq (.zero (fld x 169 18446744073709551616))))
    (some (cn.setE (fld x 89 1048576 + 1), cu, .none)) none

/-- **A selector's word** (kind 10, `lv = 1`): the path has `arm J c`, the next `E` row, live from `q`. -/
def selOne (g : G) (q : ℕ) (c : Local.Ctx) (fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (Nat.beq (fld x 89 1048576) cn.nE && Nat.beq (fld x 233 18446744073709551616) (factSc q c) &&
      (pathG g fs).any (CCond.beq (.arm (fld x 169 18446744073709551616) (fld x 25 18446744073709551616))))
    (some (cn.setE (fld x 89 1048576 + 1), cu, .none)) none

/-- One item at `q`, nothing expected: by its kind, a fact (11), a base row (13), a join (16), a zero arm's equation
(9), a selector's word (10), or the statement's own (`si`). -/
def oneNone (g : G) (q : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  kif (Nat.beq (Nat.mod x 32) 11) (factOne g q c fs cn cu x)
  (kif (Nat.beq (Nat.mod x 32) 13) (eItem true cn cu x)
  (kif (Nat.beq (Nat.mod x 32) 16) (joinOne pp cn cu x)
  (kif (Nat.beq (Nat.mod x 32) 9 && Nat.beq (fld x 297 16) 1) (eqOne g q c fs cn cu x)
  (kif (Nat.beq (Nat.mod x 32) 10 && Nat.beq (fld x 297 16) 1) (selOne g q c fs cn cu x)
  (si cn cu x (Nat.mod x 32))))))

/-- One item at `q` by what is expected (`one` but the guard). -/
def oneEx (g : G) (q : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (ex : Ex) (x : ℕ) :
    Out :=
  match ex with
  | .none => oneNone g q si c pp fs cn cu x
  | .wit cw => (witAt g fs x cw .none).map fun e => (cn, cu, e)
  | .witR c0 S lo hi nx => witROne g q fs cn cu x c0 S lo hi nx
  | .runs c0 S lo hi d n nx => match runsNext c0 S lo hi d n nx with
    | some nx' => witROne g q fs cn cu x c0 S lo hi nx'
    | none => none
  | .pts c0 S n nx => match ptsNext c0 S n nx with
    | some nx' => (witAt g fs x c0 nx').map fun e => (cn, cu, e)
    | none => none
  | .ptsP c0 S n kk => kif (Nat.beq (Nat.mod x 32) 12 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 369 1048576) kk) ((ptsPNext c0 S n kk).map fun e => (cn, cu, pfuEx x e)) none
  | .mem c0 r nx => natSeq (Nat.mod x 32) fun k =>
    kif ((Nat.beq k 2 || Nat.beq k 3 || Nat.beq k 5) && Nat.beq (fld x 301 16) 1 &&
        Nat.beq (fld x 25 18446744073709551616) c0 && Nat.beq (fld x 89 1048576) r) (some (cn, cu, nx)) none
  | .cells l nx => match l with
    | cc :: l' => kif (cellV g.T (fld x 25 18446744073709551616) cc && witOne g fs x (fld x 25 18446744073709551616))
        (some (cn, cu, cellsEx l' nx)) none
    | [] => none
  | .rdef c0 S lo hi => rdefOne q c cn cu x c0 S lo hi
  | .fac l acc fin nx => match l with
    | (v, o, e) :: l' => facOne cn cu x v o e acc fin l' nx
    | [] => none
  | .src r lv arms => srcOne cn cu x r lv arms
  | .witQ c0 S lo hi kk => kif (Nat.beq (Nat.mod x 32) 26 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi &&
      Nat.beq (Nat.add (Nat.mul (fld x 389 4294967296) 1048576) (fld x 369 1048576)) kk) (some (cn, cu, .none))
    (kif (ptsIs x c0 S lo hi) ((ptsPEx c0 S lo hi kk).map fun e => (cn, cu, e)) none)
  | .qdef c0 S lo hi kk => qdefOne q c cn cu x c0 S lo hi kk

/-- **One item at `q`**, by what is expected, else its kind: a fact (11), a base row (13), a join (16), or the
statement's own (`si`). -/
def one (g : G) (q gq : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr)
    (cn : Cn) (cu : Cur) (ex : Ex) (x : ℕ) : Out :=
  kif (guardOk gq x) (kif ex.noneB (oneNone g q si c pp fs cn cu x) (oneEx g q si c pp fs cn cu ex x)) none

/-- `one` with its two cases of what is expected as `oneEx`'s (the kernel takes `oneNone` without `oneEx`'s match). -/
theorem one_eq (g : G) (q gq : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (ex : Ex) (x : ℕ) :
    one g q gq si c pp fs cn cu ex x = kif (guardOk gq x) (oneEx g q si c pp fs cn cu ex x) none := by
  unfold one; cases ex <;> cases guardOk gq x <;> rfl

/-- **A position's end**, the stream `I` left: nothing expected, the statement's obligations `fin`, the frames after
it `fr`. -/
def posEnd (fr : List Fr) (fin : ℕ → Cur → Bool) (I : List ℕ) (cn : Cn) (cu : Cur) (ex : Ex) : Option WS :=
  match cn with
  | ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, k, _⟩ =>
    kif (ex.noneB && fin k cu) (some ⟨I, fr, nW, nR, nF, nE, nA, nPF, nQ, nEQ⟩) none

/-- **The items of position `q`** from the counters, lists and expectation given: then nothing expected, the
statement's obligations `fin` (its items seen, its lists), the frames after it `fr`. -/
def runGo (g : G) (q gq : ℕ) (si : SI) (c : Local.Ctx) (pp fs fr : List Fr) (fin : ℕ → Cur → Bool) :
    List ℕ → Cn → Cur → Ex → Option WS :=
  fun I => List.rec (motive := fun _ => Cn → Cur → Ex → Option WS) (posEnd fr fin [])
    (fun x xs r cn cu ex => kif (Nat.beq (fld x 5 1048576) q)
      (match one g q gq si c pp fs cn cu ex x with
      | some (cn', cu', ex') => r cn' cu' ex'
      | none => none)
      (posEnd fr fin (x :: xs) cn cu ex)) I

/-- **A statement's walk** at `q`: the frames popped and advanced, its items (`si`, from the lists `cu`), its
obligations `fin`, the frames after it `push`. -/
def stepWith (g : G) (q gq : ℕ) (c : Local.Ctx) (si : SI) (cu : Cur) (fin : ℕ → Cur → Bool)
    (push : List Fr → List Fr)
    (st : WS) : Option WS :=
  match st with
  | ⟨I, fr, nW, nR, nF, nE, nA, nPF, nQ, nEQ⟩ => match popF c.t fr with
    | (pp, fs) => match advance c fs with
      | some fs => runGo g q gq si c pp fs (push fs) fin I ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, 0, 0⟩ cu .none
      | none => none


/-- A call's obligations: each ghost named (`ga`, `gargsOf`), none by a word at a cell (`derKs`). -/
def callFin (G : HSig) (ga : List CCell) : Bool := Nat.beq ga.length G.ghosts && (derKs ga).isEmpty

/-- A return's obligations past its lists: no word at return or run at a word, every own equation met (`k` of
them, `eqItem`). -/
def retFin (G : HSig) (k : ℕ) : Bool := G.postV.isEmpty && G.postQ.isEmpty && Nat.beq k G.retEq.length

/-- A loop helper's return's obligations past its lists: no guarantee over values (`preLoop` checks the rest). -/
def loopFin (G : HSig) : Bool := G.postN.isEmpty && G.postRN.isEmpty

/-- A branch's frame at `q`. -/
def branchFr (q : ℕ) (x : V) (ite : Bool) (arms : List (List Stmt)) (c : Local.Ctx) : Fr :=
  ⟨q, vnum x, ite, arms, 0, 0, 1048575, c.a, c.e, [], false⟩

/-- A conditional call's guard as an item's `Y` (kinds 3, 5, 6, 11, 26, 31): its number plus one, else `0`. -/
def guardOf (cv : V) : ℕ :=
  match vnum cv with
  | some n => n + 1
  | none => 0

/-- An atom's step: its items and obligations. -/
def stepAtom (g : G) (st : WS) (q : ℕ) (a : Atom) (c : Local.Ctx) : Option WS :=
  stepWith g q 0 c (atomItems g q c a) Cur.e (fun k _ => atomFin a k) id st

/-- **The walk's step** at `q`, by the statement: an atom's items and obligations; a branch's frame pushed; a call's
or a conditional call's preconditions met, its ghosts named, its guarantees defined; a return's own
guarantees met, no other, a loop helper's only as its last top-level statement (so its body before has no
`ret`, `okLoop_parts`). Dispatches are not walked. -/
def stepStmt (g : G) (st : WS) (q : ℕ) (s : Stmt) (c : Local.Ctx) : Option WS :=
  match s with
  | .atom a => stepAtom g st q a c
  | .ite x z n => stepWith g q 0 c noItem Cur.e (fun _ _ => true) (branchFr q x true [z, n] c :: ·) st
  | .match_ x arms => stepWith g q 0 c noItem Cur.e (fun _ _ => true) (branchFr q x false arms c :: ·) st
  | .call f args rets => match g.sigOf f with
    | G => stepWith g q 0 c (callItem q c args rets G.retM G.retEq (gargsOf g.ga f args))
        ⟨G.pre, G.preR, G.post, 0, G.postR, 0, G.retM, 0, G.preP, G.prePR, G.postP, 0, G.postPR, 0⟩
        (fun _ cu => cu.done && callFin G (gargsOf g.ga f args)) id st
  | .callIf cv f args => match g.sigOf f with
    | G => stepWith g q (guardOf cv) c (callIfItem cv args (gargsOf g.ga f args))
        ⟨G.pre, G.preR, [], 0, G.postR, 0, [], 0, G.preP, G.prePR, [], 0, G.postPR, 0⟩
        (fun _ cu => cu.done && callFin G (gargsOf g.ga f args)) id st
  | .ret vs => match g.lp with
    | some (ip, ei) => kif (Nat.beq (q + 1) c.e && Nat.beq c.a 0) (stepWith g q 0 c (loopRetItem g.m ip ei)
        ⟨g.own.post, g.own.postR, [], 0, [], 0, [], 0, g.own.postP, g.own.postPR, [], 0, [], 0⟩
        (fun _ cu => cu.done && loopFin g.own) id st) none
    | none => stepWith g q 0 c (retItem g q c vs)
        ⟨g.own.post, g.own.postR, g.own.postN, 0, g.own.postRN, 0, g.own.retM, 0,
          g.own.postP, g.own.postPR, [], 0, [], 0⟩
        (fun k cu => cu.done && cu.mb.isEmpty && cu.pb.isEmpty && cu.rb.isEmpty && retFin g.own k) id st
  | .dispatch .. => none

/-- **The walk's step**, an atom's (most positions) by a constant of its own, the kernel's dispatch small. -/
def step (g : G) (st : WS) (q : ℕ) (s : Stmt) (c : Local.Ctx) : Option WS :=
  match s with
  | .atom a => stepAtom g st q a c
  | s => stepStmt g st q s c

/-- The root context of a body ending at `exit`. -/
def root (exit : ℕ) : Local.Ctx := ⟨exit, 1048575, 0⟩

/-- **The walk from position `p`** of the top-level statements `ss` of a body ending at `exit`, from the state `st`,
the arm ends `es`: the arm ends used, the frames left popped at `exit` with their joins. The position the walk ends
at (`p + sizeL ss`, `Local.foldL_spec`) and the state after. -/
def walkFrom (g : G) (ss : List Stmt) (exit p : ℕ) (st : WS) (es : List ℕ) : Option (ℕ × WS) :=
  match Local.foldL (step g) ss (root exit) p st es with
  | some (p', st', []) => (stepWith g exit 0 (root exit) noItem Cur.e (fun _ _ => true) (fun _ => []) st').map (p', ·)
  | _ => none

/-- **The walk of a body** `ss` ending at `exit`, from the state `st0`, the arm ends `ends`. -/
def walk (g : G) (ss : List Stmt) (exit : ℕ) (ends : List ℕ) (st0 : WS) : Option (ℕ × WS) :=
  walkFrom g ss exit 0 st0 ends

/-- The walk's end: the stream used up, every row of `W`, `R`, `F`, `E`, `A`, `PF`, `Q`, `EQ` defined. -/
def done (T : Tabs) (st : WS) : Bool :=
  st.I.isEmpty && Nat.beq st.nW T.nW && Nat.beq st.nR T.nR && Nat.beq st.nF T.nF && Nat.beq st.nE T.nE &&
    Nat.beq st.nA T.nA && Nat.beq st.nPF T.nPF && Nat.beq st.nQ T.nQ && Nat.beq st.nEQ T.nEQ

/-- **A walk from `p` reaching the body's end** `exit`, the stream used up and every row defined. -/
def walkOk (g : G) (ss : List Stmt) (exit p : ℕ) (st : WS) (es : List ℕ) : Bool :=
  match walkFrom g ss exit p st es with
  | some (p', st') => Nat.beq p' exit && done g.T st'
  | none => false


/-- Two streams equal. -/
def eqL (a b : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun b => b.isEmpty)
    (fun x _ r b => match b with
      | y :: b => Nat.beq x y && r b
      | [] => false) a b

/-- Two lists of arms not entered, each empty, equal. -/
def emptiesEq (a b : List (List Stmt)) : Bool :=
  List.rec (motive := fun _ => List (List Stmt) → Bool) (fun b => b.isEmpty)
    (fun x _ r b => match x, b with
      | [], [] :: b => r b
      | _, _ => false) a b

/-- Two lists of arms entered equal. -/
def armsEq (a b : List (ℕ × ℕ × Bool)) : Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ × Bool) → Bool) (fun b => b.isEmpty)
    (fun x _ r b => match b with
      | y :: b => Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && x.2.2 == y.2.2 && r b
      | [] => false) a b

/-- Two frames equal, their arms not entered empty. -/
def frEq (f h : Fr) : Bool :=
  Nat.beq f.t h.t && f.x == h.x && f.ite == h.ite && emptiesEq f.rest h.rest && Nat.beq f.nx h.nx &&
    Nat.beq f.j h.j && Nat.beq f.a h.a && Nat.beq f.pa h.pa && Nat.beq f.pe h.pe && armsEq f.arms h.arms &&
    f.emp == h.emp

/-- Two frame stacks equal. -/
def frsEq (a b : List Fr) : Bool :=
  List.rec (motive := fun _ => List Fr → Bool) (fun b => b.isEmpty)
    (fun f _ r b => match b with
      | h :: b => frEq f h && r b
      | [] => false) a b

/-- **A piece**: the walk of `ss` from `p`, the state `st`, the arm ends `es`, reaches `p'` with the state `st'`,
every arm end used. -/
def pieceOk (g : G) (exit : ℕ) (ss : List Stmt) (p : ℕ) (st : WS) (es : List ℕ) (p' : ℕ) (st' : WS) : Bool :=
  match Local.foldL (step g) ss (root exit) p st es with
  | some (q, s, e) => Nat.beq q p' && e.isEmpty && frsEq s.fr st'.fr && eqL s.I st'.I &&
      Nat.beq s.nW st'.nW && Nat.beq s.nR st'.nR && Nat.beq s.nF st'.nF && Nat.beq s.nE st'.nE && Nat.beq s.nA st'.nA &&
      Nat.beq s.nPF st'.nPF && Nat.beq s.nQ st'.nQ && Nat.beq s.nEQ st'.nEQ
  | none => false

/-- The stream of pieces: each but the last without its last item, the next piece's first. -/
def glue : List (List ℕ) → List ℕ
  | [] => []
  | [P] => P
  | P :: Ps => P.dropLast ++ glue Ps

/-- The state at a cut: the stream `I`, the frames `fr`, the counters. -/
def cut (I : List ℕ) (fr : List Fr) (nW nR nF nE nA nPF nQ nEQ : ℕ) : WS :=
  ⟨I, fr, nW, nR, nF, nE, nA, nPF, nQ, nEQ⟩

/-- **The tables' own checks**: bases id `0` no base (a cell below `2^32` the
constant `off`), a body of `n < 2^20 - 1` positions (scopes' 20-bit lanes, `NONE` no position), and no `W` row
`NONE` (no row). -/
def tabsOk (T : Tabs) (n : ℕ) : Bool :=
  Nat.beq (Nat.mod (lane T.B 0) 256) 0 && Nat.blt n 1048575 && Nat.ble T.nW 1048575

/-- **The reads' keys**: lane `i` of `K` is the key of `H.reads[i]`, increasing (from the lower bound `lo`). -/
def keysGo (T : Tabs) : List (ℕ × List (ℕ × ℕ × Wit)) → ℕ → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun r _ ih i lo => Nat.ble lo r.1 && Nat.beq (lane T.K i) r.1 && ih (i + 1) (r.1 + 1)) l

/-- **The tables' entry checks** (`tabsOk`), the products, the preconditions' and entry runs' rows, the reads' keys, a
word's pass with no token value (`HCert.wordOnly`). -/
def entryOk (T : Tabs) (n m : ℕ) (H : HCert) : Bool :=
  tabsOk T n && prodsOk T && preOk T m H.sig.pre && preROk T m H.sig.ghosts H.sig.preR &&
    prePOk T m H.sig.ghosts H.sig.preP && preQOk T m H.sig.ghosts H.sig.prePR && preQROk T H.sig.prePR &&
    Nat.beq T.nK H.reads.length && keysGo T H.reads 0 0 && H.wordOnly

/-- A loop helper's tail (`term = [(.val 0, ei)]`, the body ending `callIf _ _ (i' :: _)` then `ret []`): `i'`'s
number and the end `ei`. -/
def lpOf (f : Fn) (H : HCert) : Option (ℕ × CIdx) :=
  match H.sig.term, last2 f.body with
  | [(.val 0, ei)], some (.callIf _ _ (i' :: _), .ret []) => (vnum i').map (·, ei)
  | _, _ => none

/-- What the walk of `f`'s body reads. -/
def gOf (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) : G :=
  ⟨T, pows, H.res, H.sig.term, sigOf, H.sig, f.params.length, H.gargs, lpOf f H, H.reads, H.fas, [],
    trieFrom H.res 0 .nil, rfl, trieFrom H.fas 0 .nil, rfl⟩

/-- What the walk of `f`'s body at arm `r` of the selector `V.n x` reads: `gOf`'s, the path holding `arm x r` from the
root. -/
def gArm (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x r : ℕ) : G :=
  ⟨T, pows, H.res, H.sig.term, sigOf, H.sig, f.params.length, H.gargs, lpOf f H, H.reads, H.fas, [.arm x r],
    trieFrom H.res 0 .nil, rfl, trieFrom H.fas 0 .nil, rfl⟩

/-- `gOf`, its tries `RT`, `FT` given equal to the certificate's: literals stated once, which a check reads without
building them (`gOfL_eq`). -/
def gOfL (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) {RT : Exec.Trie CRes}
    {FT : Exec.Trie (ℕ × ℕ)} (hR : trieFrom H.res 0 .nil = RT) (hF : trieFrom H.fas 0 .nil = FT) : G :=
  ⟨T, pows, H.res, H.sig.term, sigOf, H.sig, f.params.length, H.gargs, lpOf f H, H.reads, H.fas, [], RT, hR.symm,
    FT, hF.symm⟩

/-- `gArm`, its tries given, as `gOfL`. -/
def gArmL (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x r : ℕ) {RT : Exec.Trie CRes}
    {FT : Exec.Trie (ℕ × ℕ)} (hR : trieFrom H.res 0 .nil = RT) (hF : trieFrom H.fas 0 .nil = FT) : G :=
  ⟨T, pows, H.res, H.sig.term, sigOf, H.sig, f.params.length, H.gargs, lpOf f H, H.reads, H.fas, [.arm x r], RT,
    hR.symm, FT, hF.symm⟩

theorem gOfL_eq {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {RT : Exec.Trie CRes}
    {FT : Exec.Trie (ℕ × ℕ)} (hR : trieFrom H.res 0 .nil = RT) (hF : trieFrom H.fas 0 .nil = FT) :
    gOfL T pows sigOf f H hR hF = gOf T pows sigOf f H := by
  subst hR hF; rfl

theorem gArmL_eq {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {x r : ℕ}
    {RT : Exec.Trie CRes} {FT : Exec.Trie (ℕ × ℕ)} (hR : trieFrom H.res 0 .nil = RT)
    (hF : trieFrom H.fas 0 .nil = FT) : gArmL T pows sigOf f H x r hR hF = gArm T pows sigOf f H x r := by
  subst hR hF; rfl

/-- A body with calls and returns but its walk: its parameters `V.n 0, …`, its frame run cells at return (`faOk`), no
split or termination fact, its tables' entry checks. -/
def preBody (T : Tabs) (f : Fn) (H : HCert) (n : ℕ) : Bool :=
  paramsN f.params 0 && faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas && H.arms.isEmpty &&
    H.sig.term.isEmpty && entryOk T n f.params.length H

/-- A loop helper but its walk: its parameters, its tail (`loopTail`, read as `Res.loopTailK`; the walk finds no `ret` before it), no returned word, word at return, equation or
run at a word, its tables' entry checks. -/
def preLoop (T : Tabs) (f : Fn) (H : HCert) (n : ℕ) : Bool :=
  paramsN f.params 0 && H.fas.isEmpty && H.dups.isEmpty && H.arms.isEmpty && H.sig.retM.isEmpty &&
    H.sig.postV.isEmpty && H.sig.retEq.isEmpty && H.sig.postQ.isEmpty && entryOk T n f.params.length H &&
    match lpOf f H with
    | some (_, ei) => match endOf ei with
      | some endc => Res.loopTailK f endc
      | none => false
    | none => false

/-- **`okBody` but its items**: `preBody` and the walk of the whole body to its end `n`, the continuations of the
`ite`s `H.dups` lists in each branch (`bodyC`). -/
def okBodyW (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (n : ℕ) (ends I : List ℕ) :
    Bool :=
  preBody T f H n && walkOk (gOf T pows sigOf f H) (bodyC H.dups f.body) n 0
    (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) ends

/-- **`okLoop` but its items**: `preLoop` and the walk of the whole body, the `ret` by `loopRetItem` at the next
counter `i'`. -/
def okLoopW (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (n : ℕ) (ends I : List ℕ) :
    Bool :=
  preLoop T f H n && walkOk (gOf T pows sigOf f H) f.body n 0
    (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) ends

/-- **A body with calls and returns**: its items one by one and `okBodyW`. -/
def okBody (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (n : ℕ) (ends I : List ℕ) :
    Bool :=
  items T I && okBodyW T pows sigOf f H n ends I

/-- **A loop helper**: its items one by one and `okLoopW`. -/
def okLoop (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (n : ℕ) (ends I : List ℕ) :
    Bool :=
  items T I && okLoopW T pows sigOf f H n ends I

/-- Each arm `r` of a split, from `r`: its certificate (tables, size, arm ends, stream) checks the function at that arm
(`okBody` of `selF H.sel r f` by `H.arm a`). -/
def armsGo (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) :
    ℕ → List HArm → List (Tabs × ℕ × List ℕ × List ℕ) → Bool
  | _, [], [] => true
  | r, a :: as, (T, n, ends, I) :: Ts =>
    okBody T pows sigOf (selF H.sel r f) (H.arm a) n ends I && armsGo pows sigOf f H (r + 1) as Ts
  | _, _, _ => false

/-- **A body split at a selector** (`HCert.arms`): the split's shared checks (`splitOk`) and each arm's (`armsGo`). -/
def okSplit (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert)
    (Ts : List (Tabs × ℕ × List ℕ × List ℕ)) :
    Bool :=
  splitOk f H && armsGo pows sigOf f H 0 H.arms Ts

theorem armsGo_nil (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (r : ℕ) :
    armsGo pows sigOf f H r [] [] = true := rfl

theorem armsGo_cons {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {r n : ℕ} {a : HArm}
    {as : List HArm} {T : Tabs} {ends I : List ℕ} {Ts : List (Tabs × ℕ × List ℕ × List ℕ)}
    (h : okBody T pows sigOf (selF H.sel r f) (H.arm a) n ends I = true)
    (hs : armsGo pows sigOf f H (r + 1) as Ts = true) :
    armsGo pows sigOf f H r (a :: as) ((T, n, ends, I) :: Ts) = true := by
  simp only [armsGo, h, hs, Bool.and_self]

/-- **Every arm checked**: arm `r + i` of `as` by the certificate `Ts[i]`. -/
theorem armsGo_spec {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} :
    ∀ {r : ℕ} {as : List HArm} {Ts : List (Tabs × ℕ × List ℕ × List ℕ)},
      armsGo pows sigOf f H r as Ts = true →
      as.length = Ts.length ∧ ∀ i (hi : i < as.length) (hT : i < Ts.length),
        okBody Ts[i].1 pows sigOf (selF H.sel (r + i) f) (H.arm as[i]) Ts[i].2.1 Ts[i].2.2.1 Ts[i].2.2.2 = true
  | _, [], [], _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | _, [], _ :: _, h => by simp [armsGo] at h
  | _, _ :: _, [], h => by simp [armsGo] at h
  | r, a :: as, (T, n, ends, I) :: Ts, h => by
    simp only [armsGo, Bool.and_eq_true] at h
    obtain ⟨hl, ih⟩ := armsGo_spec h.2
    refine ⟨by simp [hl], fun i hi hT => ?_⟩
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih i (by simpa using hi) (by simpa using hT)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-! ## Bodies checked arm by arm at a dispatch's selector -/

/-- **The dispatch on `V.n x` runs on every returning walk**: a top-level `dispatch` on it, every statement before it
without a `ret` at any depth (`Memory.Stmt.noRet`). -/
def selRuns (x : ℕ) (ss : List Stmt) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun s _ r => match s with
      | .dispatch y .. => selIs x y || r
      | s => Memory.Stmt.noRet s && r) ss

/-- **`okArm` but its items**: `preBody` of the function at arm `r` of the selector `V.n x` (`selF`) and the walk of its
body, the path holding `arm x r` from the root (`gArm`). -/
def okArmW (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x r n : ℕ) (ends I : List ℕ) :
    Bool :=
  preBody T (selF x r f) H n && walkOk (gArm T pows sigOf (selF x r f) H x r) (bodyC H.dups (selF x r f).body) n 0
    (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) ends

/-- **An arm of a dispatch's selector**: its items one by one and `okArmW`. -/
def okArm (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x r n : ℕ) (ends I : List ℕ) :
    Bool :=
  items T I && okArmW T pows sigOf f H x r n ends I

/-- Each arm `r` of the selector `V.n x`, from `r`, checked by its certificate (tables, size, arm ends, stream). -/
def okArms (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x : ℕ) :
    ℕ → List (Tabs × ℕ × List ℕ × List ℕ) → Bool
  | _, [] => true
  | r, (T, n, ends, I) :: Ts => okArm T pows sigOf f H x r n ends I && okArms pows sigOf f H x (r + 1) Ts

/-- **A body's selector `V.n x` of `n` arms**: `0 < n ≤ 2^32`, every `match` and `dispatch` on it of at most `n` arms,
its dispatch run on every returning walk (`selRuns`). -/
def selOk (f : Fn) (x n : ℕ) : Bool :=
  Nat.blt 0 n && Nat.ble n 4294967296 && armLeL x n f.body && selRuns x f.body

/-- **A body checked arm by arm at a dispatch's selector** `V.n x`, the certificate `H` shared: the selector's checks
(`selOk`), each arm's (`okArms`). -/
def okSel (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x : ℕ)
    (Ts : List (Tabs × ℕ × List ℕ × List ℕ)) : Bool :=
  selOk f x Ts.length && okArms pows sigOf f H x 0 Ts

theorem okArms_nil (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (x r : ℕ) :
    okArms pows sigOf f H x r [] = true := rfl

theorem okArms_cons {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {x r n : ℕ} {T : Tabs}
    {ends I : List ℕ} {Ts : List (Tabs × ℕ × List ℕ × List ℕ)} (h : okArm T pows sigOf f H x r n ends I = true)
    (hs : okArms pows sigOf f H x (r + 1) Ts = true) : okArms pows sigOf f H x r ((T, n, ends, I) :: Ts) = true := by
  simp only [okArms, h, hs, Bool.and_self]

theorem okSel_of {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {x : ℕ}
    {Ts : List (Tabs × ℕ × List ℕ × List ℕ)} (h : selOk f x Ts.length = true)
    (ha : okArms pows sigOf f H x 0 Ts = true) : okSel pows sigOf f H x Ts = true := by
  rw [okSel, h, ha, Bool.and_self]

/-- **Every arm checked**: arm `r + i` by the certificate `Ts[i]`. -/
theorem okArms_parts {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {x : ℕ} :
    ∀ {r : ℕ} {Ts : List (Tabs × ℕ × List ℕ × List ℕ)}, okArms pows sigOf f H x r Ts = true →
      ∀ i (hi : i < Ts.length),
        okArm Ts[i].1 pows sigOf f H x (r + i) Ts[i].2.1 Ts[i].2.2.1 Ts[i].2.2.2 = true
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r, (T, n, ends, I) :: Ts, h, i, hi => by
    simp only [okArms, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := okArms_parts h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- **A body checked arm by arm**, unfolded: the selector's checks, and arm `r` by `Ts[r]` for every `r < |Ts|`. -/
theorem okSel_parts {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {x : ℕ}
    {Ts : List (Tabs × ℕ × List ℕ × List ℕ)} (h : okSel pows sigOf f H x Ts = true) :
    0 < Ts.length ∧ Ts.length ≤ 4294967296 ∧ armLeL x Ts.length f.body = true ∧ selRuns x f.body = true ∧
      ∀ r (hr : r < Ts.length),
        okArm Ts[r].1 pows sigOf f H x r Ts[r].2.1 Ts[r].2.2.1 Ts[r].2.2.2 = true := by
  simp only [okSel, selOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h0, hn⟩, hle⟩, hs⟩, ha⟩ := h
  exact ⟨h0, hn, hle, hs, fun r hr => by simpa using okArms_parts ha r hr⟩

/-- **An arm**, unfolded: its items, `preBody` of the function at the arm and the walk of its body from the root
`arm x r`. -/
theorem okArm_parts {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {x r n : ℕ}
    {ends I : List ℕ} (h : okArm T pows sigOf f H x r n ends I = true) :
    items T I = true ∧ preBody T (selF x r f) H n = true ∧
      walkOk (gArm T pows sigOf (selF x r f) H x r) (bodyC H.dups (selF x r f).body) n 0
        (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) ends = true := by
  simp only [okArm, okArmW, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-! ## Bodies with dispatches walked as matches -/

/-- **A dispatch as the walk reads it**: `match_ x` of one call per callee, which has its events (`walk_dispL`). -/
def dispS : Stmt → Stmt
  | .dispatch x fs args rets => .match_ x (fs.map fun f => [.call f args rets])
  | s => s

/-- A body's top-level dispatches as matches (`dispS`). -/
def dispL (ss : List Stmt) : List Stmt := ss.map dispS

theorem dispL_append (a b : List Stmt) : dispL (a ++ b) = dispL a ++ dispL b := List.map_append ..

/-- The function with its top-level dispatches as matches. -/
def dispF (f : Fn) : Fn := ⟨f.id, f.params, dispL f.body⟩

/-- **A body with dispatches**: `okBody` of the function with its top-level dispatches as matches (`dispF`): each
arm the call of its callee, its preconditions under the arm's condition, the guarantees every arm gives joined after
the branch. -/
def okDisp (T : Tabs) (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (n : ℕ) (ends I : List ℕ) :
    Bool :=
  okBody T pows sigOf (dispF f) H n ends I

/-! ## Checks in pieces -/

theorem items_cons (T : Tabs) (x : ℕ) (a : List ℕ) : items T (x :: a) = (item T x && items T a) := by
  show kif (item T x) (items T a) false = _
  cases item T x <;> rfl

theorem items_append (T : Tabs) (a b : List ℕ) : items T (a ++ b) = (items T a && items T b) := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.cons_append, items_cons, items_cons, ih, Bool.and_assoc]

/-- A piece's items checked, then the pieces after it. -/
theorem items_glue_cons {T : Tabs} {P : List ℕ} {Ps : List (List ℕ)} (h : items T P = true)
    (hs : items T (glue Ps) = true) : items T (glue (P :: Ps)) = true := by
  cases Ps with
  | nil => exact h
  | cons Q Ps =>
    show items T (P.dropLast ++ glue (Q :: Ps)) = true
    rw [items_append, hs, Bool.and_true]
    cases P using List.reverseRecOn with
    | nil => rfl
    | append_singleton P y =>
      rw [items_append, Bool.and_eq_true] at h
      rw [List.dropLast_concat]
      exact h.1

theorem eqL_eq : ∀ {a b : List ℕ}, eqL a b = true → a = b
  | [], b, h => (List.isEmpty_iff.1 h).symm
  | x :: a, [], h => nomatch h
  | x :: a, y :: b, h => by
    change (Nat.beq x y && eqL a b) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hx, hb⟩ := h
    rw [Nat.eq_of_beq_eq_true hx, eqL_eq hb]

theorem emptiesEq_eq : ∀ {a b : List (List Stmt)}, emptiesEq a b = true → a = b
  | [], b, h => (List.isEmpty_iff.1 h).symm
  | [] :: a, [] :: b, h => by rw [emptiesEq_eq (b := b) h]
  | [] :: _, [], h => nomatch h
  | (_ :: _) :: _, _, h => nomatch h
  | [] :: _, (_ :: _) :: _, h => nomatch h

theorem armsEq_eq : ∀ {a b : List (ℕ × ℕ × Bool)}, armsEq a b = true → a = b
  | [], b, h => (List.isEmpty_iff.1 h).symm
  | _ :: _, [], h => nomatch h
  | (x1, x2, x3) :: a, (y1, y2, y3) :: b, h => by
    change (Nat.beq x1 y1 && Nat.beq x2 y2 && x3 == y3 && armsEq a b) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
    rw [armsEq_eq h]

theorem frEq_eq {f h : Fr} (e : frEq f h = true) : f = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := f
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  simp only [frEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hr⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ha⟩, rfl⟩ := e
  rw [emptiesEq_eq hr, armsEq_eq ha]

theorem frsEq_eq : ∀ {a b : List Fr}, frsEq a b = true → a = b
  | [], b, h => (List.isEmpty_iff.1 h).symm
  | _ :: _, [], h => nomatch h
  | f :: a, h :: b, e => by
    change (frEq f h && frsEq a b) = true at e
    rw [Bool.and_eq_true] at e
    rw [frEq_eq e.1, frsEq_eq e.2]

/-- The stream after a step: a suffix of the stream before, and, the stream left not empty, the same step with more
of the stream after it. -/
def Sim (X : List ℕ) (st st' : WS) (o : Option WS) : Prop :=
  (∃ l, st.I = l ++ st'.I) ∧ (st'.I ≠ [] → o = some { st' with I := st'.I ++ X })

theorem posEnd_sim {fr : List Fr} {fin : ℕ → Cur → Bool} {I : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {w : WS}
    (h : posEnd fr fin I cn cu ex = some w) (I' : List ℕ) :
    w.I = I ∧ posEnd fr fin I' cn cu ex = some { w with I := I' } := by
  obtain ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, k, s⟩ := cn
  dsimp only [posEnd] at h ⊢
  cases hb : (ex.noneB && fin k cu) <;> rw [hb] at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem runGo_sim (g : G) (q gq : ℕ) (si : SI) (c : Local.Ctx) (pp fs fr : List Fr) (fin : ℕ → Cur → Bool)
    (X : List ℕ) : ∀ (I : List ℕ) (cn : Cn) (cu : Cur) (ex : Ex) (w : WS),
      runGo g q gq si c pp fs fr fin I cn cu ex = some w →
        (∃ l, I = l ++ w.I) ∧
          (w.I ≠ [] → runGo g q gq si c pp fs fr fin (I ++ X) cn cu ex = some { w with I := w.I ++ X })
  | [], cn, cu, ex, w, h => by
    obtain ⟨hw, -⟩ := posEnd_sim (I := []) h []
    exact ⟨⟨[], by rw [hw]; rfl⟩, fun hn => absurd hw hn⟩
  | x :: xs, cn, cu, ex, w, h => by
    change kif (Nat.beq (fld x 5 1048576) q) (match one g q gq si c pp fs cn cu ex x with
      | some (cn', cu', ex') => runGo g q gq si c pp fs fr fin xs cn' cu' ex'
      | none => none) (posEnd fr fin (x :: xs) cn cu ex) = some w at h
    change (∃ l, x :: xs = l ++ w.I) ∧ (w.I ≠ [] → kif (Nat.beq (fld x 5 1048576) q)
      (match one g q gq si c pp fs cn cu ex x with
      | some (cn', cu', ex') => runGo g q gq si c pp fs fr fin (xs ++ X) cn' cu' ex'
      | none => none) (posEnd fr fin (x :: (xs ++ X)) cn cu ex) = some { w with I := w.I ++ X })
    cases hq : Nat.beq (fld x 5 1048576) q
    · rw [hq] at h
      obtain ⟨hw, h'⟩ := posEnd_sim h (x :: (xs ++ X))
      exact ⟨⟨[], by rw [hw]; rfl⟩, fun _ => by rw [h', hw]; rfl⟩
    · rw [hq] at h
      cases ho : one g q gq si c pp fs cn cu ex x with
      | none => rw [ho] at h; cases h
      | some t =>
        obtain ⟨cn', cu', ex'⟩ := t
        rw [ho] at h
        obtain ⟨⟨l, hl⟩, hs⟩ := runGo_sim g q gq si c pp fs fr fin X xs cn' cu' ex' w h
        exact ⟨⟨x :: l, by rw [hl, List.cons_append]⟩, fun hw => hs hw⟩

theorem stepWith_sim (g : G) (q gq : ℕ) (c : Local.Ctx) (si : SI) (cu : Cur) (fin : ℕ → Cur → Bool)
    (push : List Fr → List Fr) (X : List ℕ) {st st' : WS} (h : stepWith g q gq c si cu fin push st = some st') :
    Sim X st st' (stepWith g q gq c si cu fin push { st with I := st.I ++ X }) := by
  obtain ⟨I, fr, nW, nR, nF, nE, nA⟩ := st
  unfold stepWith at h ⊢
  dsimp only at h ⊢
  cases hp : popF c.t fr with
  | mk pp fs =>
    rw [hp] at h
    dsimp only at h ⊢
    cases ha : advance c fs with
    | none => rw [ha] at h; cases h
    | some fs' =>
      rw [ha] at h
      exact runGo_sim g q gq si c pp fs' (push fs') fin X I _ cu .none st' h

theorem step_sim (g : G) (X : List ℕ) {st st' : WS} {q : ℕ} {s : Stmt} {c : Local.Ctx}
    (h : step g st q s c = some st') : Sim X st st' (step g { st with I := st.I ++ X } q s c) := by
  cases s with
  | dispatch => cases h
  | ret vs =>
    dsimp only [step, stepStmt] at h ⊢
    split at h
    · revert h
      cases (Nat.beq (q + 1) c.e && Nat.beq c.a 0) <;> intro h
      · cases h
      · exact stepWith_sim _ _ _ _ _ _ _ _ X h
    · exact stepWith_sim _ _ _ _ _ _ _ _ X h
  | _ => exact stepWith_sim _ _ _ _ _ _ _ _ X h

/-- The steps' simulation: the stream after a suffix of the stream before, more of it after a stream left. -/
theorem simStep (g : G) (X : List ℕ) :
    Local.SimStep (step g) (fun a b => ∃ l, a.I = l ++ b.I)
        (fun a => a.I ≠ []) (fun a => { a with I := a.I ++ X }) where
  refl a := ⟨[], rfl⟩
  trans := fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ => ⟨l₁ ++ l₂, by rw [h₁, h₂, List.append_assoc]⟩
  good := fun ⟨l, h⟩ hb => by rw [h]; exact fun he => hb (List.append_eq_nil_iff.1 he).2
  sim h := step_sim g X h

theorem pieceOk_spec {g : G} {exit p p' : ℕ} {ss : List Stmt} {st st' : WS} {es : List ℕ}
    (hp : pieceOk g exit ss p st es p' st' = true) :
      Local.foldL (step g) ss (root exit) p st es = some (p', st', []) := by
  unfold pieceOk at hp
  cases hf : Local.foldL (step g) ss (root exit) p st es with
  | none => rw [hf] at hp; cases hp
  | some r =>
    obtain ⟨q, ⟨I, fr, mW, mR, mF, mE, mA, mP, mQ, mEQ⟩, e⟩ := r
    obtain ⟨I', fr', nW, nR, nF, nE, nA, nP, nQ, nEQ⟩ := st'
    rw [hf] at hp
    simp only [Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff, and_assoc] at hp
    obtain ⟨rfl, rfl, hfr, hI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hp
    rw [eqL_eq hI, frsEq_eq hfr]

/-- **A piece, then the stream after it**: a piece's walk that leaves the next piece's first item alone walks, from
the stream going on past it, to the same state with the stream left. -/
theorem foldL_glue {g : G} {exit p p' h : ℕ} {ss : List Stmt} {P Z es es' : List ℕ} {fr fr' : List Fr}
    {nW nR nF nE nA nP nQ nU nW' nR' nF' nE' nA' nP' nQ' nU' : ℕ}
    (hp : pieceOk g exit ss p (cut P fr nW nR nF nE nA nP nQ nU) es p'
      (cut [h] fr' nW' nR' nF' nE' nA' nP' nQ' nU') = true)
    (hz : Z.head? = some h) :
    Local.foldL (step g) ss (root exit) p (cut (P.dropLast ++ Z) fr nW nR nF nE nA nP nQ nU) (es ++ es') =
      some (p', cut Z fr' nW' nR' nF' nE' nA' nP' nQ' nU', es') := by
  obtain ⟨⟨l, hl⟩, hs⟩ := Local.foldL_sim (simStep g Z.tail) es' ss (pieceOk_spec hp)
  obtain ⟨t, rfl⟩ : ∃ t, Z = h :: t := by
    cases Z with
    | nil => cases hz
    | cons y t => cases hz; exact ⟨t, rfl⟩
  have hP : P = l ++ [h] := hl
  have := hs (List.cons_ne_nil h [])
  rw [hP, List.dropLast_concat]
  rw [hP] at this
  simp only [cut, List.tail_cons, List.append_assoc, List.singleton_append] at this ⊢
  exact this

/-- **A walk past a piece**: the walk from `p` over the statements `ss` from the `a`-th, a piece of `k` of them first,
is the walk from where the piece ends over those from the `a'`-th. -/
theorem walkOk_piece {g : G} {exit p p' h a k a' : ℕ} {ss : List Stmt} {P Q : List ℕ} {Ps : List (List ℕ)}
    {es es' : List ℕ} {fr fr' : List Fr} {nW nR nF nE nA nP nQ nU nW' nR' nF' nE' nA' nP' nQ' nU' : ℕ}
    (hp : pieceOk g exit ((ss.drop a).take k) p (cut P fr nW nR nF nE nA nP nQ nU) es p'
      (cut [h] fr' nW' nR' nF' nE' nA' nP' nQ' nU') = true)
    (hz : (glue (Q :: Ps)).head? = some h) (ha : a + k = a') :
    walkOk g (ss.drop a) exit p (cut (glue (P :: Q :: Ps)) fr nW nR nF nE nA nP nQ nU) (es ++ es') =
      walkOk g (ss.drop a') exit p' (cut (glue (Q :: Ps)) fr' nW' nR' nF' nE' nA' nP' nQ' nU') es' := by
  have hd : ss.drop a' = (ss.drop a).drop k := by rw [List.drop_drop, ← ha, Nat.add_comm]
  unfold walkOk walkFrom
  rw [hd, ← List.take_append_drop k (ss.drop a), Local.foldL_append, List.take_append_drop,
    show glue (P :: Q :: Ps) = P.dropLast ++ glue (Q :: Ps) from rfl, foldL_glue hp hz, Local.bindO_some]

/-- **A walk past a piece leaving no stream.** -/
theorem walkOk_piece_nil {g : G} {exit p p' a k a' : ℕ} {ss : List Stmt} {st st' : WS} {es es' : List ℕ}
    (hp : pieceOk g exit ((ss.drop a).take k) p st es p' st' = true) (ha : a + k = a') :
    walkOk g (ss.drop a) exit p st (es ++ es') = walkOk g (ss.drop a') exit p' st' es' := by
  have hd : ss.drop a' = (ss.drop a).drop k := by rw [List.drop_drop, ← ha, Nat.add_comm]
  unfold walkOk walkFrom
  rw [hd, ← List.take_append_drop k (ss.drop a), Local.foldL_append, List.take_append_drop,
    Local.foldL_ends es' (pieceOk_spec hp), Local.bindO_some, List.nil_append]

/-- A block at an arm of a selector, in two parts: each part's at the arm (`selL` statement by statement). -/
theorem selL_append (x r : ℕ) : ∀ a b : List Stmt, selL x r (a ++ b) = selL x r a ++ selL x r b
  | [], _ => rfl
  | s :: a, b => by
    rw [List.cons_append, show selL x r (s :: (a ++ b)) = selS x r s ++ selL x r (a ++ b) from rfl,
      show selL x r (s :: a) = selS x r s ++ selL x r a from rfl, selL_append x r a b, List.append_assoc]

/-! ### Pieces read from the body's chunks (the module doc's Pieces) -/

/-- **A walk past a piece of a chunk**: the walk over `F` of the chunk `L` from its `a`-th statement and the chunks
`R` after it, the piece the next `k` of `L`'s, is the walk from where the piece ends, `L` from its `a'`-th. -/
theorem walkOk_chunk {g : G} {F : List Stmt → List Stmt} (hF : ∀ a b, F (a ++ b) = F a ++ F b)
    {exit p p' h a k a' : ℕ} {L R : List Stmt} {P Q : List ℕ} {Ps : List (List ℕ)} {es es' : List ℕ}
    {fr fr' : List Fr} {nW nR nF nE nA nP nQ nU nW' nR' nF' nE' nA' nP' nQ' nU' : ℕ}
    (hp : pieceOk g exit (F ((L.drop a).take k)) p (cut P fr nW nR nF nE nA nP nQ nU) es p'
      (cut [h] fr' nW' nR' nF' nE' nA' nP' nQ' nU') = true)
    (hz : (glue (Q :: Ps)).head? = some h) (ha : a + k = a') :
    walkOk g (F (L.drop a ++ R)) exit p (cut (glue (P :: Q :: Ps)) fr nW nR nF nE nA nP nQ nU) (es ++ es') =
      walkOk g (F (L.drop a' ++ R)) exit p' (cut (glue (Q :: Ps)) fr' nW' nR' nF' nE' nA' nP' nQ' nU') es' := by
  have hd : L.drop a' = (L.drop a).drop k := by rw [List.drop_drop, ← ha, Nat.add_comm]
  have hs : L.drop a ++ R = (L.drop a).take k ++ ((L.drop a).drop k ++ R) := by
    rw [← List.append_assoc, List.take_append_drop]
  unfold walkOk walkFrom
  rw [hd, hs, hF ((L.drop a).take k), Local.foldL_append,
    show glue (P :: Q :: Ps) = P.dropLast ++ glue (Q :: Ps) from rfl, foldL_glue hp hz, Local.bindO_some]

/-- **A walk past a piece of a chunk leaving no stream** (`walkOk_chunk`). -/
theorem walkOk_chunk_nil {g : G} {F : List Stmt → List Stmt} (hF : ∀ a b, F (a ++ b) = F a ++ F b)
    {exit p p' a k a' : ℕ} {L R : List Stmt} {st st' : WS} {es es' : List ℕ}
    (hp : pieceOk g exit (F ((L.drop a).take k)) p st es p' st' = true) (ha : a + k = a') :
    walkOk g (F (L.drop a ++ R)) exit p st (es ++ es') = walkOk g (F (L.drop a' ++ R)) exit p' st' es' := by
  have hd : L.drop a' = (L.drop a).drop k := by rw [List.drop_drop, ← ha, Nat.add_comm]
  have hs : L.drop a ++ R = (L.drop a).take k ++ ((L.drop a).drop k ++ R) := by
    rw [← List.append_assoc, List.take_append_drop]
  unfold walkOk walkFrom
  rw [hd, hs, hF ((L.drop a).take k), Local.foldL_append, Local.foldL_ends es' (pieceOk_spec hp), Local.bindO_some,
    List.nil_append]

/-- **The next chunk**: past the end of the chunk `L`, the walk is the next chunk `M`'s from its start. -/
theorem walkOk_chunkNext {g : G} {F : List Stmt → List Stmt} {exit p a : ℕ} {L M R : List Stmt} {st : WS}
    {es : List ℕ} (hL : (L.drop a).isEmpty = true) :
    walkOk g (F (L.drop a ++ (M ++ R))) exit p st es = walkOk g (F (M.drop 0 ++ R)) exit p st es := by
  rw [List.isEmpty_iff.mp hL, List.nil_append, List.drop_zero]

/-- A body with no continuation listed in a branch is its statements. -/
theorem bodyC_nil (ss : List Stmt) : bodyC [] ss = ss := rfl

/-- The body a body with dispatches is walked as, no continuation listed in a branch: its dispatches as matches. -/
theorem bodyC_dispF (f : Fn) : bodyC [] (dispF f).body = dispL f.body := rfl

/-- The body a split arm's walk reads, no continuation listed in a branch: the function's at the arm. -/
theorem bodyC_selF (x r : ℕ) (f : Fn) : bodyC [] (selF x r f).body = selL x r f.body := rfl

/-- The walk from the body's start, as from its `0`-th statement. -/
theorem walkOk_drop0 (g : G) (ss : List Stmt) (exit p : ℕ) (st : WS) (es : List ℕ) :
    walkOk g ss exit p st es = walkOk g (ss.drop 0) exit p st es := rfl

/-- The last piece's stream. -/
theorem glue_one (P : List ℕ) : glue [P] = P := rfl

end

end LeanVM.Guest.CoreMode.HLoc
