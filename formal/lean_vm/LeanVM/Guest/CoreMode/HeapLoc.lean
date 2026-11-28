/-
  LeanVM.Guest.CoreMode.HeapLoc

  The heap check's lean items: each witness and each value's monomial checked on its own, against rows of packed
  tables live at the item's position, and a walk of the body's positions tying the items to its statements.
-/

module

public import LeanVM.Guest.CoreMode.HeapC
public import LeanVM.Guest.Local.Fold
public import LeanVM.Guest.Packed.Lanes

/-!
# Lean items of the heap check

The certificate of a function is a stream of **items** (one `ℕ` each) and a few **tables** (`HLoc.Tabs`), each a
lane vector (`LT`: chunks of `HLoc.chunk` lanes of 64 bits, the leaves of a binary tree), with their row counts. An item cites
table rows; its check (`HLoc.item`, context-free, a chunk of the stream by `HLoc.items`) reads only those rows. The
**walk** (`HLoc.walk`, over `Local.foldL`) visits the body's positions in pre-order and consumes the stream in order:
it ties each item to the statement at its position, defines the rows in order, and checks what an item cannot see
(the statement, the position's block, the branch conditions around it).

## Cells

A monomial (`CCell`) is one 64-bit number, its **cell**: `id * 2^32 + off`, where `id` interns its bases (`id = 0`:
no base, a constant) and `off < 2^32` is its offset. Bases ids are decoded by the tables `B` and `BE`: lane `id` of `B`
is `start * 256 + count`, and the bases are the `count` entries of `BE` from `start`, each `value * 2048 + exp`
(`value < 2^21`, `0 < exp < 2^11`), values ascending. The decoding is a definition, not a claim: `B` and `BE` need no
justification. A cell `< 2^32` is the constant `off`. A cell plus an offset `k` is the same `id` with `off + k`
(checked without carry; a bound plus or minus one is checked not to carry or borrow into the id). Bases id `0` decodes
to no base (`tabsOk`). Products are never computed: a product row of `M` states `C = A * B^S` on bases ids; every
row is justified by a merge walk (`prodsOk`). Products are cited by a value defined as a
product (kind 8) and an index point of a run (kind 5).

## Positions, scopes and rows

Positions are `Guest/Local/Pos.lean`'s (pre-order). Every item carries the position `p` of the statement it belongs
to. A row that can die carries a **scope** lane `lo + hi * 2^20 + b * 2^40`: live at `p` when `lo ≤ p < hi` (`live`);
`b` is the start of the block whose top level certified it. A row defined by the statement at `q` in the block
`[b, e)` has scope `(q + 1, e, b)` (`defSc`); a fact defined at `q` has `(q, e, b)` (`factSc`); a join row after the
branch at `t`, whose arms end at `fe`, in the block `[b, e)`, has `(fe, e, b)`; an entry row `(0, 2^20 - 1, 0)`
(`FULL`). A row means: on a path running a position in `[lo, hi)`, it holds there; and if the block `[b, hi)` runs
and falls through, it holds at its end.

Every row a check cites is below its table's count (`Tabs.n*`), and every row below the count is justified once:
`W`, `R`, `F`, `E`, `A` rows by the item that defines them, in order (the walk's counters, equal to the counts at the end;
an entry run of `R` by `preROk`, rows `0` to `|preR| - 1`); `P` rows by `preOk`; `M` rows by `prodsOk`. The decoding
tables `B`, `BE` need no count.

## Tables (lanes per row; the row's lanes are consecutive)

| table | lanes | fields | justified by |
| --- | --- | --- | --- |
| `W` write events | 2 | cell, scope | a load (kind 7), a join (16) |
| `P` preconditions | 1 | cell | `preOk`: row `k` is `sig.pre[k]` |
| `R` runs | 5 | base cell, stride, lower bound cell, upper bound cell, scope | `preROk` (entry), a heap hint (15), a join (16), a guarantee run (21) |
| `F` facts `a < b` | 3 | `a` cell, `b` cell, scope | kind 11 |
| `S` residuals `sub c R` | 3 | cell, run row, scope | none yet (`tabsOk`: `nS = 0`) |
| `M` products | 4 | `C` id, `A` id, `B` id, `S` | `prodsOk` |
| `E` environment rows | 3 | value, cell, scope | kinds 8, 9, 10, 13, 14 |
| `B` bases index | 1 | `start * 256 + count` | (decoding) |
| `BE` bases entries | 1 | `value * 2048 + exp` | (decoding) |
| `A` sums `d = a + b` | 2 | `pk3 d a b`, scope | an `add` (kind 24) |

## Item layout (bit offsets)

`kind` 0 (5 bits), `p` 5, `r1` 25, `r2` 45, `r3` 65, `r4` 85 (20 bits each), `c` 105, `J` 169, `X` 233 (64 bits
each), `lv` 297, `hv` 301 (4 bits each), `Y` 305 (64 bits), `Z` 369 (20 bits). `NONE = 2^20 - 1` is no row. Values packed in `c`: `pk2 a b = a + b * 2^21`,
`pk3 a b d = a + b * 2^21 + d * 2^42`, each value number below `2^21` (`pk2V`, `pk3V`).

## Item kinds

`item` checks the rows; `stmtItem` (the walk) checks the rest. `X` is the scope of the row an item defines.

| kind | name | `item` checks | the walk checks |
| --- | --- | --- | --- |
| 0 | `ev` | `W[r1]` live, cell `= c` | a witness of the read `c` |
| 1 | `pre` | `P[r1] = c` | idem |
| 2 | `runC` | `R[r1]` live, constant bounds, `c` in the run (`inRun`) | idem |
| 3 | `runFC` | `R[r1]`, `F[r2]` live, constant lower bound, `F = (k, R.hi)` with `k` constant, `c` in the run below `k + 1` | idem |
| 4 | `sub` | `S[r1]`, `R[r2]` live, `S = (c, r2)` | idem |
| 5 | `idx` | `R[r1]`, `F[r2]` live; `c = base * J^S` (`M[r3]`, offsets); `F[r2] = (J, R.hi)`; `R.lo` is `0` or `J`, or `F[r4] = (R.lo, J + 1)` | idem |
| 6 | `cov` | the run `Q = (c, r3, J, X)` inside `R[r1]` (bounds by `lv`, `hv`, below) | (calls, not yet) |
| 7 | `load` | the cell `c` is the pointer's cell `+ r3` (`ptrIs`: `E[r1]` live, of value `r2`; `r1 = NONE`: the base `r2` `+ r3`), or (`lv = 1`) the constant `r3`, or (`lv = 2`) nothing (a product, its factors next). `r4 ≠ NONE`: `W[r4] = (c, X)` | a `load d ptr r3`, `lv = 0`, `r2 = ptr`; `J = 1`: a witness of `c` follows; `J = 0`: not a read (`readWitT` none). Or bit `r3 - off` of a `log2Ceil` of heap bits, `lv = 0`, `J = 1`. At a call or a return, a signature cell at the site (`sigCell`): a precondition or own guarantee (`J = 1`, a witness follows), a callee's guarantee `post[Z]` (`J = 0`). `W[r4]` the next `W` row, `X = defSc`. At a loop's `ret`, `hv = 1` the exit slots, or an accumulated run's point (`hv = 0`) |
| 8 | `mul` | `E[r1] = (d, A * B, X)` (`M[r4]`, offsets added), `E[r2]`, `E[r3]` live, of values `a`, `b` (`c = pk3 d a b`) | a `mul d a b`; `E[r1]` the next `E` row |
| 9 | `copy` | `E[r1] = (d, E[r2].cell, X)`, `E[r2]` live of value `s` (`c = pk2 d s`) | a `copy` or `assertEq` of `d` and `s`, either way |
| 10 | `const` | `E[r1] = (J, c, X)`, `c < 2^32` | a `const J k`, `k = g^c` (`powOf`) |
| 11 | `fact` | `F[r1] = (a, b, X)`, sides by `lv` (below) | `lv` 0: `sig.term[r2]`; 1: residual `r2`, `lt`, on the path; 2: the path has arm `J` of `c`; `X = factSc` |
| 13 | `base` | `E[r1]`'s cell is its value's base, its scope `FULL` | `E[r1]` the next `E` row |
| 14 | `div` | `E[r1] = (q, E[r2].cell / E[r3].cell, X)`, `E[r3]` a constant at most `E[r2]`'s offset (`c = pk3 q d b`) | a `mul d q b` or `mul d b q` |
| 15 | `hint` | `R[r1] = (ptr cell + r3, 1, 0, J, X)`, ptr of value `c` as in kind 7 (`r2` its row) | a heap hint `(c, r3, J)`; `R[r1]` the next `R` row |
| 19 | `irun` | the run `(c, _, J, X)`: base `ptrIs` (`E[r1]`, value `Y % 2^21`, offset `r4`) or (`hv` odd) a product (its factors next), bounds sides (`side`: `E[r2]`/`E[r3]` of values `Y / 2^21 % 2^21`, `Y / 2^42`, or those constants) | a signature run at the site (`sigRun`): a precondition or own guarantee (`lv = 0`, a run witness of kind 6 after it), a callee's `postR[Z]` (`lv = 1`, its row of kind 21 after it), at a conditional call with the bounds the guard's sum's operands. At a loop's `ret`, `hv / 2 = 1` the exit slots |
| 20 | `iret` | `E[r1] = (J, c, X)`, `c` as kind 7 (`E[r2]`, value `Y`, offset `r3`; `lv = 1` the constant `r3`; `lv = 2` a product) | a callee's `retM[Z] = (j, m)`: `rets[j] = J`, `m` at the arguments; `E[r1]` the next `E` row |
| 21 | `rdef` | `R[r1] = (c, r3, J, X, Y)` | the run of the kind 19 before it, `R[r1]` the next `R` row, `Y = defSc` |
| 22 | `retm` | `E[r1]` live, of value `J` and cell `c`, `c` as kind 20 | the own `retM[k] = (j, m)` in order: `vs[j] = J`, `m` at the parameters |
| 23 | `fac` | `c = J * (E[r1].cell * g^X)^Z` (`M[r2] = (c, J, E[r1].cell, Z)` on ids, offsets added below `2^32`), `E[r1]` live of value `Y` | the next factor `(slot value Y, slot offset X, exponent Z)` of the product before it, `J` the product so far (from the constant `cc.off`), the last `c` the product |
| 24 | `add` | `A[r1] = (c, X)` | an `add d a b`, `c = pk3 d a b`; `A[r1]` the next `A` row |
| 25 | `sum` | `A[r1]` live, `= pk3 d a b` (`c`), `E[r2]` live of value `a`, cell `J`, `E[r3]` live of value `b`, cell `X` | at a conditional call on `d`, once: the operands' cells for its guarantee runs |
| 16 | `join` | `W[r1]` (`lv = 0`) or `R[r1]` (`lv = 1`) of scope `X` | after the branch at `J`, popped here: the next row; then a source per arm falling through |
| 17 | `src` | `W[r2]` or `R[r2]` the same as row `r1`, of scope `(_, e, a)` where `c = e + a * 2^20` | the next falling-through arm `[a, e)` of the join |

Fact sides (`lv` 0, 1): `F.a` is the constant `c` (`r3 = NONE`) or `E[r3]`'s cell, `E[r3]` live of value `c`; `F.b`
likewise from `r4`, `J`. Path facts (`lv` 2), `m = E[r3]`'s cell, `E[r3]` live of value `c`, arm `J`: `hv` 0
`(g^(J-1), m)`, 1 `(m, g^(J+1))`; `m = b * g^t` a single base, `t ≤ J`: 2 `(g^(J-t-1), b)`, 3 `(b, g^(J-t+1))`.

Coverage bounds (kind 6): lower `lv`: 0 `Q.lo = R.lo`; 1 both constant, `R.lo ≤ Q.lo`; 2 `Q.lo = R.lo + 1` and
`F[r2] = (R.lo, R.hi)`. Upper `hv`: 0 `Q.hi = R.hi`; 1 both constant, `Q.hi ≤ R.hi`; 2 `F[r4] = (Q.hi, R.hi)`; 3
`F[r4] = (Q.hi - 1, R.hi)`; 4 `F[r4] = (Q.hi, R.hi + 1)`; 5 `F[r4] = (k, R.hi)`, `k` constant, `Q.hi - 1 ≤ k`, `Q.hi`
constant.

## The walk

`Local.foldL (step g)` from the root context `⟨exit, NONE, 0⟩`. Its state (`WS`): the items left, the branch frames
(`Fr`, innermost first) and the counters of `W`, `R`, `F`, `E`, `A`. At position `q`, statement `s`, context `c`:

* **Frames.** The frames of branches the walk has left are popped (`popF`: those above the one at `c.t`), and the one
  at `c.t` enters its next nonempty arm when `c.a` changed (`Fr.enter`: the arms between are empty, passed, and mark
  the frame `emp`). Each frame on the stack is then an enclosing branch with the arm the walk is in: the path
  (`pathOf`: `zero x`/`nonzero x` for an `ite`'s arms, `arm x j` for a `match`'s, `x` the guard's value number).
  Each arm entered is recorded with its start, end and whether it falls through (no top-level `ret`).
* **Items at `q`.** Every item of position `q` is consumed in order (`run`), each by `stmtItem`: the joins of the
  frames popped here (a join needs no `emp` and every arm entered; its sources one per falling-through arm, latest
  first), facts, bases, then the statement's own items; a read's witness right after its read item.
* **Obligations.** A `load` with no load item is not a read (`readWitT` none); a `log2Ceil` of heap bits has a read
  item for each bit it reads; a call or a conditional call meets each of its callee's preconditions, points then runs,
  in order, and has no pointer precondition or ghost; a return meets each own guarantee point and run and `retM`
  entry, in order, and the other guarantees (`postP`, `postPR`, `postV`, `retEq`, `postQ`, `postN`, `postRN`) are
  empty (`fin`). The signature lists a statement consumes are cursors (`Cur`, `curOf`): the needed ones in order,
  the offered ones by increasing index `Z` (`skipTo`).
* **Calls.** A signature cell or run is instantiated at the site by its slots (`argSlot`: a precondition's are the
  arguments; `callSlot`: a guarantee's are the arguments, then the returned words, each through the callee's `retM`
  when it lists it, one argument shifted; `retSlot`: the own guarantees' are the parameters, then the returned
  words): one slot to the first power, shifted, or a constant (`sigCell`), or any monomial over slots as a product of
  its slots' cells (`sigCellX`, kind 23 per base); a run's bounds a slot or a constant (`sigIdx`). A callee's
  guarantees and returned words' monomials define rows only if the certificate wants them.
* **Conditional calls.** `callIf c f args` meets `f`'s preconditions at `args` (whatever `c`: stronger than needed);
  then, given the guard's sum `c = a + b` (kind 25, an `A` row from the `add`), it may define the rows of `f`'s
  guarantee runs whose bounds are the cells of `a` and `b`, either way: entered, `f` guarantees them; not entered,
  `a = b` and the run is empty.
* **Loops** (`okLoop`): the shape `loopShape` (the tail `callIf c f (i' :: ps)`, `i' = i·g`, `c = i' + end`, then
  `ret []`), and the `ret` checked as `tailC` (`loopRetItem`): each own guarantee at the parameters, or, the end
  `ei` being parameter `1` and the guarantee not over the counter (slot `0`), at the exit slots (`exitSlot`: the end
  replaced by `i'`); a run `[counter, end)` over a base not over the counter is accumulated, its point at the counter
  witnessed, the rest guaranteed by the tail call.
* **Branches.** An `ite` or a `match` pushes its frame (`push`).

At the entry (`tabsOk`): no `S` row, id `0` no base, `n < 2^20 - 1`, no `W` row `NONE`. At the end (`walk`): the arm ends all used, the
walk at `exit`, the frames left popped at `exit` with their joins, the stream used up, and the counters at the
tables' counts.

The entry points `okBody`, `okLoop` are `items T I` and the rest (`okBodyW`, `okLoopW`); a certificate checks its
items in chunks, each its own declaration (`items_append`): one kernel check grows superlinearly in its length.

Kernel cost: about 3 µs per reduction step, so each test below is written with as few steps as it can: fields and
lookups forced once with `natSeq`, counters built evaluated (`mkCn`), signature lists walked by cursors, recursors for
the merge walk, the stream and the frames, and every kind's check and every statement's walk its own small definition
(`dLoad`, …, `loadItem`, …, `facOne`, …): the kernel instantiates a definition's whole body at each use.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (natSeq PowTree Trie)

@[expose] public noncomputable section

/-! ## Tables and fields -/

/-- `k b`, `b` evaluated once. -/
def bseq {α : Type} (b : Bool) (k : Bool → α) : α := cond b (k true) (k false)

/-- Lanes per chunk of a table. -/
def chunk : ℕ := 32

/-- A table: chunks of `chunk` lanes as the leaves of a binary tree routed by the chunk index's low bits (an even
index left, as `k / 2`); a missing chunk a leaf `0`. -/
inductive LT where
  | leaf (m : ℕ)
  | node (l r : LT)

/-- Lane `i` (64 bits) of a table. -/
def lane (t : LT) (i : ℕ) : ℕ :=
  natSeq (Nat.mod i 32) fun j =>
  LT.rec (motive := fun _ => ℕ → ℕ) (fun m _ => Packed.lane m 64 j)
    (fun _ _ gl gr k => cond (Nat.beq (Nat.mod k 2) 0) (gl (Nat.div k 2)) (gr (Nat.div k 2))) t (Nat.div i 32)

/-- The tables of a function's items, and their row counts. -/
structure Tabs where
  W : LT
  P : LT
  R : LT
  F : LT
  S : LT
  M : LT
  E : LT
  B : LT
  BE : LT
  A : LT
  nW : ℕ
  nP : ℕ
  nR : ℕ
  nF : ℕ
  nS : ℕ
  nE : ℕ
  nM : ℕ
  nA : ℕ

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

/-- Fact row `f` is `(a, b)`, live at `p`. -/
def isF (T : Tabs) (f p a b : ℕ) : Bool :=
  Nat.blt f T.nF && Nat.beq (lane T.F (3 * f)) a && Nat.beq (lane T.F (3 * f + 1)) b && live (lane T.F (3 * f + 2)) p

/-- Environment row `r` is live at `p`, of value `v`. -/
def isE (T : Tabs) (r p v : ℕ) : Bool :=
  Nat.blt r T.nE && Nat.beq (lane T.E (3 * r)) v && live (lane T.E (3 * r + 2)) p

/-- Bases entry `j` of the bases `start * 256 + count`, or `2^52` (above every entry) past the end. -/
def entry (T : Tabs) (b j : ℕ) : ℕ :=
  cond (Nat.blt j (Nat.mod b 256)) (lane T.BE (Nat.add (Nat.div b 256) j)) 4503599627370496

/-- The `n` remaining entries of `C` (from `ic`) are those of `A` (from `ia`) merged with those of `B` (from `ib`),
`B`'s exponents times `S`; then `A` and `B` are exhausted. -/
def mergeGo (T : Tabs) (a b c S : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ ia ib => Nat.beq ia (Nat.mod a 256) && Nat.beq ib (Nat.mod b 256))
    (fun _ r ic ia ib => natSeq (entry T c ic) fun ce => natSeq (entry T a ia) fun ae =>
      natSeq (entry T b ib) fun be =>
      cond (Nat.beq (Nat.div ae 2048) (Nat.div ce 2048))
        (cond (Nat.beq (Nat.div be 2048) (Nat.div ce 2048))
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

/-- **Every product row**, each by its merge walk. -/
def prodsOk (T : Tabs) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun m r => r && mergeOk T m) T.nM

/-- Product row `m` is `(C, A, B, S)` on the bases of the cells `c`, `a`, `b`. -/
def isM (T : Tabs) (m c a b S : ℕ) : Bool :=
  Nat.blt m T.nM && Nat.beq (lane T.M (4 * m)) (Nat.div c 4294967296) && Nat.beq (lane T.M (4 * m + 1)) (Nat.div a 4294967296) &&
    Nat.beq (lane T.M (4 * m + 2)) (Nat.div b 4294967296) && Nat.beq (lane T.M (4 * m + 3)) S

/-- The cell `c` is the base `v` (exponent 1) shifted by `off`. -/
def isBase (T : Tabs) (c v off : ℕ) : Bool :=
  natSeq (lane T.B (Nat.div c 4294967296)) fun b =>
    Nat.beq (Nat.mod b 256) 1 && Nat.beq (lane T.BE (Nat.div b 256)) (Nat.add (Nat.mul v 2048) 1) &&
      Nat.beq (Nat.mod c 4294967296) off

/-- The cell `c` is the pointer of value `v` plus `off`: its environment row `r` live at `p`, or (`r = NONE`) its
base. -/
def ptrIs (T : Tabs) (p r v off c : ℕ) : Bool :=
  cond (Nat.beq r 1048575) (isBase T c v off) (isE T r p v && plus (lane T.E (3 * r + 1)) off c)

/-- A fact's side `f`: the constant `v` (`r = NONE`), or the cell of environment row `r`, live at `p`, of value `v`. -/
def side (T : Tabs) (p r v f : ℕ) : Bool :=
  cond (Nat.beq r 1048575) (Nat.blt v 4294967296 && Nat.beq f v) (isE T r p v && Nat.beq (lane T.E (3 * r + 1)) f)

/-- **A path fact** `(a, b)`: arm `j` of the selector of value `v`, environment row `r` (live at `p`); `hv` picks
the fact (the module doc). -/
def pathFact (T : Tabs) (p r v j hv a b : ℕ) : Bool :=
  natSeq (lane T.E (3 * r + 1)) fun m =>
  isE T r p v && Nat.blt (j + 1) 4294967296 &&
  cond (Nat.beq hv 0) (Nat.blt 0 j && Nat.beq a (j - 1) && Nat.beq b m)
  (cond (Nat.beq hv 1) (Nat.beq a m && Nat.beq b (j + 1))
  (natSeq (Nat.mod m 4294967296) fun t => natSeq (Nat.mul (Nat.div m 4294967296) 4294967296) fun bc =>
    natSeq (lane T.B (Nat.div m 4294967296)) fun bi =>
    Nat.ble t j && Nat.beq (Nat.mod bi 256) 1 && Nat.beq (Nat.mod (lane T.BE (Nat.div bi 256)) 2048) 1 &&
    cond (Nat.beq hv 2) (Nat.blt t j && Nat.beq a (j - t - 1) && Nat.beq b bc)
      (Nat.beq hv 3 && Nat.beq a bc && Nat.beq b (j - t + 1))))

/-! ## The items' checks -/

/-- Kinds 5 and 6: an item citing the run `R[r1]` (base `rb`, stride `rS`, bounds `rlo`, `rhi`). -/
def runItem (T : Tabs) (x k p r2 c rb rS rlo rhi : ℕ) : Bool :=
  natSeq (fld x 65 1048576) fun r3 => natSeq (fld x 85 1048576) fun r4 =>
  natSeq (fld x 169 18446744073709551616) fun J =>
  cond (Nat.beq k 5)
    (isM T r3 c rb J rS &&
      Nat.beq (Nat.mod c 4294967296) (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod J 4294967296))) &&
      isF T r2 p J rhi &&
      (Nat.beq rlo 0 || Nat.beq rlo J || (Nat.blt (Nat.mod J 4294967296) 4294967295 && isF T r4 p rlo (Nat.add J 1))))
    (natSeq (fld x 233 18446744073709551616) fun qh => natSeq (fld x 297 16) fun lv => natSeq (fld x 301 16) fun hv =>
      Nat.beq k 6 && Nat.beq c rb && Nat.beq r3 rS &&
      cond (Nat.beq lv 0) (Nat.beq J rlo) (cond (Nat.beq lv 1) (Nat.blt J 4294967296 && Nat.ble rlo J)
        (Nat.beq lv 2 && Nat.blt (Nat.mod rlo 4294967296) 4294967295 && Nat.beq J (Nat.add rlo 1) &&
          isF T r2 p rlo rhi)) &&
      cond (Nat.beq hv 0) (Nat.beq qh rhi) (cond (Nat.beq hv 1) (Nat.blt rhi 4294967296 && Nat.ble qh rhi)
        (cond (Nat.beq hv 2) (isF T r4 p qh rhi) (cond (Nat.beq hv 3) (Nat.ble 1 (Nat.mod qh 4294967296) && isF T r4 p (Nat.sub qh 1) rhi)
        (cond (Nat.beq hv 4) (Nat.blt (Nat.mod rhi 4294967296) 4294967295 && isF T r4 p qh (Nat.add rhi 1))
        (natSeq (lane T.F (3 * r4)) fun fa => Nat.beq hv 5 && Nat.blt r4 T.nF && Nat.blt qh 4294967296 &&
          Nat.blt fa 4294967296 && Nat.ble (Nat.sub qh 1) fa && Nat.beq (lane T.F (3 * r4 + 1)) rhi &&
          live (lane T.F (3 * r4 + 2)) p))))))

/-- Kinds 0 to 6: the witnesses. -/
def witItem (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  cond (Nat.beq k 0) (Nat.blt r1 T.nW && Nat.beq (lane T.W (2 * r1)) c && live (lane T.W (2 * r1 + 1)) p)
  (cond (Nat.beq k 1) (Nat.blt r1 T.nP && Nat.beq (lane T.P r1) c)
  (natSeq (fld x 45 1048576) fun r2 =>
  cond (Nat.beq k 4)
    (Nat.blt r1 T.nS && Nat.blt r2 T.nR && Nat.beq (lane T.S (3 * r1)) c && Nat.beq (lane T.S (3 * r1 + 1)) r2 &&
      live (lane T.S (3 * r1 + 2)) p && live (lane T.R (5 * r2 + 4)) p)
  (natSeq (lane T.R (5 * r1)) fun rb => natSeq (lane T.R (5 * r1 + 1)) fun rS =>
   natSeq (lane T.R (5 * r1 + 2)) fun rlo => natSeq (lane T.R (5 * r1 + 3)) fun rhi =>
   Nat.blt r1 T.nR && live (lane T.R (5 * r1 + 4)) p &&
   cond (Nat.beq k 2) (Nat.blt rlo 4294967296 && Nat.blt rhi 4294967296 && inRun c rb rS rlo rhi)
   (cond (Nat.beq k 3)
     (natSeq (lane T.F (3 * r2)) fun fa => Nat.blt r2 T.nF && Nat.blt rlo 4294967296 && Nat.blt fa 4294967296 &&
       Nat.beq (lane T.F (3 * r2 + 1)) rhi && live (lane T.F (3 * r2 + 2)) p && inRun c rb rS rlo (Nat.add fa 1))
     (runItem T x k p r2 c rb rS rlo rhi)))))

/-! Each kind's check its own definition: the kernel instantiates a definition's whole body at each use. -/

set_option linter.unusedVariables false in
/-- Kind 7. -/
def dLoad (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 85 1048576) fun r4 =>
    natSeq (fld x 297 16) (fun lv =>
      cond (Nat.beq lv 1) (Nat.blt r3 4294967296 && Nat.beq c r3) (Nat.beq lv 2 || ptrIs T p r1 r2 r3 c)) &&
    (Nat.beq r4 1048575 || (Nat.blt r4 T.nW && Nat.beq (lane T.W (2 * r4)) c && Nat.beq (lane T.W (2 * r4 + 1)) X))

set_option linter.unusedVariables false in
/-- Kind 8. -/
def dMul (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 85 1048576) fun r4 =>
    natSeq (lane T.E (3 * r1 + 1)) fun d => natSeq (lane T.E (3 * r2 + 1)) fun a => natSeq (lane T.E (3 * r3 + 1)) fun b =>
    Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
      isE T r2 p (Nat.mod (Nat.div c 2097152) 2097152) && isE T r3 p (Nat.div c 4398046511104) &&
      isM T r4 d a b 1 && Nat.beq (Nat.mod d 4294967296) (Nat.add (Nat.mod a 4294967296) (Nat.mod b 4294967296))

set_option linter.unusedVariables false in
/-- Kind 9. -/
def dCopy (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
    isE T r2 p (Nat.div c 2097152) && Nat.beq (lane T.E (3 * r1 + 1)) (lane T.E (3 * r2 + 1))

set_option linter.unusedVariables false in
/-- Kind 10. -/
def dConst (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.blt c 4294967296 &&
    Nat.beq (lane T.E (3 * r1 + 1)) c && Nat.beq (lane T.E (3 * r1)) (fld x 169 18446744073709551616)

set_option linter.unusedVariables false in
/-- Kind 11. -/
def dFact (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (lane T.F (3 * r1)) fun fa => natSeq (lane T.F (3 * r1 + 1)) fun fb =>
    natSeq (fld x 169 18446744073709551616) fun J =>
     Nat.blt r1 T.nF && Nat.beq (lane T.F (3 * r1 + 2)) X &&
     cond (Nat.beq (fld x 297 16) 2) (pathFact T p r3 c J (fld x 301 16) fa fb)
       (side T p r3 c fa && side T p (fld x 85 1048576) J fb)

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
  natSeq (fld x 305 18446744073709551616) fun Y => natSeq (fld x 85 1048576) fun r4 =>
    (Nat.beq (Nat.mod (fld x 301 16) 2) 1 || ptrIs T p r1 (Nat.mod Y 2097152) r4 c) && side T p r2 (Nat.mod (Nat.div Y 2097152) 2097152) (fld x 169 18446744073709551616) &&
      side T p r3 (Nat.div Y 4398046511104) X

set_option linter.unusedVariables false in
/-- Kinds 20 and 22. -/
def dRet (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun Y =>
    natSeq (fld x 297 16) (fun lv =>
      cond (Nat.beq lv 1) (Nat.blt r3 4294967296 && Nat.beq c r3) (Nat.beq lv 2 || ptrIs T p r2 Y r3 c)) &&
    Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1)) (fld x 169 18446744073709551616) && Nat.beq (lane T.E (3 * r1 + 1)) c &&
    cond (Nat.beq (Nat.mod x 32) 20) (Nat.beq (lane T.E (3 * r1 + 2)) X) (live (lane T.E (3 * r1 + 2)) p)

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
  cond (Nat.beq (fld x 297 16) 0) (Nat.blt r1 T.nW && Nat.beq (lane T.W (2 * r1 + 1)) X)
    (Nat.blt r1 T.nR && Nat.beq (lane T.R (5 * r1 + 4)) X)

set_option linter.unusedVariables false in
/-- Kind 17. -/
def dSrc (T : Tabs) (x p r1 c r2 r3 X : ℕ) : Bool :=
  cond (Nat.beq (fld x 297 16) 0)
    (Nat.blt r1 T.nW && Nat.blt r2 T.nW && Nat.beq (lane T.W (2 * r2)) (lane T.W (2 * r1)) &&
      Nat.beq (Nat.div (lane T.W (2 * r2 + 1)) 1048576) c)
    (Nat.blt r1 T.nR && Nat.blt r2 T.nR && Nat.beq (lane T.R (5 * r2)) (lane T.R (5 * r1)) &&
      Nat.beq (lane T.R (5 * r2 + 1)) (lane T.R (5 * r1 + 1)) && Nat.beq (lane T.R (5 * r2 + 2)) (lane T.R (5 * r1 + 2)) &&
      Nat.beq (lane T.R (5 * r2 + 3)) (lane T.R (5 * r1 + 3)) && Nat.beq (Nat.div (lane T.R (5 * r2 + 4)) 1048576) c)

/-- Kinds 7 to 25: reads, rows defined, joins. -/
def defItem (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 =>
  natSeq (fld x 233 18446744073709551616) fun X =>
  cond (Nat.beq k 7) (dLoad T x p r1 c r2 r3 X)
  (cond (Nat.beq k 8) (dMul T x p r1 c r2 r3 X)
  (cond (Nat.beq k 9) (dCopy T x p r1 c r2 r3 X)
  (cond (Nat.beq k 10) (dConst T x p r1 c r2 r3 X)
  (cond (Nat.beq k 11) (dFact T x p r1 c r2 r3 X)
  (cond (Nat.beq k 13) (dBase T x p r1 c r2 r3 X)
  (cond (Nat.beq k 14) (dDiv T x p r1 c r2 r3 X)
  (cond (Nat.beq k 15) (dHint T x p r1 c r2 r3 X)
  (cond (Nat.beq k 19) (dRun T x p r1 c r2 r3 X)
  (cond (Nat.beq k 20 || Nat.beq k 22) (dRet T x p r1 c r2 r3 X)
  (cond (Nat.beq k 21) (dRdef T x p r1 c r2 r3 X)
  (cond (Nat.beq k 23) (dFac T x p r1 c r2 r3 X)
  (cond (Nat.beq k 24) (dAdd T x p r1 c r2 r3 X)
  (cond (Nat.beq k 25) (dSum T x p r1 c r2 r3 X)
  (cond (Nat.beq k 16) (dJoin T x p r1 c r2 r3 X)
  (Nat.beq k 17 && dSrc T x p r1 c r2 r3 X)))))))))))))))

/-- **One item**, against the tables. -/
def item (T : Tabs) (x : ℕ) : Bool :=
  natSeq (Nat.mod x 32) fun k => natSeq (fld x 5 1048576) fun p => natSeq (fld x 25 1048576) fun r1 =>
  natSeq (fld x 105 18446744073709551616) fun c =>
  cond (Nat.blt k 7) (witItem T x k p r1 c) (defItem T x k p r1 c)

/-- Every item of a chunk of the stream. -/
def items (T : Tabs) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => cond (item T x) r false) L

/-! ## Entry rows -/

/-- Signature slot `b` as a value number: a parameter (`b < m`), else ghost `b - m` (`GB + b - m`, `b < m + gh`). -/
def slotV (m b : ℕ) : ℕ := cond (Nat.blt b m) b (Nat.add GB (Nat.sub b m))

/-- The bases entries of `BE` from `j` are `l`'s, slots as values (`slotV`, below `m + gh`). -/
def basesIs (T : Tabs) (m gh : ℕ) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun be _ r j => Nat.blt be.1 (Nat.add m gh) && Nat.blt 0 be.2 && Nat.blt be.2 2048 &&
      Nat.beq (lane T.BE j) (Nat.add (Nat.mul (slotV m be.1) 2048) be.2) && r (j + 1)) l

/-- The cell `c` is the signature cell `cc` at the slots (`slotV`). -/
def cellIs (T : Tabs) (m gh c : ℕ) (cc : CCell) : Bool :=
  natSeq (lane T.B (Nat.div c 4294967296)) fun bi =>
    Nat.beq (Nat.mod c 4294967296) cc.off && Nat.blt cc.off 4294967296 &&
      Nat.beq (Nat.mod bi 256) cc.bases.length && basesIs T m gh cc.bases (Nat.div bi 256)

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
  List.rec (motive := fun _ => ℕ → Bool → Option Fr) (fun _ _ => none)
    (fun arm rest r nx emp => List.rec (motive := fun _ => Option Fr) (r (nx + 1) true)
      (fun _ _ _ => some ⟨f.t, f.x, f.ite, rest, nx + 1, nx, a, f.pa, f.pe, (a, e, !endsRetR arm) :: f.arms, emp⟩) arm)
    f.rest f.nx f.emp

/-- The frames of the branches left (above the one at `t`), and the rest. -/
def popF (t : ℕ) (fs : List Fr) : List Fr × List Fr :=
  List.rec (motive := fun _ => List Fr × List Fr) ([], [])
    (fun f fs' r => cond (Nat.beq f.t t) ([], f :: fs') (f :: r.1, r.2)) fs

/-- The frame at `c.t` in its arm at `c.a`. -/
def advance (c : Local.Ctx) : List Fr → Option (List Fr)
  | [] => some []
  | f :: fs => cond (Nat.beq f.t c.t)
      (cond (Nat.beq f.a c.a) (some (f :: fs)) ((f.enter c.a c.e).map (· :: fs))) (some (f :: fs))

/-- **The branch conditions** of the frames. -/
def pathOf (fs : List Fr) : List CCond :=
  List.rec (motive := fun _ => List CCond) []
    (fun f _ r => match f.x with
      | some x => (cond f.ite (cond (Nat.beq f.j 0) (.zero x) (.nonzero x)) (.arm x f.j)) :: r
      | none => r) fs

/-- The frame of the branch at `t` among `fs`. -/
def frAt (t : ℕ) (fs : List Fr) : Option Fr :=
  List.rec (motive := fun _ => Option Fr) none (fun f _ r => cond (Nat.beq f.t t) (some f) r) fs

/-- Where the frame's arms end: its last arm's end. -/
def Fr.fe (f : Fr) : ℕ :=
  match f.arms with
  | [] => f.t + 1
  | (_, e, _) :: _ => e

/-- The arms left that fall through. -/
def ftArms (l : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × Bool) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × Bool)) [] (fun a l r => cond a.2.2 (a :: l) r) l

/-- What the walk reads; `lp` a loop helper's tail: its next counter's value and its end. -/
structure G where
  T : Tabs
  pows : PowTree
  rd : Trie (List (ℕ × ℕ × Wit))
  res : List CRes
  term : List (CIdx × CIdx)
  sigOf : String → HSig
  own : HSig
  m : ℕ
  ga : List (String × List ℕ × List CCell)
  lp : Option (ℕ × CIdx)

/-- The walk's state: the items left, the frames, the rows of `W`, `R`, `F`, `E`, `A` defined. -/
structure WS where
  I : List ℕ
  fr : List Fr
  nW : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ
  nA : ℕ

/-- The counters at a position, its statement's items seen (`k`), and a conditional call's sum (`s`: `0`, or
`1 + a + b * 2^64` for the operands' cells `a`, `b`). -/
structure Cn where
  nW : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ
  nA : ℕ
  k : ℕ
  s : ℕ

/-- Counters, every field evaluated (the kernel would otherwise carry them as growing terms). -/
def mkCn (nW nR nF nE nA k s : ℕ) : Cn :=
  natSeq nW fun nW => natSeq nR fun nR => natSeq nF fun nF => natSeq nE fun nE => natSeq nA fun nA =>
  natSeq k fun k => natSeq s fun s => ⟨nW, nR, nF, nE, nA, k, s⟩

/-- The next item of the statement. -/
def Cn.k1 (cn : Cn) : Cn := mkCn cn.nW cn.nR cn.nF cn.nE cn.nA (cn.k + 1) cn.s

/-- The next row of `W`. -/
def Cn.w1 (cn : Cn) : Cn := mkCn (cn.nW + 1) cn.nR cn.nF cn.nE cn.nA cn.k cn.s

/-- The next row of `R`. -/
def Cn.r1 (cn : Cn) : Cn := mkCn cn.nW (cn.nR + 1) cn.nF cn.nE cn.nA cn.k cn.s

/-- The next row of `F`. -/
def Cn.f1 (cn : Cn) : Cn := mkCn cn.nW cn.nR (cn.nF + 1) cn.nE cn.nA cn.k cn.s

/-- The next row of `E`. -/
def Cn.e1 (cn : Cn) : Cn := mkCn cn.nW cn.nR cn.nF (cn.nE + 1) cn.nA cn.k cn.s

/-- What the next item must be: anything, a witness of the cell `c`, the sources of join row `r` (table `lv`) in
these arms, a run witness, a guarantee run's row, or the factors `(value, offset, exponent)` of a product from `acc`
to `fin`, then `nx`. -/
inductive Ex where
  | none
  | wit (c : ℕ)
  | src (r lv : ℕ) (arms : List (ℕ × ℕ × Bool))
  | witR (c S lo hi : ℕ)
  | rdef (c S lo hi : ℕ)
  | fac (l : List (ℕ × ℕ × ℕ)) (acc fin : ℕ) (nx : Ex)

/-- After a join row or a source: the sources left, or none. -/
def srcEx (r lv : ℕ) (arms : List (ℕ × ℕ × Bool)) : Ex :=
  match ftArms arms with
  | [] => .none
  | l => .src r lv l

/-- An index of a fact's side: the constant `v` (`r = NONE`), or a value `v` (its row `r`). -/
def idxOk (r v : ℕ) : CIdx → Bool
  | .num n => Nat.beq r 1048575 && Nat.beq v n
  | .val w => !Nat.beq r 1048575 && Nat.beq v w
  | .mono _ => false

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
  cond (Nat.blt b m) (some (b, 0)) ((nth vs (b - m)).bind fun v => (vnum v).map fun n => (n, 0))

/-- A loop's exit slot `b`: the next counter `ip` for the end (slot `1`), else parameter `b`. -/
def exitSlot (m ip b : ℕ) : Option (ℕ × ℕ) :=
  cond (Nat.beq b 1) (some (ip, 0)) (cond (Nat.blt b m) (some (b, 0)) none)

/-- **A signature cell at a site**, the item's fields: a constant (`lv = 1`, offset `off`), or one slot to the first
power (`lv = 0`, the slot's value `v`, the offset plus the slot's). -/
def sigCell (sl : ℕ → Option (ℕ × ℕ)) (cc : CCell) (lv v off : ℕ) : Bool :=
  match cc.bases with
  | [] => Nat.beq lv 1 && Nat.beq off cc.off
  | [(b, 1)] => Nat.beq lv 0 && match sl b with
    | some (w, o) => Nat.beq v w && Nat.beq off (cc.off + o)
    | none => false
  | _ => false

/-- A signature cell's factors at a site: per base, its slot's value and offset, and its exponent. -/
def facsOf (sl : ℕ → Option (ℕ × ℕ)) (l : List (ℕ × ℕ)) : Option (List (ℕ × ℕ × ℕ)) :=
  List.rec (motive := fun _ => Option (List (ℕ × ℕ × ℕ))) (some [])
    (fun be _ r => match sl be.1, r with
      | some (v, o), some t => some ((v, o, be.2) :: t)
      | _, _ => none) l

/-- **A signature cell at a site, then `nx`**: `sigCell` (`lv` 0, 1), or (`lv = 2`) the cell `c` a product, its
factors (kind 23) next, from the constant `cc.off`. -/
def sigCellX (sl : ℕ → Option (ℕ × ℕ)) (cc : CCell) (lv v off c : ℕ) (nx : Ex) : Option Ex :=
  cond (Nat.beq lv 2)
    (cond (Nat.blt cc.off 4294967296)
      (match facsOf sl cc.bases with
      | some (f :: l) => some (.fac (f :: l) cc.off c nx)
      | _ => none) none)
    (cond (sigCell sl cc lv v off) (some nx) none)

/-- A signature index at a site: the constant `v` (row `NONE`), or a slot's value `v`. -/
def sigIdx (sl : ℕ → Option (ℕ × ℕ)) (i : CIdx) (r v : ℕ) : Bool :=
  match i with
  | .num n => Nat.beq r 1048575 && Nat.beq v n
  | .val b => !Nat.beq r 1048575 && match sl b with
    | some (w, 0) => Nat.beq v w
    | _ => false
  | .mono _ => false

/-- **A signature run at a site**, kind 19's fields, then `nx`: the bounds a slot or a constant, the base one slot
(`hv` even) or a product (`hv` odd, its factors next). -/
def sigRun (sl : ℕ → Option (ℕ × ℕ)) (q : CRun) (x : ℕ) (nx : Ex) : Option Ex :=
  natSeq (fld x 305 18446744073709551616) fun Y =>
  cond (sigIdx sl q.lo (fld x 45 1048576) (Nat.mod (Nat.div Y 2097152) 2097152) &&
      sigIdx sl q.hi (fld x 65 1048576) (Nat.div Y 4398046511104))
    (sigCellX sl q.base (cond (Nat.beq (Nat.mod (fld x 301 16) 2) 1) 2 0) (Nat.mod Y 2097152) (fld x 85 1048576)
      (fld x 105 18446744073709551616) nx) none

/-- **A statement's signature lists left**: the points and runs it needs, in order (`pa`, `ra`); the guarantee points,
runs and returned words' monomials it may define, by increasing index (`pb` from index `ib`, `rb` from `jb`, `mb` from
`kb`), or, at a return, the monomials it needs (`mb`). -/
structure Cur where
  pa : List CCell
  ra : List CRun
  pb : List CCell
  ib : ℕ
  rb : List CRun
  jb : ℕ
  mb : List (ℕ × CCell)
  kb : ℕ

/-- No list. -/
def Cur.e : Cur := ⟨[], [], [], 0, [], 0, [], 0⟩

/-- The lists of a statement: a call's (its callee's preconditions needed, its guarantees offered), a conditional
call's (its callee's preconditions, its guarantee runs), a return's (the own guarantees needed). -/
def curOf (g : G) (s : Stmt) : Cur :=
  match s with
  | .call f _ _ => match g.sigOf f with
    | G => ⟨G.pre, G.preR, G.post, 0, G.postR, 0, G.retM, 0⟩
  | .callIf _ f _ => match g.sigOf f with
    | G => ⟨G.pre, G.preR, [], 0, G.postR, 0, [], 0⟩
  | .ret _ => ⟨g.own.post, g.own.postR, [], 0, [], 0, g.own.retM, 0⟩
  | _ => Cur.e

/-- Entry `Z` of `l`, whose head is entry `i` (`i ≤ Z`), and the entries after it. -/
def skipTo {α : Type} (l : List α) (i Z : ℕ) : Option (α × List α) :=
  cond (Nat.ble i Z)
    (Nat.rec (motive := fun _ => List α → Option (α × List α))
      (fun l => match l with
        | a :: t => some (a, t)
        | [] => none)
      (fun _ r l => match l with
        | _ :: t => r t
        | [] => none) (Z - i) l) none

/-- **A needed point or run's items**: the next point of `pa` (kind 7, a witness after it), else the next run of `ra`
(kind 19, a run witness after it), at the slots `sl`. -/
def preItem (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) : Option (Cn × Cur × Ex) :=
  natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
  natSeq (fld x 233 18446744073709551616) fun X =>
  match cu.pa with
  | s :: pa => cond (Nat.beq k 7 && Nat.beq J 1 && Nat.beq (fld x 85 1048576) 1048575)
      ((sigCellX sl s (fld x 297 16) (fld x 45 1048576) (fld x 65 1048576) cc (.wit cc)).map
        fun e => (cn, ⟨pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb⟩, e)) none
  | [] => match cu.ra with
    | s :: ra => cond (Nat.beq k 19 && Nat.beq (fld x 297 16) 0)
        ((sigRun sl s x (.witR cc s.stride J X)).map fun e => (cn, ⟨[], ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb⟩, e))
        none
    | [] => none

/-- **A call's items**: its preconditions (`preItem`) in order; then any returned word's monomial (kind 20, the next `E`
row), guarantee point (kind 7, `J = 0`, the next `W` row) or guarantee run (kind 19, `lv = 1`, then its `R` row, kind
21), each by its index `Z`, increasing. -/
def callItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (args rets : List V) (retM : List (ℕ × CCell)) :
    Option (Cn × Cur × Ex) :=
  match cu.pa, cu.ra with
  | [], [] =>
    natSeq (fld x 25 1048576) fun r1 => natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 =>
    natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
    natSeq (fld x 233 18446744073709551616) fun X => natSeq (fld x 297 16) fun lv =>
    natSeq (fld x 369 1048576) fun Z =>
    cond (Nat.beq k 7)
      (match skipTo cu.pb cu.ib Z with
      | some (s, pb) => natSeq (fld x 85 1048576) fun r4 =>
        cond (Nat.beq J 0 && Nat.beq r4 cn.nW && Nat.beq X (defSc q c))
          ((sigCellX (callSlot args rets retM) s lv r2 r3 cc .none).map
            fun e => (cn.w1, ⟨[], [], pb, Z + 1, cu.rb, cu.jb, cu.mb, cu.kb⟩, e)) none
      | none => none)
    (cond (Nat.beq k 19)
      (match skipTo cu.rb cu.jb Z with
      | some (s, rb) => cond (Nat.beq lv 1)
          ((sigRun (callSlot args rets retM) s x (.rdef cc s.stride J X)).map
            fun e => (cn, ⟨[], [], cu.pb, cu.ib, rb, Z + 1, cu.mb, cu.kb⟩, e)) none
      | none => none)
    (cond (Nat.beq k 20)
      (match skipTo cu.mb cu.kb Z with
      | some ((j, s), mb) => match nth rets j with
        | some v => cond (Nat.beq r1 cn.nE && Nat.beq X (defSc q c) && vIs v J)
            ((sigCellX (argSlot args) s lv (fld x 305 18446744073709551616) r3 cc .none).map
              fun e => (cn.e1, ⟨[], [], cu.pb, cu.ib, cu.rb, cu.jb, mb, Z + 1⟩, e)) none
        | none => none
      | none => none) none))
  | _, _ => preItem (argSlot args) cn cu x k

/-- **A conditional call's items**: its preconditions (`preItem`) in order; then the guard's sum (kind 25: an `A` row
of the guard, the operands' cells `J`, `X`) and guarantee runs with those bounds, either way (kind 19, `lv = 1`, by
increasing index `Z`, then its `R` row, kind 21): where the call is not entered, the guard is `0`, the bounds one
word. -/
def callIfItem (cn : Cn) (cu : Cur) (x k : ℕ) (cv : V) (args : List V) : Option (Cn × Cur × Ex) :=
  match cu.pa, cu.ra with
  | [], [] =>
    natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
    natSeq (fld x 233 18446744073709551616) fun X =>
    cond (Nat.beq k 25)
      (cond (Nat.beq cn.s 0 && vIs cv (Nat.mod cc 2097152))
        (some (mkCn cn.nW cn.nR cn.nF cn.nE cn.nA cn.k (1 + J + X * 18446744073709551616), cu, .none)) none)
    (cond (Nat.beq k 19 && Nat.beq (fld x 297 16) 1 && !Nat.beq cn.s 0 &&
        (Nat.beq cn.s (1 + J + X * 18446744073709551616) || Nat.beq cn.s (1 + X + J * 18446744073709551616)))
      (natSeq (fld x 369 1048576) fun Z => match skipTo cu.rb cu.jb Z with
      | some (s, rb) => (sigRun (argSlot args) s x (.rdef cc s.stride J X)).map
          fun e => (cn, ⟨[], [], cu.pb, cu.ib, rb, Z + 1, cu.mb, cu.kb⟩, e)
      | none => none) none)
  | _, _ => preItem (argSlot args) cn cu x k

/-- **A return's items**, in order: each own guarantee point (kind 7, a witness after it), run (kind 19, a run witness
after it), and returned word's monomial (kind 22: the returned value's live row is `retM`'s cell at the parameters). -/
def retItem (cn : Cn) (cu : Cur) (x k : ℕ) (m : ℕ) (vs : List V) : Option (Cn × Cur × Ex) :=
  match cu.pa, cu.ra with
  | [], [] =>
    match cu.mb with
    | (j, s) :: mb => match nth vs j with
      | some v => cond (Nat.beq k 22 && vIs v (fld x 169 18446744073709551616))
          ((sigCellX (retSlot m []) s (fld x 297 16) (fld x 305 18446744073709551616) (fld x 65 1048576)
            (fld x 105 18446744073709551616) .none).map fun e => (cn, ⟨[], [], [], 0, [], 0, mb, 0⟩, e))
          none
      | none => none
    | [] => none
  | _, _ => preItem (retSlot m vs) cn cu x k

/-- **A loop helper's `ret []` after its tail call**, the next counter `ip`, the end `ei`: each own guarantee point
(kind 7, a witness after it) at the parameters (`hv = 0`) or, the end being parameter `1` and the cell not over the
counter, at the exit slots (`hv = 1`, `exitSlot`); each run (kind 19, a run witness after it) likewise (`hv / 2`), or,
`[counter, end)` over a base not over the counter, accumulated: its point at the counter (kind 7, a witness after it),
the rest from the tail call. -/
def loopRetItem (cn : Cn) (cu : Cur) (x k : ℕ) (m ip : ℕ) (ei : CIdx) : Option (Cn × Cur × Ex) :=
  natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
  natSeq (fld x 233 18446744073709551616) fun X => natSeq (fld x 297 16) fun lv => natSeq (fld x 301 16) fun hv =>
  bseq (CIdx.beq ei (.val 1)) fun ex =>
  bseq (Nat.beq k 7 && Nat.beq J 1 && Nat.beq (fld x 85 1048576) 1048575) fun pt =>
  match cu.pa with
  | s :: pa => cond (pt && (Nat.beq hv 0 || (Nat.beq hv 1 && ex && noSlot0 s)))
      ((sigCellX (cond (Nat.beq hv 0) (retSlot m []) (exitSlot m ip)) s lv (fld x 45 1048576) (fld x 65 1048576) cc
        (.wit cc)).map fun e => (cn, ⟨pa, cu.ra, [], 0, [], 0, [], 0⟩, e)) none
  | [] => match cu.ra with
    | s :: ra => cond (Nat.beq k 19)
        (cond (Nat.beq lv 0 && (Nat.beq (Nat.div hv 2) 0 || (Nat.beq (Nat.div hv 2) 1 && ex && noSlot0R s)))
          ((sigRun (cond (Nat.beq (Nat.div hv 2) 0) (retSlot m []) (exitSlot m ip)) s x (.witR cc s.stride J X)).map
            fun e => (cn, ⟨[], ra, [], 0, [], 0, [], 0⟩, e)) none)
        (cond (pt && Nat.beq hv 0 && CIdx.beq s.lo (.val 0) && CIdx.beq s.hi ei && noSlot0 s.base)
          ((sigCellX (retSlot m []) ⟨(0, s.stride) :: s.base.bases, s.base.off⟩ lv (fld x 45 1048576)
            (fld x 65 1048576) cc (.wit cc)).map fun e => (cn, ⟨[], ra, [], 0, [], 0, [], 0⟩, e)) none)
    | [] => none

/-- A `load d ptr off`'s item (kind 7, `lv = 0`): a read (`J = 1`, a witness next) or not (`readWitT` none), its `W`
row the next or none. -/
def loadItem (g : G) (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (d ptr : V) (off : ℕ) :
    Option (Cn × Cur × Ex) :=
  natSeq (fld x 85 1048576) fun r4 => natSeq (fld x 169 18446744073709551616) fun J =>
  cond (Nat.beq k 7 && Nat.beq cn.k 0 && Nat.beq (fld x 297 16) 0 && vIs ptr (fld x 45 1048576) &&
      Nat.beq (fld x 65 1048576) off && (Nat.beq J 1 || (Nat.beq J 0 && (readWitT g.rd d ptr off).isNone)))
    (cond (Nat.beq r4 1048575) (some (cn.k1, cu, cond (Nat.beq J 1) (.wit (fld x 105 18446744073709551616)) .none))
      (cond (Nat.beq r4 cn.nW && Nat.beq (fld x 233 18446744073709551616) (defSc q c))
        (some (mkCn (cn.nW + 1) cn.nR cn.nF cn.nE cn.nA (cn.k + 1) cn.s, cu,
          cond (Nat.beq J 1) (.wit (fld x 105 18446744073709551616)) .none)) none))
    none

/-- A `log2Ceil` of heap bits' next read item (kind 7, `lv = 0`, a witness next). -/
def bitItem (cn : Cn) (cu : Cur) (x k : ℕ) (ptr : V) (off len nbits : ℕ) : Option (Cn × Cur × Ex) :=
  cond (Nat.beq k 7 && Nat.blt cn.k (min nbits len) && Nat.beq (fld x 297 16) 0 && vIs ptr (fld x 45 1048576) &&
      Nat.beq (fld x 65 1048576) (off + cn.k) && Nat.beq (fld x 169 18446744073709551616) 1 &&
      Nat.beq (fld x 85 1048576) 1048575)
    (some (cn.k1, cu, .wit (fld x 105 18446744073709551616))) none

/-- A `mul d a b`'s item: a product (kind 8) or a quotient (kind 14), the next `E` row. -/
def mulItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (d a b : V) : Option (Cn × Cur × Ex) :=
  natSeq (fld x 105 18446744073709551616) fun cc =>
  cond (Nat.beq (fld x 25 1048576) cn.nE && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
      ((Nat.beq k 8 && pk3V d a b cc) || (Nat.beq k 14 && (pk3V a d b cc || pk3V b d a cc))))
    (some (cn.e1, cu, .none)) none

/-- A `copy` or `assertEq` of `a` and `b`'s item (kind 9), either way, the next `E` row. -/
def copyItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (a b : V) : Option (Cn × Cur × Ex) :=
  natSeq (fld x 105 18446744073709551616) fun cc =>
  cond (Nat.beq k 9 && Nat.beq (fld x 25 1048576) cn.nE && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
      (pk2V a b cc || pk2V b a cc))
    (some (cn.e1, cu, .none)) none

/-- A `const d e`'s item (kind 10), the next `E` row. -/
def constItem (g : G) (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (d : V) (e : LeanVM.Parameters.E) :
    Option (Cn × Cur × Ex) :=
  cond (Nat.beq k 10 && Nat.beq (fld x 25 1048576) cn.nE && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
      vIs d (fld x 169 18446744073709551616) && (match powOf g.pows e with
      | some n => Nat.beq n (fld x 105 18446744073709551616)
      | none => false))
    (some (cn.e1, cu, .none)) none

/-- An `add d a b`'s item (kind 24), at most one, the next `A` row. -/
def addItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (d a b : V) : Option (Cn × Cur × Ex) :=
  cond (Nat.beq k 24 && Nat.beq cn.k 0 && Nat.beq (fld x 25 1048576) cn.nA &&
      Nat.beq (fld x 233 18446744073709551616) (defSc q c) && pk3V d a b (fld x 105 18446744073709551616))
    (some (mkCn cn.nW cn.nR cn.nF cn.nE (cn.nA + 1) 1 cn.s, cu, .none)) none

/-- A heap hint's item (kind 15), the next `R` row. -/
def hintItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (h : Hint) : Option (Cn × Cur × Ex) :=
  match hintHeap h with
  | some (ptr, off, len) =>
    cond (Nat.beq k 15 && Nat.beq (fld x 25 1048576) cn.nR && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
        vIs ptr (fld x 105 18446744073709551616) && Nat.beq (fld x 65 1048576) off &&
        Nat.beq (fld x 169 18446744073709551616) len)
      (some (cn.r1, cu, .none)) none
  | none => none

/-- **The statement's items** (kinds 7, 8, 9, 10, 14, 15, 24, and a call's, a conditional call's, a return's): their
fields against the statement `s` at `q`, the row it defines the next one. Each case its own definition: the kernel
instantiates a definition's whole body at each use. -/
def stmtItem (g : G) (q : ℕ) (s : Stmt) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) : Option (Cn × Cur × Ex) :=
  match s with
  | .atom (.load d ptr off) => loadItem g q c cn cu x k d ptr off
  | .atom (.hint (.log2Ceil (.heap ptr off len) nbits _ _)) => bitItem cn cu x k ptr off len nbits
  | .atom (.mul d a b) => mulItem q c cn cu x k d a b
  | .atom (.copy d s0) => copyItem q c cn cu x k d s0
  | .atom (.assertEq a b) => copyItem q c cn cu x k a b
  | .atom (.const d e) => constItem g q c cn cu x k d e
  | .atom (.add d a b) => addItem q c cn cu x k d a b
  | .call f args rets => callItem q c cn cu x k args rets (g.sigOf f).retM
  | .callIf cv _ args => callIfItem cn cu x k cv args
  | .ret vs => match g.lp with
    | some (ip, ei) => loopRetItem cn cu x k g.m ip ei
    | none => retItem cn cu x k g.m vs
  | .atom (.hint h) => hintItem q c cn cu x k h
  | _ => none

/-- **A fact's justification** (kind 11, `lv`): a termination fact, a residual `lt` on the path, an arm of the path. -/
def factJ (g : G) (path : List CCond) (x : ℕ) : Bool :=
  natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 => natSeq (fld x 85 1048576) fun r4 =>
  natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
  natSeq (fld x 297 16) fun lv =>
  cond (Nat.beq lv 0)
    (match nth g.term r2 with
    | some (a, b) => idxOk r3 cc a && idxOk r4 J b
    | none => false)
  (cond (Nat.beq lv 1)
    (match nth g.res r2 with
    | some r => match unU path r with
      | some (.lt a b) => idxOk r3 cc a && idxOk r4 J b
      | _ => false
    | none => false)
    (Nat.beq lv 2 && path.any (CCond.beq (.arm cc J))))

/-- An item expected to define a guarantee run's row (kind 21), the run `(c0, S, lo, hi)`. -/
def rdefOne (q : ℕ) (c : Local.Ctx) (cn : Cn) (cu : Cur) (x k c0 S lo hi : ℕ) : Option (Cn × Cur × Ex) :=
  cond (Nat.beq k 21 && Nat.beq (fld x 25 1048576) cn.nR && Nat.beq (fld x 105 18446744073709551616) c0 &&
      Nat.beq (fld x 65 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi && Nat.beq (fld x 305 18446744073709551616) (defSc q c))
    (some (cn.r1, cu, .none)) none

/-- An item expected to be the next factor `(v, o, e)` of a product (kind 23), from `acc`, the rest `l'`, to `fin`. -/
def facOne (cn : Cn) (cu : Cur) (x k v o e acc fin : ℕ) (l' : List (ℕ × ℕ × ℕ)) (nx : Ex) : Option (Cn × Cur × Ex) :=
  cond (Nat.beq k 23 && Nat.beq (fld x 305 18446744073709551616) v && Nat.beq (fld x 233 18446744073709551616) o &&
      Nat.beq (fld x 369 1048576) e && Nat.beq (fld x 169 18446744073709551616) acc)
    (match l' with
    | [] => cond (Nat.beq (fld x 105 18446744073709551616) fin) (some (cn, cu, nx)) none
    | _ :: _ => natSeq (fld x 105 18446744073709551616) fun a => some (cn, cu, .fac l' a fin nx)) none

/-- An item expected to be a join's next source (kind 17). -/
def srcOne (cn : Cn) (cu : Cur) (x k r lv : ℕ) (arms : List (ℕ × ℕ × Bool)) : Option (Cn × Cur × Ex) :=
  match ftArms arms with
  | (a, e, _) :: l => cond (Nat.beq k 17 && Nat.beq (fld x 25 1048576) r && Nat.beq (fld x 297 16) lv &&
        Nat.beq (fld x 105 18446744073709551616) (e + a * 1048576)) (some (cn, cu, srcEx r lv l)) none
  | [] => none

/-- A join's row (kind 16) of the branch at `J` popped here. -/
def joinOne (pp : List Fr) (cn : Cn) (cu : Cur) (x r1 : ℕ) : Option (Cn × Cur × Ex) :=
  match frAt (fld x 169 18446744073709551616) pp with
  | some f =>
    natSeq (fld x 297 16) fun lv =>
    cond (!f.emp && f.rest.isEmpty &&
        Nat.beq (fld x 233 18446744073709551616) (f.fe + f.pe * 1048576 + f.pa * 1099511627776))
      (cond (Nat.beq lv 0) (cond (Nat.beq r1 cn.nW) (some (cn.w1, cu, srcEx r1 0 f.arms)) none)
        (cond (Nat.beq lv 1 && Nat.beq r1 cn.nR) (some (cn.r1, cu, srcEx r1 1 f.arms)) none))
      none
  | none => none

/-- An item where nothing is expected: a fact (kind 11), a base row (13), a join (16), or the statement's. -/
def freeOne (g : G) (q : ℕ) (s : Option Stmt) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (x k : ℕ) :
    Option (Cn × Cur × Ex) :=
  cond (Nat.beq k 11)
    (cond (Nat.beq (fld x 25 1048576) cn.nF && Nat.beq (fld x 233 18446744073709551616) (factSc q c) &&
        factJ g (pathOf fs) x)
      (some (cn.f1, cu, .none)) none)
  (cond (Nat.beq k 13)
    (cond (Nat.beq (fld x 25 1048576) cn.nE) (some (cn.e1, cu, .none)) none)
  (cond (Nat.beq k 16) (joinOne pp cn cu x (fld x 25 1048576))
  (match s with
  | some s => stmtItem g q s c cn cu x k
  | none => none)))

/-- **One item at `q`**, by its kind and what is expected: the counters, lists and expectation after it. -/
def one (g : G) (q : ℕ) (s : Option Stmt) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (ex : Ex) (x : ℕ) :
    Option (Cn × Cur × Ex) :=
  natSeq (Nat.mod x 32) fun k =>
  match ex with
  | .wit cw => cond (Nat.blt k 6 && Nat.beq (fld x 105 18446744073709551616) cw) (some (cn, cu, .none)) none
  | .witR c0 S lo hi => cond (Nat.beq k 6 && Nat.beq (fld x 105 18446744073709551616) c0 && Nat.beq (fld x 65 1048576) S &&
      Nat.beq (fld x 169 18446744073709551616) lo && Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, cu, .none)) none
  | .rdef c0 S lo hi => rdefOne q c cn cu x k c0 S lo hi
  | .fac l acc fin nx => match l with
    | (v, o, e) :: l' => facOne cn cu x k v o e acc fin l' nx
    | [] => none
  | .src r lv arms => srcOne cn cu x k r lv arms
  | .none => freeOne g q s c pp fs cn cu x k

/-- **The items of position `q`**, in order: the items left, the counters and lists; nothing expected at the end. -/
def run (g : G) (q : ℕ) (s : Option Stmt) (c : Local.Ctx) (pp fs : List Fr) (I : List ℕ) (cn : Cn) (cu : Cur) :
    Option (List ℕ × Cn × Cur) :=
  List.rec (motive := fun _ => Cn → Cur → Ex → Option (List ℕ × Cn × Cur))
    (fun cn cu ex => match ex with
      | .none => some ([], cn, cu)
      | _ => none)
    (fun x xs r cn cu ex => cond (Nat.beq (fld x 5 1048576) q)
      (match one g q s c pp fs cn cu ex x with
      | some (cn', cu', ex') => r cn' cu' ex'
      | none => none)
      (match ex with
      | .none => some (x :: xs, cn, cu)
      | _ => none)) I cn cu .none

/-- A call's obligations: no pointer precondition, no ghost (none named). -/
def callFin (G : HSig) : Bool :=
  G.preP.isEmpty && G.prePR.isEmpty && Nat.beq G.ghosts 0

/-- **A statement's obligations** after its items: a `load` with none not a read, every heap bit of a `log2Ceil`
read, the points and runs needed met, a call's and a conditional call's no pointer precondition or ghost, a return's
no other guarantee. -/
def fin (g : G) (s : Stmt) (k : ℕ) (cu : Cur) : Bool :=
  cu.pa.isEmpty && cu.ra.isEmpty &&
  match s with
  | .atom (.load d ptr off) => !Nat.beq k 0 || (readWitT g.rd d ptr off).isNone
  | .atom (.hint (.log2Ceil (.heap _ _ len) nbits _ _)) => Nat.beq k (min nbits len)
  | .call f args _ => callFin (g.sigOf f) && (gargsOf g.ga f args).isEmpty
  | .callIf _ f args => callFin (g.sigOf f) && (gargsOf g.ga f args).isEmpty
  | .ret _ => cu.mb.isEmpty && g.own.postP.isEmpty && g.own.postPR.isEmpty && g.own.postV.isEmpty &&
      g.own.retEq.isEmpty && g.own.postQ.isEmpty && g.own.postN.isEmpty && g.own.postRN.isEmpty
  | _ => true

/-- The frames after the statement at `q`: a branch's pushed. -/
def push (q : ℕ) (s : Stmt) (c : Local.Ctx) (fs : List Fr) : List Fr :=
  match s with
  | .ite x z n => ⟨q, vnum x, true, [z, n], 0, 0, 1048575, c.a, c.e, [], false⟩ :: fs
  | .match_ x arms => ⟨q, vnum x, false, arms, 0, 0, 1048575, c.a, c.e, [], false⟩ :: fs
  | _ => fs

/-- **The walk's step** at `q`: the frames popped and advanced, the items of `q`, the statement's obligations, its
frame. Dispatches are not yet walked. -/
def step (g : G) (st : WS) (q : ℕ) (s : Stmt) (c : Local.Ctx) : Option WS :=
  match s with
  | .dispatch .. => none
  | _ =>
    match popF c.t st.fr with
    | (pp, fs) => match advance c fs with
      | some fs => match run g q (some s) c pp fs st.I ⟨st.nW, st.nR, st.nF, st.nE, st.nA, 0, 0⟩ (curOf g s) with
        | some (I, cn, cu) => cond (fin g s cn.k cu) (some ⟨I, push q s c fs, cn.nW, cn.nR, cn.nF, cn.nE, cn.nA⟩) none
        | none => none
      | none => none

/-- **The walk of the block `ss`** from the state `st0`, root context `⟨exit, NONE, 0⟩`, the arm ends `ends`: the
arm ends used, the frames left popped at `exit` with their joins. The position the walk ends at (`sizeL ss`,
`Local.foldL_spec`) and the state after. -/
def walk (g : G) (ss : List Stmt) (exit : ℕ) (ends : List ℕ) (st0 : WS) : Option (ℕ × WS) :=
  match Local.foldL (step g) ss ⟨exit, 1048575, 0⟩ 0 st0 ends with
  | some (p, st, []) =>
    match run g exit none ⟨exit, 1048575, 0⟩ st.fr [] st.I ⟨st.nW, st.nR, st.nF, st.nE, st.nA, 0, 0⟩ Cur.e with
    | some (I, cn, _) => some (p, ⟨I, [], cn.nW, cn.nR, cn.nF, cn.nE, cn.nA⟩)
    | none => none
  | _ => none

/-- The walk's end: the stream used up, every row of `W`, `R`, `F`, `E`, `A` defined. -/
def done (T : Tabs) (st : WS) : Bool :=
  st.I.isEmpty && Nat.beq st.nW T.nW && Nat.beq st.nR T.nR && Nat.beq st.nF T.nF && Nat.beq st.nE T.nE &&
    Nat.beq st.nA T.nA

/-- **The tables' own checks**: no `S` row (none is justified yet), bases id `0` no base (a cell below `2^32` the
constant `off`), a body of `n < 2^20 - 1` positions (scopes' 20-bit lanes, `NONE` no position), and no `W` row
`NONE` (no row). -/
def tabsOk (T : Tabs) (n : ℕ) : Bool :=
  Nat.beq T.nS 0 && Nat.beq (Nat.mod (lane T.B 0) 256) 0 && Nat.blt n 1048575 && Nat.ble T.nW 1048575

/-- **The tables' entry checks** (`tabsOk`), the products, the preconditions' and entry runs' rows. -/
def entryOk (T : Tabs) (n m : ℕ) (H : HCert) : Bool :=
  tabsOk T n && prodsOk T && preOk T m H.sig.pre && preROk T m H.sig.ghosts H.sig.preR

theorem items_cons (T : Tabs) (x : ℕ) (a : List ℕ) : items T (x :: a) = (item T x && items T a) := by
  show cond (item T x) (items T a) false = _
  cases item T x <;> rfl

theorem items_append (T : Tabs) (a b : List ℕ) : items T (a ++ b) = (items T a && items T b) := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.cons_append, items_cons, items_cons, ih, Bool.and_assoc]

/-- **`okBody` but its items** (checked in chunks, `items_append`). -/
def okBodyW (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (n : ℕ)
    (ends : List ℕ) (I : List ℕ) : Bool :=
  natSeq f.params.length fun m =>
  paramsN f.params 0 && H.fas.isEmpty && H.dups.isEmpty && H.arms.isEmpty && H.sig.term.isEmpty &&
  entryOk T n m H &&
  H.readT.seq fun rd =>
  match walk ⟨T, pows, rd, H.res, H.sig.term, sigOf, H.sig, m, H.gargs, none⟩ f.body n ends
      ⟨I, [], 0, H.sig.preR.length, 0, 0, 0⟩ with
  | some (p, st) => Nat.beq p n && done T st
  | none => false

/-- **`okLoop` but its items**. -/
def okLoopW (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (n : ℕ)
    (ends : List ℕ) (I : List ℕ) : Bool :=
  natSeq f.params.length fun m =>
  paramsN f.params 0 && H.fas.isEmpty && H.dups.isEmpty && H.arms.isEmpty && H.sig.retM.isEmpty &&
  H.sig.postV.isEmpty && H.sig.retEq.isEmpty && H.sig.postQ.isEmpty && entryOk T n m H &&
  match H.sig.term, f.body.reverse with
  | [(.val 0, ei)], .ret [] :: .callIf _ _ (i' :: _) :: _ =>
    match endOf ei, vnum i' with
    | some endc, some ip => (loopShape f endc).isSome &&
      H.readT.seq fun rd =>
      match walk ⟨T, pows, rd, H.res, H.sig.term, sigOf, H.sig, m, H.gargs, some (ip, ei)⟩ f.body n ends
          ⟨I, [], 0, H.sig.preR.length, 0, 0, 0⟩ with
      | some (p, st) => Nat.beq p n && done T st
      | none => false
    | _, _ => false
  | _, _ => false

/-- **A body with calls and returns** (no dispatch, frame run cells at return, duplicated continuation or split): its
parameters `V.n 0, …`, its tables' entry checks, its items one by one, and the walk of the whole body to its end
`n`. -/
def okBody (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (n : ℕ)
    (ends : List ℕ) (I : List ℕ) : Bool :=
  items T I && okBodyW T pows sigOf f H n ends I

/-- **A loop helper** (`term = [(.val 0, ei)]`, its shape `loopShape`, its tail `callIf c f (i' :: _)` then `ret []`,
no returned word, word at return, equation or run at a word): its parameters, its tables' entry checks, its items one
by one, and the walk of the whole body to its end `n`, the `ret` by `loopRetItem` at the next counter `i'`. -/
def okLoop (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (n : ℕ)
    (ends : List ℕ) (I : List ℕ) : Bool :=
  items T I && okLoopW T pows sigOf f H n ends I

end

end LeanVM.Guest.CoreMode.HLoc
