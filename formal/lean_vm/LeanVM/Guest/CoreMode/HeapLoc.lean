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
`W`, `R`, `F`, `E` rows by the item that defines them, in order (the walk's counters, equal to the counts at the end;
an entry run of `R` by `preROk`, rows `0` to `|preR| - 1`); `P` rows by `preOk`; `M` rows by `prodsOk`. The decoding
tables `B`, `BE` need no count.

## Tables (lanes per row; the row's lanes are consecutive)

| table | lanes | fields | justified by |
| --- | --- | --- | --- |
| `W` write events | 2 | cell, scope | a load (kind 7), a join (16) |
| `P` preconditions | 1 | cell | `preOk`: row `k` is `sig.pre[k]` |
| `R` runs | 5 | base cell, stride, lower bound cell, upper bound cell, scope | `preROk` (entry), a heap hint (15), a join (16) |
| `F` facts `a < b` | 3 | `a` cell, `b` cell, scope | kind 11 |
| `S` residuals `sub c R` | 3 | cell, run row, scope | none yet (`tabsOk`: `nS = 0`) |
| `M` products | 4 | `C` id, `A` id, `B` id, `S` | `prodsOk` |
| `E` environment rows | 3 | value, cell, scope | kinds 8, 9, 10, 13, 14 |
| `B` bases index | 1 | `start * 256 + count` | (decoding) |
| `BE` bases entries | 1 | `value * 2048 + exp` | (decoding) |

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
| 7 | `load` | the cell `c` is the pointer's cell `+ r3` (`ptrIs`: `E[r1]` live, of value `r2`; `r1 = NONE`: the base `r2` `+ r3`), or (`lv = 1`) the constant `r3`. `r4 ≠ NONE`: `W[r4] = (c, X)` | a `load d ptr r3`, `lv = 0`, `r2 = ptr`; `J = 1`: a witness of `c` follows; `J = 0`: not a read (`readWitT` none). Or bit `r3 - off` of a `log2Ceil` of heap bits, `lv = 0`, `J = 1`. At a call or a return, a signature cell at the site (`sigCell`): a precondition or own guarantee (`J = 1`, a witness follows), a callee's guarantee `post[Z]` (`J = 0`). `W[r4]` the next `W` row, `X = defSc` |
| 8 | `mul` | `E[r1] = (d, A * B, X)` (`M[r4]`, offsets added), `E[r2]`, `E[r3]` live, of values `a`, `b` (`c = pk3 d a b`) | a `mul d a b`; `E[r1]` the next `E` row |
| 9 | `copy` | `E[r1] = (d, E[r2].cell, X)`, `E[r2]` live of value `s` (`c = pk2 d s`) | a `copy` or `assertEq` of `d` and `s`, either way |
| 10 | `const` | `E[r1] = (J, c, X)`, `c < 2^32` | a `const J k`, `k = g^c` (`powOf`) |
| 11 | `fact` | `F[r1] = (a, b, X)`, sides by `lv` (below) | `lv` 0: `sig.term[r2]`; 1: residual `r2`, `lt`, on the path; 2: the path has arm `J` of `c`; `X = factSc` |
| 13 | `base` | `E[r1]`'s cell is its value's base, its scope `FULL` | `E[r1]` the next `E` row |
| 14 | `div` | `E[r1] = (q, E[r2].cell / E[r3].cell, X)`, `E[r3]` a constant at most `E[r2]`'s offset (`c = pk3 q d b`) | a `mul d q b` or `mul d b q` |
| 15 | `hint` | `R[r1] = (ptr cell + r3, 1, 0, J, X)`, ptr of value `c` as in kind 7 (`r2` its row) | a heap hint `(c, r3, J)`; `R[r1]` the next `R` row |
| 19 | `irun` | the run `(c, _, J, X)`: base `ptrIs` (`E[r1]`, value `Y % 2^21`, offset `r4`), bounds sides (`side`: `E[r2]`/`E[r3]` of values `Y / 2^21 % 2^21`, `Y / 2^42`, or those constants) | a signature run at the site (`sigRun`): a precondition or own guarantee (`lv = 0`, a run witness of kind 6 after it), a callee's `postR[Z]` (`lv = 1`, its row of kind 21 after it) |
| 20 | `iret` | `E[r1] = (J, c, X)`, `c` as kind 7 (`E[r2]`, value `Y`, offset `r3`; `lv = 1` the constant `r3`) | a callee's `retM[Z] = (j, m)`: `rets[j] = J`, `m` at the arguments; `E[r1]` the next `E` row |
| 21 | `rdef` | `R[r1] = (c, r3, J, X, Y)` | the run of the kind 19 before it, `R[r1]` the next `R` row, `Y = defSc` |
| 22 | `retm` | `E[r1]` live, of value `J` and cell `c`, `c` as kind 20 | the own `retM[k] = (j, m)` in order: `vs[j] = J`, `m` at the parameters |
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
(`Fr`, innermost first) and the counters of `W`, `R`, `F`, `E`. At position `q`, statement `s`, context `c`:

* **Frames.** The frames of branches the walk has left are popped (`popF`: those above the one at `c.t`), and the one
  at `c.t` enters its next nonempty arm when `c.a` changed (`Fr.enter`: the arms between are empty, passed, and mark
  the frame `emp`). Each frame on the stack is then an enclosing branch with the arm the walk is in: the path
  (`pathOf`: `zero x`/`nonzero x` for an `ite`'s arms, `arm x j` for a `match`'s, `x` the guard's value number).
  Each arm entered is recorded with its start, end and whether it falls through (no top-level `ret`).
* **Items at `q`.** Every item of position `q` is consumed in order (`run`), each by `stmtItem`: the joins of the
  frames popped here (a join needs no `emp` and every arm entered; its sources one per falling-through arm, latest
  first), facts, bases, then the statement's own items; a read's witness right after its read item.
* **Obligations.** A `load` with no load item is not a read (`readWitT` none); a `log2Ceil` of heap bits has a read
  item for each bit it reads; a call meets each of its callee's preconditions, points then runs, in order, and has no
  pointer precondition or ghost; a return meets each own guarantee point and run and `retM` entry, in order, and the
  other guarantees (`postP`, `postPR`, `postV`, `retEq`, `postQ`, `postN`, `postRN`) are empty (`fin`).
* **Calls.** A signature cell or run is instantiated at the site by its slots (`argSlot`: a precondition's are the
  arguments; `callSlot`: a guarantee's are the arguments, then the returned words, each through the callee's `retM`
  when it lists it, one argument shifted; `retSlot`: the own guarantees' are the parameters, then the returned
  words): one slot to the first power, shifted, or a constant (`sigCell`); a run's bounds a slot or a constant
  (`sigIdx`). A callee's guarantees and returned words' monomials define rows only if the certificate wants them.
* **Branches.** An `ite` or a `match` pushes its frame (`push`).

At the entry (`tabsOk`): no `S` row, id `0` no base, `n < 2^20 - 1`. At the end (`walk`): the arm ends all used, the walk at `exit`, the frames left popped at `exit` with their joins, the
stream used up, and the counters at the tables' counts.

Kernel cost: about 3 µs per reduction step, so each test below is written with as few steps as it can: fields and
lookups forced once with `natSeq`, recursors for the merge walk, the stream and the frames.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core
open LeanVM.Guest.Exec (natSeq PowTree Trie)

@[expose] public noncomputable section

/-! ## Tables and fields -/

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
  nW : ℕ
  nP : ℕ
  nR : ℕ
  nF : ℕ
  nS : ℕ
  nE : ℕ
  nM : ℕ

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

/-- Kinds 7 to 17: reads, rows defined, joins. -/
def defItem (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 =>
  natSeq (fld x 233 18446744073709551616) fun X =>
  cond (Nat.beq k 7)
    (natSeq (fld x 85 1048576) fun r4 =>
      cond (Nat.beq (fld x 297 16) 1) (Nat.blt r3 4294967296 && Nat.beq c r3) (ptrIs T p r1 r2 r3 c) &&
      (Nat.beq r4 1048575 || (Nat.blt r4 T.nW && Nat.beq (lane T.W (2 * r4)) c && Nat.beq (lane T.W (2 * r4 + 1)) X)))
  (cond (Nat.beq k 8)
    (natSeq (fld x 85 1048576) fun r4 =>
      natSeq (lane T.E (3 * r1 + 1)) fun d => natSeq (lane T.E (3 * r2 + 1)) fun a => natSeq (lane T.E (3 * r3 + 1)) fun b =>
      Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
        isE T r2 p (Nat.mod (Nat.div c 2097152) 2097152) && isE T r3 p (Nat.div c 4398046511104) &&
        isM T r4 d a b 1 && Nat.beq (Nat.mod d 4294967296) (Nat.add (Nat.mod a 4294967296) (Nat.mod b 4294967296)))
  (cond (Nat.beq k 9)
    (Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
      isE T r2 p (Nat.div c 2097152) && Nat.beq (lane T.E (3 * r1 + 1)) (lane T.E (3 * r2 + 1)))
  (cond (Nat.beq k 10)
    (Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.blt c 4294967296 &&
      Nat.beq (lane T.E (3 * r1 + 1)) c && Nat.beq (lane T.E (3 * r1)) (fld x 169 18446744073709551616))
  (cond (Nat.beq k 11)
    (natSeq (lane T.F (3 * r1)) fun fa => natSeq (lane T.F (3 * r1 + 1)) fun fb =>
     natSeq (fld x 169 18446744073709551616) fun J =>
      Nat.blt r1 T.nF && Nat.beq (lane T.F (3 * r1 + 2)) X &&
      cond (Nat.beq (fld x 297 16) 2) (pathFact T p r3 c J (fld x 301 16) fa fb)
        (side T p r3 c fa && side T p (fld x 85 1048576) J fb))
  (cond (Nat.beq k 13) (Nat.blt r1 T.nE && isBase T (lane T.E (3 * r1 + 1)) (lane T.E (3 * r1)) 0 &&
    Nat.beq (lane T.E (3 * r1 + 2)) FULL)
  (cond (Nat.beq k 14)
    (natSeq (lane T.E (3 * r3 + 1)) fun b =>
      Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1 + 2)) X && Nat.beq (lane T.E (3 * r1)) (Nat.mod c 2097152) &&
      isE T r2 p (Nat.mod (Nat.div c 2097152) 2097152) && isE T r3 p (Nat.div c 4398046511104) &&
      Nat.blt b 4294967296 && plus (lane T.E (3 * r1 + 1)) b (lane T.E (3 * r2 + 1)))
  (cond (Nat.beq k 15)
    (Nat.blt r1 T.nR && ptrIs T p r2 c r3 (lane T.R (5 * r1)) && Nat.beq (lane T.R (5 * r1 + 1)) 1 &&
      Nat.beq (lane T.R (5 * r1 + 2)) 0 && natSeq (fld x 169 18446744073709551616) (fun J =>
      Nat.blt J 4294967296 && Nat.beq (lane T.R (5 * r1 + 3)) J) && Nat.beq (lane T.R (5 * r1 + 4)) X)
  (cond (Nat.beq k 19)
    (natSeq (fld x 305 18446744073709551616) fun Y => natSeq (fld x 85 1048576) fun r4 =>
      ptrIs T p r1 (Nat.mod Y 2097152) r4 c && side T p r2 (Nat.mod (Nat.div Y 2097152) 2097152) (fld x 169 18446744073709551616) &&
        side T p r3 (Nat.div Y 4398046511104) X)
  (cond (Nat.beq k 20 || Nat.beq k 22)
    (natSeq (fld x 305 18446744073709551616) fun Y =>
      cond (Nat.beq (fld x 297 16) 1) (Nat.blt r3 4294967296 && Nat.beq c r3) (ptrIs T p r2 Y r3 c) &&
      Nat.blt r1 T.nE && Nat.beq (lane T.E (3 * r1)) (fld x 169 18446744073709551616) && Nat.beq (lane T.E (3 * r1 + 1)) c &&
      cond (Nat.beq k 20) (Nat.beq (lane T.E (3 * r1 + 2)) X) (live (lane T.E (3 * r1 + 2)) p))
  (cond (Nat.beq k 21)
    (Nat.blt r1 T.nR && Nat.beq (lane T.R (5 * r1)) c && Nat.beq (lane T.R (5 * r1 + 1)) r3 &&
      Nat.beq (lane T.R (5 * r1 + 2)) (fld x 169 18446744073709551616) && Nat.beq (lane T.R (5 * r1 + 3)) X &&
      Nat.beq (lane T.R (5 * r1 + 4)) (fld x 305 18446744073709551616))
  (cond (Nat.beq k 16)
    (cond (Nat.beq (fld x 297 16) 0) (Nat.blt r1 T.nW && Nat.beq (lane T.W (2 * r1 + 1)) X)
      (Nat.blt r1 T.nR && Nat.beq (lane T.R (5 * r1 + 4)) X))
  (Nat.beq k 17 &&
    cond (Nat.beq (fld x 297 16) 0)
      (Nat.blt r1 T.nW && Nat.blt r2 T.nW && Nat.beq (lane T.W (2 * r2)) (lane T.W (2 * r1)) &&
        Nat.beq (Nat.div (lane T.W (2 * r2 + 1)) 1048576) c)
      (Nat.blt r1 T.nR && Nat.blt r2 T.nR && Nat.beq (lane T.R (5 * r2)) (lane T.R (5 * r1)) &&
        Nat.beq (lane T.R (5 * r2 + 1)) (lane T.R (5 * r1 + 1)) && Nat.beq (lane T.R (5 * r2 + 2)) (lane T.R (5 * r1 + 2)) &&
        Nat.beq (lane T.R (5 * r2 + 3)) (lane T.R (5 * r1 + 3)) && Nat.beq (Nat.div (lane T.R (5 * r2 + 4)) 1048576) c)))))))))))))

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

/-- What the walk reads. -/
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

/-- The walk's state: the items left, the frames, the rows of `W`, `R`, `F`, `E` defined. -/
structure WS where
  I : List ℕ
  fr : List Fr
  nW : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ

/-- The counters at a position, and its statement's items seen. -/
structure Cn where
  nW : ℕ
  nR : ℕ
  nF : ℕ
  nE : ℕ
  k : ℕ

/-- What the next item must be: anything, a witness of the cell `c`, or the sources of join row `r` (table `lv`) in
these arms. -/
inductive Ex where
  | none
  | wit (c : ℕ)
  | src (r lv : ℕ) (arms : List (ℕ × ℕ × Bool))
  | witR (c S lo hi : ℕ)
  | rdef (c S lo hi : ℕ)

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

/-- **A signature cell at a site**, the item's fields: a constant (`lv = 1`, offset `off`), or one slot to the first
power (`lv = 0`, the slot's value `v`, the offset plus the slot's). -/
def sigCell (sl : ℕ → Option (ℕ × ℕ)) (cc : CCell) (lv v off : ℕ) : Bool :=
  match cc.bases with
  | [] => Nat.beq lv 1 && Nat.beq off cc.off
  | [(b, 1)] => Nat.beq lv 0 && match sl b with
    | some (w, o) => Nat.beq v w && Nat.beq off (cc.off + o)
    | none => false
  | _ => false

/-- A signature index at a site: the constant `v` (row `NONE`), or a slot's value `v`. -/
def sigIdx (sl : ℕ → Option (ℕ × ℕ)) (i : CIdx) (r v : ℕ) : Bool :=
  match i with
  | .num n => Nat.beq r 1048575 && Nat.beq v n
  | .val b => !Nat.beq r 1048575 && match sl b with
    | some (w, 0) => Nat.beq v w
    | _ => false
  | .mono _ => false

/-- A signature run at a site, kind 19's fields (the base a slot, `lv` the item's pre/post flag). -/
def sigRun (sl : ℕ → Option (ℕ × ℕ)) (q : CRun) (x : ℕ) : Bool :=
  natSeq (fld x 305 18446744073709551616) fun Y =>
  sigCell sl q.base 0 (Nat.mod Y 2097152) (fld x 85 1048576) &&
    sigIdx sl q.lo (fld x 45 1048576) (Nat.mod (Nat.div Y 2097152) 2097152) &&
    sigIdx sl q.hi (fld x 65 1048576) (Nat.div Y 4398046511104)

/-- **A call's items**: each precondition point (kind 7, a witness after it), then each precondition run (kind 19, a
run witness after it), in order; then any guarantee point (kind 7, `J = 0`, the next `W` row), guarantee run (kind
19, `lv = 1`, then its `R` row, kind 21) or returned word's monomial (kind 20, the next `E` row), each by its index
`Z`. -/
def callItem (q : ℕ) (c : Local.Ctx) (cn : Cn) (x k : ℕ) (G : HSig) (args rets : List V) :
    Option (Cn × Ex) :=
  natSeq (fld x 25 1048576) fun r1 => natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 =>
  natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
  natSeq (fld x 233 18446744073709551616) fun X => natSeq (fld x 297 16) fun lv =>
  natSeq (fld x 369 1048576) fun Z => natSeq G.pre.length fun np =>
  cond (Nat.blt cn.k np)
    (match nth G.pre cn.k with
    | some s => cond (Nat.beq k 7 && Nat.beq J 1 && Nat.beq (fld x 85 1048576) 1048575 &&
          sigCell (argSlot args) s lv r2 r3)
        (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, cn.k + 1⟩, .wit cc)) none
    | none => none)
  (match nth G.preR (cn.k - np) with
  | some s => cond (Nat.beq k 19 && Nat.beq lv 0 && sigRun (argSlot args) s x)
      (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, cn.k + 1⟩, .witR cc s.stride J X)) none
  | none =>
    cond (Nat.beq k 7)
      (match nth G.post Z with
      | some s => natSeq (fld x 85 1048576) fun r4 =>
        cond (Nat.beq J 0 && Nat.beq r4 cn.nW && Nat.beq X (defSc q c) &&
            sigCell (callSlot args rets G.retM) s lv r2 r3)
          (some (⟨cn.nW + 1, cn.nR, cn.nF, cn.nE, cn.k⟩, .none)) none
      | none => none)
    (cond (Nat.beq k 19)
      (match nth G.postR Z with
      | some s => cond (Nat.beq lv 1 && sigRun (callSlot args rets G.retM) s x)
          (some (cn, .rdef cc s.stride J X)) none
      | none => none)
    (cond (Nat.beq k 20)
      (match nth G.retM Z with
      | some (j, s) => match nth rets j with
        | some v => cond (Nat.beq r1 cn.nE && Nat.beq X (defSc q c) && vIs v J &&
              sigCell (argSlot args) s lv (fld x 305 18446744073709551616) r3)
            (some (⟨cn.nW, cn.nR, cn.nF, cn.nE + 1, cn.k⟩, .none)) none
        | none => none
      | none => none) none)))

/-- **A return's items**, in order: each own guarantee point (kind 7, a witness after it), run (kind 19, a run witness
after it), and returned word's monomial (kind 22: the returned value's live row is `retM`'s cell at the parameters). -/
def retItem (cn : Cn) (x k : ℕ) (G : HSig) (m : ℕ) (vs : List V) : Option (Cn × Ex) :=
  natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 =>
  natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
  natSeq (fld x 233 18446744073709551616) fun X => natSeq (fld x 297 16) fun lv =>
  natSeq G.post.length fun np => natSeq G.postR.length fun nr =>
  cond (Nat.blt cn.k np)
    (match nth G.post cn.k with
    | some s => cond (Nat.beq k 7 && Nat.beq J 1 && Nat.beq (fld x 85 1048576) 1048575 &&
          sigCell (retSlot m vs) s lv r2 r3)
        (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, cn.k + 1⟩, .wit cc)) none
    | none => none)
  (cond (Nat.blt cn.k (np + nr))
    (match nth G.postR (cn.k - np) with
    | some s => cond (Nat.beq k 19 && Nat.beq lv 0 && sigRun (retSlot m vs) s x)
        (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, cn.k + 1⟩, .witR cc s.stride J X)) none
    | none => none)
    (match nth G.retM (cn.k - np - nr) with
    | some (j, s) => match nth vs j with
      | some v => cond (Nat.beq k 22 && vIs v J && sigCell (retSlot m []) s lv (fld x 305 18446744073709551616) r3)
          (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, cn.k + 1⟩, .none)) none
      | none => none
    | none => none))

/-- **The statement's items** (kinds 7, 8, 9, 10, 14, 15): their fields against the statement `s` at `q`, the row it
defines the next one. -/
def stmtItem (g : G) (q : ℕ) (s : Stmt) (c : Local.Ctx) (cn : Cn) (x k : ℕ) : Option (Cn × Ex) :=
  natSeq (fld x 25 1048576) fun r1 => natSeq (fld x 45 1048576) fun r2 => natSeq (fld x 65 1048576) fun r3 =>
  natSeq (fld x 105 18446744073709551616) fun cc => natSeq (fld x 169 18446744073709551616) fun J =>
  natSeq (fld x 233 18446744073709551616) fun X =>
  match s with
  | .atom (.load d ptr off) =>
    natSeq (fld x 85 1048576) fun r4 =>
    cond (Nat.beq k 7 && Nat.beq cn.k 0 && Nat.beq (fld x 297 16) 0 && vIs ptr r2 && Nat.beq r3 off &&
        (Nat.beq J 1 || (Nat.beq J 0 && (readWitT g.rd d ptr off).isNone)))
      (cond (Nat.beq r4 1048575) (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, 1⟩, cond (Nat.beq J 1) (.wit cc) .none))
        (cond (Nat.beq r4 cn.nW && Nat.beq X (defSc q c))
          (some (⟨cn.nW + 1, cn.nR, cn.nF, cn.nE, 1⟩, cond (Nat.beq J 1) (.wit cc) .none)) none))
      none
  | .atom (.hint (.log2Ceil (.heap ptr off len) nbits _ _)) =>
    cond (Nat.beq k 7 && Nat.blt cn.k (min nbits len) && Nat.beq (fld x 297 16) 0 && vIs ptr r2 &&
        Nat.beq r3 (off + cn.k) && Nat.beq J 1 &&
        Nat.beq (fld x 85 1048576) 1048575)
      (some (⟨cn.nW, cn.nR, cn.nF, cn.nE, cn.k + 1⟩, .wit cc)) none
  | .atom (.mul d a b) =>
    cond (Nat.beq r1 cn.nE && Nat.beq X (defSc q c) &&
        ((Nat.beq k 8 && pk3V d a b cc) || (Nat.beq k 14 && (pk3V a d b cc || pk3V b d a cc))))
      (some (⟨cn.nW, cn.nR, cn.nF, cn.nE + 1, cn.k⟩, .none)) none
  | .atom (.copy d s0) =>
    cond (Nat.beq k 9 && Nat.beq r1 cn.nE && Nat.beq X (defSc q c) && (pk2V d s0 cc || pk2V s0 d cc))
      (some (⟨cn.nW, cn.nR, cn.nF, cn.nE + 1, cn.k⟩, .none)) none
  | .atom (.assertEq a b) =>
    cond (Nat.beq k 9 && Nat.beq r1 cn.nE && Nat.beq X (defSc q c) && (pk2V a b cc || pk2V b a cc))
      (some (⟨cn.nW, cn.nR, cn.nF, cn.nE + 1, cn.k⟩, .none)) none
  | .atom (.const d e) =>
    cond (Nat.beq k 10 && Nat.beq r1 cn.nE && Nat.beq X (defSc q c) && vIs d J && (match powOf g.pows e with
        | some n => Nat.beq n cc
        | none => false))
      (some (⟨cn.nW, cn.nR, cn.nF, cn.nE + 1, cn.k⟩, .none)) none
  | .call f args rets => callItem q c cn x k (g.sigOf f) args rets
  | .ret vs => retItem cn x k g.own g.m vs
  | .atom (.hint h) =>
    match hintHeap h with
    | some (ptr, off, len) =>
      cond (Nat.beq k 15 && Nat.beq r1 cn.nR && Nat.beq X (defSc q c) && vIs ptr cc && Nat.beq r3 off &&
          Nat.beq J len)
        (some (⟨cn.nW, cn.nR + 1, cn.nF, cn.nE, cn.k⟩, .none)) none
    | none => none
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

/-- **One item at `q`**, by its kind and what is expected: the counters and expectation after it. -/
def one (g : G) (q : ℕ) (s : Option Stmt) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (ex : Ex) (x : ℕ) :
    Option (Cn × Ex) :=
  natSeq (Nat.mod x 32) fun k =>
  match ex with
  | .wit cw => cond (Nat.blt k 6 && Nat.beq (fld x 105 18446744073709551616) cw) (some (cn, .none)) none
  | .witR c0 S lo hi => cond (Nat.beq k 6 && Nat.beq (fld x 105 18446744073709551616) c0 && Nat.beq (fld x 65 1048576) S &&
      Nat.beq (fld x 169 18446744073709551616) lo && Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, .none)) none
  | .rdef c0 S lo hi => cond (Nat.beq k 21 && Nat.beq (fld x 25 1048576) cn.nR && Nat.beq (fld x 105 18446744073709551616) c0 &&
      Nat.beq (fld x 65 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi && Nat.beq (fld x 305 18446744073709551616) (defSc q c))
      (some (⟨cn.nW, cn.nR + 1, cn.nF, cn.nE, cn.k⟩, .none)) none
  | .src r lv arms =>
    match ftArms arms with
    | (a, e, _) :: l => cond (Nat.beq k 17 && Nat.beq (fld x 25 1048576) r && Nat.beq (fld x 297 16) lv &&
          Nat.beq (fld x 105 18446744073709551616) (e + a * 1048576)) (some (cn, srcEx r lv l)) none
    | [] => none
  | .none =>
    natSeq (fld x 25 1048576) fun r1 =>
    cond (Nat.beq k 11)
      (cond (Nat.beq r1 cn.nF && Nat.beq (fld x 233 18446744073709551616) (factSc q c) && factJ g (pathOf fs) x)
        (some (⟨cn.nW, cn.nR, cn.nF + 1, cn.nE, cn.k⟩, .none)) none)
    (cond (Nat.beq k 13)
      (cond (Nat.beq r1 cn.nE) (some (⟨cn.nW, cn.nR, cn.nF, cn.nE + 1, cn.k⟩, .none)) none)
    (cond (Nat.beq k 16)
      (match frAt (fld x 169 18446744073709551616) pp with
      | some f =>
        natSeq (fld x 297 16) fun lv =>
        cond (!f.emp && f.rest.isEmpty &&
            Nat.beq (fld x 233 18446744073709551616) (f.fe + f.pe * 1048576 + f.pa * 1099511627776))
          (cond (Nat.beq lv 0) (cond (Nat.beq r1 cn.nW) (some (⟨cn.nW + 1, cn.nR, cn.nF, cn.nE, cn.k⟩, srcEx r1 0 f.arms)) none)
            (cond (Nat.beq lv 1 && Nat.beq r1 cn.nR) (some (⟨cn.nW, cn.nR + 1, cn.nF, cn.nE, cn.k⟩, srcEx r1 1 f.arms)) none))
          none
      | none => none)
    (match s with
    | some s => stmtItem g q s c cn x k
    | none => none)))

/-- **The items of position `q`**, in order: the items left, the counters; nothing expected at the end. -/
def run (g : G) (q : ℕ) (s : Option Stmt) (c : Local.Ctx) (pp fs : List Fr) (I : List ℕ) (cn : Cn) :
    Option (List ℕ × Cn) :=
  List.rec (motive := fun _ => Cn → Ex → Option (List ℕ × Cn))
    (fun cn ex => match ex with
      | .none => some ([], cn)
      | _ => none)
    (fun x xs r cn ex => cond (Nat.beq (fld x 5 1048576) q)
      (match one g q s c pp fs cn ex x with
      | some (cn', ex') => r cn' ex'
      | none => none)
      (match ex with
      | .none => some (x :: xs, cn)
      | _ => none)) I cn .none

/-- A call's obligations: every precondition point and run met, no pointer precondition, no ghost (none named). -/
def callFin (G : HSig) (k : ℕ) : Bool :=
  Nat.beq k (G.pre.length + G.preR.length) && G.preP.isEmpty && G.prePR.isEmpty && Nat.beq G.ghosts 0

/-- **A statement's obligations** after its items: a `load` with none not a read, every heap bit of a `log2Ceil`
read. -/
def fin (g : G) (s : Stmt) (k : ℕ) : Bool :=
  match s with
  | .atom (.load d ptr off) => !Nat.beq k 0 || (readWitT g.rd d ptr off).isNone
  | .atom (.hint (.log2Ceil (.heap _ _ len) nbits _ _)) => Nat.beq k (min nbits len)
  | .call f args _ => callFin (g.sigOf f) k && (gargsOf g.ga f args).isEmpty
  | .ret _ => Nat.beq k (g.own.post.length + g.own.postR.length + g.own.retM.length) && g.own.postP.isEmpty &&
      g.own.postPR.isEmpty && g.own.postV.isEmpty && g.own.retEq.isEmpty && g.own.postQ.isEmpty &&
      g.own.postN.isEmpty && g.own.postRN.isEmpty
  | _ => true

/-- The frames after the statement at `q`: a branch's pushed. -/
def push (q : ℕ) (s : Stmt) (c : Local.Ctx) (fs : List Fr) : List Fr :=
  match s with
  | .ite x z n => ⟨q, vnum x, true, [z, n], 0, 0, 1048575, c.a, c.e, [], false⟩ :: fs
  | .match_ x arms => ⟨q, vnum x, false, arms, 0, 0, 1048575, c.a, c.e, [], false⟩ :: fs
  | _ => fs

/-- **The walk's step** at `q`: the frames popped and advanced, the items of `q`, the statement's obligations, its
frame. Conditional calls and dispatches are not yet walked. -/
def step (g : G) (st : WS) (q : ℕ) (s : Stmt) (c : Local.Ctx) : Option WS :=
  match s with
  | .callIf .. | .dispatch .. => none
  | _ =>
    match popF c.t st.fr with
    | (pp, fs) => match advance c fs with
      | some fs => match run g q (some s) c pp fs st.I ⟨st.nW, st.nR, st.nF, st.nE, 0⟩ with
        | some (I, cn) => cond (fin g s cn.k) (some ⟨I, push q s c fs, cn.nW, cn.nR, cn.nF, cn.nE⟩) none
        | none => none
      | none => none

/-- **The walk of the block `ss`** from the state `st0`, root context `⟨exit, NONE, 0⟩`, the arm ends `ends`: the
arm ends used, the frames left popped at `exit` with their joins. The position the walk ends at (`sizeL ss`,
`Local.foldL_spec`) and the state after. -/
def walk (g : G) (ss : List Stmt) (exit : ℕ) (ends : List ℕ) (st0 : WS) : Option (ℕ × WS) :=
  match Local.foldL (step g) ss ⟨exit, 1048575, 0⟩ 0 st0 ends with
  | some (p, st, []) =>
    match run g exit none ⟨exit, 1048575, 0⟩ st.fr [] st.I ⟨st.nW, st.nR, st.nF, st.nE, 0⟩ with
    | some (I, cn) => some (p, ⟨I, [], cn.nW, cn.nR, cn.nF, cn.nE⟩)
    | none => none
  | _ => none

/-- The walk's end: the stream used up, every row of `W`, `R`, `F`, `E` defined. -/
def done (T : Tabs) (st : WS) : Bool :=
  st.I.isEmpty && Nat.beq st.nW T.nW && Nat.beq st.nR T.nR && Nat.beq st.nF T.nF && Nat.beq st.nE T.nE

/-- **The tables' own checks**: no `S` row (none is justified yet), bases id `0` no base (a cell below `2^32` the
constant `off`), and a body of `n < 2^20 - 1` positions (scopes' 20-bit lanes, `NONE` no position). -/
def tabsOk (T : Tabs) (n : ℕ) : Bool :=
  Nat.beq T.nS 0 && Nat.beq (Nat.mod (lane T.B 0) 256) 0 && Nat.blt n 1048575

/-- **A body before its tail** (`pre`, then `d` positions to `n`: a loop helper's `callIf` and `ret`, a body's last
`ret`): its tables' entry rows and products, its items one by one, and the walk of `pre` (`G` from the certificate
`H`). For the measurements until the tail, returns and calls are walked. -/
def okPre (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (H : HCert) (m : ℕ) (pre : List Stmt) (d n : ℕ)
    (ends : List ℕ) (I : List ℕ) : Bool :=
  tabsOk T n && prodsOk T && preOk T m H.sig.pre && preROk T m H.sig.ghosts H.sig.preR && items T I &&
  H.readT.seq fun rd =>
  match walk ⟨T, pows, rd, H.res, H.sig.term, sigOf, H.sig, m, H.gargs⟩ pre n ends ⟨I, [], 0, H.sig.preR.length, 0, 0⟩ with
  | some (p, st) => Nat.beq (p + d) n && done T st
  | none => false

/-- **A body with calls and returns** (no conditional call, dispatch, frame run cells at return, duplicated
continuation or split): its parameters `V.n 0, …`, its tables' entry rows and products, its items one by one, and the
walk of the whole body to its end `n`. -/
def okBody (T : Tabs) (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (n : ℕ)
    (ends : List ℕ) (I : List ℕ) : Bool :=
  natSeq f.params.length fun m =>
  paramsN f.params 0 && H.fas.isEmpty && H.dups.isEmpty && H.arms.isEmpty && H.sig.term.isEmpty &&
  tabsOk T n && prodsOk T && preOk T m H.sig.pre && preROk T m H.sig.ghosts H.sig.preR && items T I &&
  H.readT.seq fun rd =>
  match walk ⟨T, pows, rd, H.res, H.sig.term, sigOf, H.sig, m, H.gargs⟩ f.body n ends ⟨I, [], 0, H.sig.preR.length, 0, 0⟩ with
  | some (p, st) => Nat.beq p n && done T st
  | none => false

end

end LeanVM.Guest.CoreMode.HLoc
