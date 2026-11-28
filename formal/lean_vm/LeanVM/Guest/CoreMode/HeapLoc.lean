/-
  LeanVM.Guest.CoreMode.HeapLoc

  The heap check's lean items: each witness and each value's monomial checked on its own, against rows of packed
  tables live at the item's position.
-/

module

public import LeanVM.Guest.ExecCore
public import LeanVM.Guest.Packed.Chunks

/-!
# Lean items of the heap check

The certificate of a function is a stream of **items** (one `ℕ` each) and a few **tables** (`HLoc.Tabs`), each a
chunked lane vector (`Packed.Chunks`, chunks of `HLoc.chunk` lanes of 64 bits). An item cites table rows; the check of
an item reads only those rows. `HLoc.item` checks one item, `HLoc.items` a chunk of the stream.

## Cells

A monomial (`CCell`) is one 64-bit number, its **cell**: `id * 2^32 + off`, where `id` interns its bases (`id = 0`:
no base, a constant) and `off < 2^32` is its offset. Bases ids are decoded by the tables `B` and `BE`: lane `id` of `B`
is `start * 256 + count`, and the bases are the `count` entries of `BE` from `start`, each `value * 2048 + exp`
(`value < 2^21`, `0 < exp < 2^11`), values ascending. Equal cells are equal monomials (congruence: one table, one
decoding); a cell `< 2^32` is the constant `off`. Products are never computed: a product row of `M` states
`C = A * B^S` on bases ids, and is justified once by a merge walk (`mergeOk`, item kind 12). Products are cited only
by a value defined as a product (kind 8) and by an index point of a run (kind 5).

## Positions and scopes

Every item carries the position `p` (pre-order, `Guest/Local/Pos.lean`) of the statement it belongs to. A row that
can die carries a **scope** lane `lo + hi * 2^20`: it is live at `p` when `lo ≤ p < hi` (`live`). Every cited scoped
row is checked live at the item's position. A row certified by a statement at `p` in a block ending at `e` has scope
`[p + 1, e)`; the entry state's rows `[0, 2^20)`.

## Tables (lanes per row; the row's lanes are consecutive)

| table | lanes | fields |
| --- | --- | --- |
| `W` write events | 2 | cell, scope |
| `P` preconditions | 1 | cell |
| `R` runs | 5 | base cell, stride, lower bound cell, upper bound cell, scope |
| `F` facts `a < b` | 3 | `a` cell, `b` cell, scope |
| `S` residuals `sub c R` | 3 | cell, run row, scope |
| `M` products | 4 | `C` id, `A` id, `B` id, `S` |
| `E` environment rows | 3 | value, cell, scope |
| `B` bases index | 1 | `start * 256 + count` |
| `BE` bases entries | 1 | `value * 2048 + exp` |

## Item layout (bit offsets)

`kind` 0 (4 bits), `p` 4, `r1` 24, `r2` 44, `r3` 64, `r4` 84 (20 bits each), `c` 104, `J` 168, `x` 232 (64 bits each),
`lv` 296, `hv` 300 (4 bits each).

## Item kinds

| kind | name | cites | checks |
| --- | --- | --- | --- |
| 0 | `ev` | `W[r1]` | live, cell `= c` |
| 1 | `pre` | `P[r1]` | cell `= c` |
| 2 | `runC` | `R[r1]` | live, constant bounds, `c` in the run (`inRun`) |
| 3 | `runFC` | `R[r1]`, `F[r2]` | live, constant lower bound, `F = (k, R.hi)` with `k` constant, `c` in the run below `k + 1` |
| 4 | `sub` | `S[r1]`, `R[r2]` | both live, `S = (c, r2)` |
| 5 | `idx` | `R[r1]`, `F[r2]`, `M[r3]`, `F[r4]` | live; `c = base * J^S` (`M[r3]`, offsets); `F[r2] = (J, R.hi)`; `R.lo` is `0` or `J`, or `F[r4] = (R.lo, J + 1)` |
| 6 | `cov` | `R[r1]`, `F[r2]`, `F[r4]` | the run `Q = (c, r3, J, x)` inside `R[r1]`: same base and stride, lower bound by `lv`, upper by `hv` (below) |
| 7 | `load` | `E[r1]` | the cell read `c` is `E[r1]`'s cell `+ r3`, `E[r1]` live and of value `r2`; `r1 = 2^20 - 1`: `c` is the base `r2` `+ r3` (`isBase`) |
| 8 | `mul` | `E[r1]`, `E[r2]`, `E[r3]`, `M[r4]` | `E[r1]` certified here (scope from `p + 1`), `E[r2]`, `E[r3]` live, `E[r1].cell = E[r2].cell * E[r3].cell` |
| 9 | `copy` | `E[r1]`, `E[r2]` | `E[r1]` certified here, `E[r2]` live, equal cells |
| 10 | `const` | `E[r1]` | certified here, cell `= c`, a constant |
| 11 | `fact` | `F[r1]` | `F[r1] = (c, J)` (its justification: the term, a residual, a path condition) |
| 12 | `prod` | `M[r1]` | `mergeOk`: `C`'s bases are `A`'s merged with `B`'s exponents times `S` |
| 13 | `base` | `E[r1]` | cell `= base value + 0` (`isBase`) |

Lower bound `lv`: 0 `Q.lo = R.lo`; 1 both constant, `R.lo ≤ Q.lo`; 2 `Q.lo = R.lo + 1` and `F[r2] = (R.lo, R.hi)`.
Upper bound `hv`: 0 `Q.hi = R.hi`; 1 both constant, `Q.hi ≤ R.hi`; 2 `F[r4] = (Q.hi, R.hi)`; 3 `F[r4] = (Q.hi - 1,
R.hi)`; 4 `F[r4] = (Q.hi, R.hi + 1)`; 5 `F[r4] = (k, R.hi)`, `k` constant, `Q.hi - 1 ≤ k`, `Q.hi` constant.

Witnesses outside these kinds (perm, prep, back, evs, pf, pfr, word, chains: about 1.6 % guest-wide) keep today's
`ptOk`/`runOk` on a small view (not here yet).

Kernel cost: about 3 µs per reduction step, so each test below is written with as few steps as it can: fields and
lookups forced once with `natSeq`, recursors for the merge walk and the stream.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Exec

@[expose] public section

/-- Lanes per chunk of a table. -/
def chunk : ℕ := 32

/-- Lane `i` (64 bits) of a table. -/
def lane (t : List ℕ) (i : ℕ) : ℕ := Packed.Chunks.lane t 64 chunk i

/-- The tables of a function's items. -/
structure Tabs where
  W : List ℕ
  P : List ℕ
  R : List ℕ
  F : List ℕ
  S : List ℕ
  M : List ℕ
  E : List ℕ
  B : List ℕ
  BE : List ℕ

/-- Field `[o, o + 2^k)` of an item, `m = 2^k`. -/
def fld (x o m : ℕ) : ℕ := Nat.mod (Nat.shiftRight x o) m

/-- A scope lane `lo + hi * 2^20` contains `p`. -/
def live (s p : ℕ) : Bool := Nat.ble (Nat.mod s 1048576) p && Nat.blt p (Nat.div s 1048576)

/-- A scope lane starts at `p + 1`: a row certified by the statement at `p`. -/
def fresh (s p : ℕ) : Bool := Nat.beq (Nat.mod s 1048576) (Nat.add p 1)

/-- `c` (cell) in the run of base cell `rb`, stride `S`, constant bounds `lo ≤ k < hi`: the same bases, an offset
`rb.off + S * k`. -/
def inRun (c rb S lo hi : ℕ) : Bool :=
  natSeq (Nat.sub (Nat.mod c 4294967296) (Nat.mod rb 4294967296)) fun d =>
    Nat.beq (Nat.div c 4294967296) (Nat.div rb 4294967296) && Nat.ble (Nat.mod rb 4294967296) (Nat.mod c 4294967296) &&
      Nat.blt 0 S && Nat.beq (Nat.mod d S) 0 && Nat.ble lo (Nat.div d S) && Nat.blt (Nat.div d S) hi

/-- Fact row `f` is `(a, b)`, live at `p`. -/
def isF (T : Tabs) (f p a b : ℕ) : Bool :=
  Nat.beq (lane T.F (3 * f)) a && Nat.beq (lane T.F (3 * f + 1)) b && live (lane T.F (3 * f + 2)) p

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

/-- Product row `m` is `(C, A, B, S)` on the bases of the cells `c`, `a`, `b`. -/
def isM (T : Tabs) (m c a b S : ℕ) : Bool :=
  Nat.beq (lane T.M (4 * m)) (Nat.div c 4294967296) && Nat.beq (lane T.M (4 * m + 1)) (Nat.div a 4294967296) &&
    Nat.beq (lane T.M (4 * m + 2)) (Nat.div b 4294967296) && Nat.beq (lane T.M (4 * m + 3)) S

/-- The cell `c` is the base `v` (exponent 1) shifted by `off`. -/
def isBase (T : Tabs) (c v off : ℕ) : Bool :=
  natSeq (lane T.B (Nat.div c 4294967296)) fun b =>
    Nat.beq (Nat.mod b 256) 1 && Nat.beq (lane T.BE (Nat.div b 256)) (Nat.add (Nat.mul v 2048) 1) &&
      Nat.beq (Nat.mod c 4294967296) off

/-- Kinds 5 and 6: an item citing the run `R[r1]` (base `rb`, stride `rS`, bounds `rlo`, `rhi`). -/
def runItem (T : Tabs) (x k p r2 c rb rS rlo rhi : ℕ) : Bool :=
  natSeq (fld x 64 1048576) fun r3 => natSeq (fld x 84 1048576) fun r4 => natSeq (fld x 168 18446744073709551616) fun J =>
  cond (Nat.beq k 5)
    (isM T r3 c rb J rS && Nat.beq (Nat.mod c 4294967296) (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod J 4294967296))) &&
      isF T r2 p J rhi && (Nat.beq rlo 0 || Nat.beq rlo J || isF T r4 p rlo (Nat.add J 1)))
    (natSeq (fld x 232 18446744073709551616) fun qh => natSeq (fld x 296 16) fun lv => natSeq (fld x 300 16) fun hv =>
      Nat.beq k 6 && Nat.beq c rb && Nat.beq r3 rS &&
      cond (Nat.beq lv 0) (Nat.beq J rlo) (cond (Nat.beq lv 1) (Nat.blt J 4294967296 && Nat.ble rlo J)
        (Nat.beq lv 2 && Nat.beq J (Nat.add rlo 1) && isF T r2 p rlo rhi)) &&
      cond (Nat.beq hv 0) (Nat.beq qh rhi) (cond (Nat.beq hv 1) (Nat.blt rhi 4294967296 && Nat.ble qh rhi)
        (cond (Nat.beq hv 2) (isF T r4 p qh rhi) (cond (Nat.beq hv 3) (isF T r4 p (Nat.sub qh 1) rhi)
        (cond (Nat.beq hv 4) (isF T r4 p qh (Nat.add rhi 1))
        (natSeq (lane T.F (3 * r4)) fun fa => Nat.beq hv 5 && Nat.blt qh 4294967296 && Nat.blt fa 4294967296 &&
          Nat.ble (Nat.sub qh 1) fa && Nat.beq (lane T.F (3 * r4 + 1)) rhi && live (lane T.F (3 * r4 + 2)) p))))))

/-- Kinds 7 to 13: the environment, facts and products. -/
def envItem (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  natSeq (fld x 44 1048576) fun r2 =>
  cond (Nat.beq k 7)
    (natSeq (fld x 64 1048576) fun off => cond (Nat.beq r1 1048575) (isBase T c r2 off)
      (Nat.beq (lane T.E (3 * r1)) r2 && Nat.beq (Nat.add (lane T.E (3 * r1 + 1)) off) c && live (lane T.E (3 * r1 + 2)) p))
  (cond (Nat.beq k 8)
    (natSeq (fld x 64 1048576) fun r3 => natSeq (fld x 84 1048576) fun r4 =>
      natSeq (lane T.E (3 * r1 + 1)) fun d => natSeq (lane T.E (3 * r2 + 1)) fun a => natSeq (lane T.E (3 * r3 + 1)) fun b =>
      fresh (lane T.E (3 * r1 + 2)) p && live (lane T.E (3 * r2 + 2)) p && live (lane T.E (3 * r3 + 2)) p &&
        isM T r4 d a b 1 && Nat.beq (Nat.mod d 4294967296) (Nat.add (Nat.mod a 4294967296) (Nat.mod b 4294967296)))
  (cond (Nat.beq k 9)
    (fresh (lane T.E (3 * r1 + 2)) p && live (lane T.E (3 * r2 + 2)) p &&
      Nat.beq (lane T.E (3 * r1 + 1)) (lane T.E (3 * r2 + 1)))
  (cond (Nat.beq k 10)
    (fresh (lane T.E (3 * r1 + 2)) p && Nat.blt c 4294967296 && Nat.beq (lane T.E (3 * r1 + 1)) c)
  (cond (Nat.beq k 11)
    (Nat.beq (lane T.F (3 * r1)) c && Nat.beq (lane T.F (3 * r1 + 1)) (fld x 168 18446744073709551616))
  (cond (Nat.beq k 12) (mergeOk T r1)
    (Nat.beq k 13 && isBase T (lane T.E (3 * r1 + 1)) (lane T.E (3 * r1)) 0))))))

/-- **One item.** -/
def item (T : Tabs) (x : ℕ) : Bool :=
  natSeq (Nat.mod x 16) fun k => natSeq (fld x 4 1048576) fun p => natSeq (fld x 24 1048576) fun r1 =>
  natSeq (fld x 104 18446744073709551616) fun c =>
  cond (Nat.beq k 0) (Nat.beq (lane T.W (2 * r1)) c && live (lane T.W (2 * r1 + 1)) p)
  (cond (Nat.beq k 1) (Nat.beq (lane T.P r1) c)
  (cond (Nat.ble 7 k) (envItem T x k p r1 c)
  (natSeq (fld x 44 1048576) fun r2 =>
  cond (Nat.beq k 4)
    (Nat.beq (lane T.S (3 * r1)) c && Nat.beq (lane T.S (3 * r1 + 1)) r2 && live (lane T.S (3 * r1 + 2)) p &&
      live (lane T.R (5 * r2 + 4)) p)
  (natSeq (lane T.R (5 * r1)) fun rb => natSeq (lane T.R (5 * r1 + 1)) fun rS =>
   natSeq (lane T.R (5 * r1 + 2)) fun rlo => natSeq (lane T.R (5 * r1 + 3)) fun rhi =>
   live (lane T.R (5 * r1 + 4)) p &&
   cond (Nat.beq k 2) (Nat.blt rlo 4294967296 && Nat.blt rhi 4294967296 && inRun c rb rS rlo rhi)
   (cond (Nat.beq k 3)
     (natSeq (lane T.F (3 * r2)) fun fa => Nat.blt rlo 4294967296 && Nat.blt fa 4294967296 &&
       Nat.beq (lane T.F (3 * r2 + 1)) rhi && live (lane T.F (3 * r2 + 2)) p && inRun c rb rS rlo (Nat.add fa 1))
     (runItem T x k p r2 c rb rS rlo rhi))))))

/-- Every item of a chunk of the stream. -/
def items (T : Tabs) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => cond (item T x) r false) L

end

end LeanVM.Guest.CoreMode.HLoc
