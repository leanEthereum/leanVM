/-
  Aggregation.Guest.CoreMode.ColHeap

  The heap check's witness items as columns: the items of a module's functions one per lane, the
  table rows they read gathered by a network, and one lane test for every item at once.
-/

module

public import Aggregation.Guest.CoreMode.HeapLoc
public import Aggregation.Guest.Packed.Gather

/-!
# Witness items as columns (pilot)

`HLoc.items T I` checks a function's items one by one, each reading the rows of its tables it
cites. Here the items of every function of a module are lanes of one column, and the check is
three whole-column parts and two walks:

* **Columns.** `IT`, lanes of `WI = 512` bits: the items, function after function. `AX`, lanes of
  `WI` bits: per item its function's table bases and row counts (`bW`, `bP`, `bR` at bits 0, 24,
  48; `nW`, `nP`, `nR` at 72, 92, 112) and a witness quotient `j` at bit `jO = 256` (kind 2's index
  in its run). `TAB`, lanes of 64 bits: a zero chunk, then each function's `W`, `P` and `R` lanes,
  each table from a chunk boundary; `TK` its lane indices. `RD`, lanes of 64 bits: per item `SL = 8`
  lanes, the table lanes it reads (lane `SL * i + s` its slot `s`), so lane `i` of `RD` at `WI` bits
  holds item `i`'s slots.
* **Keys** (`keyE`): slot `s` of item `i` reads the table lane its fields and its function's bases
  name; the key column `RK` is computed from `IT` and `AX` (`readerKeys`), never given.
* **Gather** (`Packed.gatherOk`): the table's lanes then the readers, keyed by `TK` then `RK`,
  sorted by a network: every reader's data is its key's table lane.
* **Lane test** (`testE`): kinds 0, 1 and 2 (`hv = 0`) as `HLoc.witItem` checks them, the rows
  read from the slots, kind 2's run membership by the quotient `j` (`c.off = rb.off + S * j`,
  `lo ≤ j < hi`, the product by shifts and sums, `S < 2^16`). Every other item is checked by the
  scalar `HLoc.item` (`itemsR`).
* **Ties** (`tieItems`, `tieTab`): one walk per function along its stream and `IT`, `AX`, a chunk of
  lanes at a time, and one along its tables' chunks and `TAB`.

A pilot of the check's cost: the parts are decided, their soundness toward `HLoc.item` (`gather_spec`,
`allOne_spec`, then the lane test kind by kind against `HLoc.witItem`, and the ties' walks) is not yet proved.
-/

namespace LeanVM.Guest.CoreMode.ColHeap

open LeanVM.Guest.Packed

@[expose] public noncomputable section

/-- Bits of an item lane. -/
def WI : ℕ := 512

/-- Table lanes read per item. -/
def SL : ℕ := 8

/-- Where an item's run quotient sits in its `AX` lane. -/
def jO : ℕ := 256

/-- `a < b` as a lane expression. -/
def ltE (a b : LExp) : LExp := .xor (.le b a) (.cst 1)

/-- Bits `[o, o + b)` of column `k`'s lane. -/
def fE (k o b : ℕ) : LExp := .low (.shr (.var k) o) b

/-- Item fields. -/
def kindE : LExp := fE 0 0 5
def pE : LExp := fE 0 5 20
def cE : LExp := fE 0 25 64
def r1E : LExp := fE 0 89 20
def hvE : LExp := fE 0 301 4

/-- Function fields. -/
def bWE : LExp := fE 1 0 24
def bPE : LExp := fE 1 24 24
def bRE : LExp := fE 1 48 24
def nWE : LExp := fE 1 72 20
def nPE : LExp := fE 1 92 20
def nRE : LExp := fE 1 112 20
def jE : LExp := fE 1 jO 32

/-- Slot `s` of the item: lane `s` (64 bits) of its `RD` lane. -/
def rdE (s : ℕ) : LExp := fE 2 (64 * s) 64

/-- `3 * a`, `5 * a`. -/
def x3 (a : LExp) : LExp := .add (.add a a) a
def x5 (a : LExp) : LExp := .add (.add (.add (.add a a) a) a) a

/-- The kinds the lane test covers. -/
def cov0 : LExp := LExp.eqE kindE (.cst 0)
def cov1 : LExp := LExp.eqE kindE (.cst 1)
def cov2 : LExp := .and (LExp.eqE kindE (.cst 2)) (LExp.eqE hvE (.cst 0))

/-- Covered by the lane test, by kind (`HLoc.item`'s scalar check otherwise). -/
def covered (x : ℕ) : Bool :=
  Nat.beq (Nat.mod x 32) 0 || Nat.beq (Nat.mod x 32) 1 ||
    (Nat.beq (Nat.mod x 32) 2 && Nat.beq (HLoc.fld x 301 16) 0)

/-- **Slot `s`'s key**: the table lane the item reads there, `0` (the zero lane) when none. -/
def keyE (s : ℕ) : LExp :=
  .ite cov0 (if s < 2 then .add bWE (.add (x3 r1E) (.cst s)) else .cst 0)
    (.ite cov1 (if s = 0 then .add bPE r1E else .cst 0)
      (.ite cov2 (if s < 5 then .add bRE (.add (x5 r1E) (.cst s)) else .cst 0) (.cst 0)))

/-- `j * 2^t`, `j` the quotient (`jO ≥ t`). -/
def jShl (t : ℕ) : LExp := .and (.shr (.var 1) (jO - t)) (.cst ((2 ^ 32 - 1) * 2 ^ t))

/-- `S * j` for a stride `S < 2^k`, by its bits. -/
def mulSJ (S : LExp) : ℕ → LExp
  | 0 => .cst 0
  | t + 1 => .add (mulSJ S t) (.ite (.shr S t) (jShl t) (.cst 0))

/-- `p` in the scope `s`: `lo ≤ p < hi`. -/
def liveE (s : LExp) : LExp := .and (.le (.low s 20) pE) (ltE pE (.low (.shr s 20) 20))

/-- **The lane test**: kinds 0, 1, 2 (`hv = 0`) as `HLoc.witItem`; `1` for any other kind. -/
def testE : LExp :=
  .ite cov0 (.and (.and (ltE r1E nWE) (LExp.eqE (rdE 0) cE)) (liveE (rdE 1)))
    (.ite cov1 (.and (ltE r1E nPE) (LExp.eqE (rdE 0) cE))
      (.ite cov2
        (.and (.and (.and (ltE r1E nRE) (liveE (rdE 4)))
            (.and (ltE (rdE 2) (.cst (2 ^ 32))) (ltE (rdE 3) (.cst (2 ^ 32)))))
          (.and (.and (LExp.eqE (.shr cE 32) (.shr (rdE 0) 32))
              (.and (ltE (.cst 0) (rdE 1)) (ltE (rdE 1) (.cst (2 ^ 16)))))
            (.and (LExp.eqE (.low cE 32) (.add (.low (rdE 0) 32) (mulSJ (rdE 1) 16)))
              (.and (.le (rdE 2) jE) (ltE jE (rdE 3))))))
        (.cst 1)))

/-- The readers' keys, `SL` lanes of 64 bits an item, from the items and their functions. -/
def readerKeys (n : ℕ) (IT AX : ℕ) : ℕ :=
  List.foldl (fun acc s ↦ Nat.lor acc (Nat.shiftLeft (LExp.evalCol WI n (fun k ↦ [IT, AX].getD k 0) (keyE s))
    (Nat.mul 64 s))) 0 (List.range SL)

/-- **The gather**: `T` table lanes (`TAB`, keys `TK`) then the readers (`RD`, keys from the items), `m`
lanes in all, sorted by the network `st`. -/
def gathered (m T n : ℕ) (st : List Stage) (TK TAB IT AX RD : ℕ) : Bool :=
  gatherOk 64 m T st (cat 64 T TK (readerKeys n IT AX)) (cat 64 T TAB RD)

/-- Every lane of a 64-bit column below `2^63`. -/
def low63 (m X : ℕ) : Bool := allOne 64 m (fun _ ↦ X) (LExp.eqE (.shr (.var 0) 63) (.cst 0))

/-- The table's keys are its lane indices. -/
def iotaOk (T TK : ℕ) : Bool :=
  Nat.beq (Nat.mod TK (2 ^ 64)) 0 &&
    allOne 64 (T - 1) (fun k ↦ [TK, Nat.shiftRight TK 64].getD k 0) (LExp.eqE (.var 1) (.add (.var 0) (.cst 1)))

/-- **The lane test on every item.** -/
def testOk (n IT AX RD : ℕ) : Bool := allOne WI n (fun k ↦ [IT, AX, RD].getD k 0) testE

/-! ## Ties -/

/-- Lanes of a chunk of `128` item lanes. -/
def chunkBits : ℕ := 65536

/-- **The stream is the column**: `I`'s items are the lanes of `IT` from the cursor (`ci`: the `k` lanes left
of its chunk, `ri` the rest), and each lane of `AX` there has the low bits `fr` (its function's record). -/
def tieGo (fr : ℕ) (I : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ ↦ true)
    (fun x _ r k ci ri ca ra ↦
      bif Nat.beq k 0 then
        Nat.beq (Nat.mod ri (2 ^ 512)) x && Nat.beq (Nat.mod (Nat.mod ra (2 ^ 512)) (2 ^ 132)) fr &&
          r 127 (Nat.shiftRight (Nat.mod ri (2 ^ chunkBits)) 512) (Nat.shiftRight ri chunkBits)
            (Nat.shiftRight (Nat.mod ra (2 ^ chunkBits)) 512) (Nat.shiftRight ra chunkBits)
      else
        Nat.beq (Nat.mod ci (2 ^ 512)) x && Nat.beq (Nat.mod (Nat.mod ca (2 ^ 512)) (2 ^ 132)) fr &&
          r (k - 1) (Nat.shiftRight ci 512) ri (Nat.shiftRight ca 512) ra) I

/-- A function's stream at item lane `s` (a multiple of `128`), its record `fr`. -/
def tieItems (I : List ℕ) (fr s IT AX : ℕ) : Bool :=
  tieGo fr I 0 0 (Nat.shiftRight IT (512 * s)) 0 (Nat.shiftRight AX (512 * s))

/-- A table's `c` chunks are the chunks of `TAB` from the cursor `u`. -/
def tieChunks (t : HLoc.LT) (c : ℕ) (u : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ true)
    (fun _ r k u ↦ Nat.beq (Nat.mod u (2 ^ 8192)) (Nat.mod (HLoc.leafAt t k) (2 ^ 8192)) &&
      r (k + 1) (Nat.shiftRight u 8192)) c 0 u

/-- A function's tables `W`, `P`, `R` at the table lanes `bW`, `bP`, `bR` of `TAB`. -/
def tieTab (T : HLoc.Tabs) (bW bP bR TAB : ℕ) : Bool :=
  tieChunks T.W ((3 * T.nW + 127) / 128) (Nat.shiftRight TAB (64 * bW)) &&
    tieChunks T.P ((T.nP + 127) / 128) (Nat.shiftRight TAB (64 * bP)) &&
    tieChunks T.R ((5 * T.nR + 127) / 128) (Nat.shiftRight TAB (64 * bR))

/-- A function's record in `AX`. -/
def recOf (T : HLoc.Tabs) (bW bP bR : ℕ) : ℕ :=
  bW + bP * 2 ^ 24 + bR * 2 ^ 48 + T.nW * 2 ^ 72 + T.nP * 2 ^ 92 + T.nR * 2 ^ 112

/-- **The items the lane test leaves**, each by `HLoc.item`. -/
def itemsR (T : HLoc.Tabs) (I : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun x _ r ↦ bif covered x then r else HLoc.item T x && r) I

end

end LeanVM.Guest.CoreMode.ColHeap
