/-
  LeanVM.Guest.Local.Check

  The local soundness check of a compiled function against its core body: every statement
  against its record, every witness an instruction of the code whose block's range holds the
  statement's block, read in a few lookups.
-/

module

public import LeanVM.Guest.Local.Tables
public import LeanVM.Guest.Local.Fold
public import LeanVM.Guest.Packed.RTree
public import LeanVM.Guest.Check

/-!
# The local soundness check

The window check (`Check.checkWin`) runs the executor over a function's code and walks the core
body along its segments, filing every atom it passes in a book and searching it. The local check
reads instead, for each statement, the record the generator wrote (`LCert.stmtS`, in the shared
records' encodings, `AtomRec` and `CtlRec`), and for each instruction a record names one lane of
the code (`LCert.lane`): the instruction, its run's block and that block's range. No book, no
environment, no executor.

**Data** (`LCert`): the layout, the code's lanes (`codeW` bits: the instruction, `insOf`, then
its run's block and that block's `cs`, `ce`) and the frame cell of each value (`cellAt`), both
`RTree`s, the ends of the arms in pre-order (`Fold.lean`), and the statements' records in
position order, which the walk pops one at a time (`pop`).

**Whole-vector checks**, once per function: the code's lanes against `f.code` and the layout's
runs (`codeOk`), the cells against `Cert.locs` (`cellsOk`).

**The walk** (`foldL`): the state is the current block, its range and context, and the records
left. A statement's record names its block; when the statement's context is not the state's, the
block's record is read and its context compared (`Block.ctx`). An atom's witnesses
(`AtomRec.wit`) must each be an instruction whose block's range holds the atom's block's start
and that lies before the block's end (`witAt`: the run passes it, `Layout.visits`), and the
instructions must imply the atom on its values' cells (`atomOk`, the cases of `Check.atomOk`).
A control statement's anchor is a `JUMP` on its block's path, a branch's reading its condition's
cell (`ctlOk`).

**Kernel cost.** The state is taken apart by its recursor and rebuilt from its fields
(`enter`, `pop`): rebuilt from projections, each field would be a chain of projections through
every earlier state, re-evaluated at each read. A record and the lane a witness names are
evaluated where they are read (`seqN`): read lazily, each use of a field would shift its chunk
again. A large function is checked in ranges, each a declaration of its own (`codeRange`,
`partOk`): one declaration's kernel time grows faster than its positions.

**Status.** A pilot: `ctlOk` checks anchors only, not yet what a call, a branch's targets, a
`match`'s table, a `ret` or the cut obligations need (`Check.callOk`, `preOk`, `semOk`,
`postBnd`), and the soundness theorem (`localOk_run`, the hypotheses and conclusion of
`Check.checkWins_run`) is not proved.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Packed LeanVM.Guest.Core LeanVM.Semantics

@[expose] public section

/-! ## Lanes -/

def modeOf (m : ℕ) : DerefMode := bif Nat.beq m 0 then .cell else bif Nat.beq m 1 then .pc else .fp

def outOf (m : ℕ) : KeccakOutputCells := bif Nat.beq m 0 then .one else bif Nat.beq m 1 then .two else .all

/-- The instruction of a code lane: a 3-bit opcode (`xor`, `mul`, `set`, `deref`, `jump`,
`keccak`), then its operands (offsets of 20 bits, a `DEREF`'s middle of 40, a `SET`'s limbs of 64). -/
def insOf (x : ℕ) : OffsetInstruction :=
  let t := fld x 0 3
  bif Nat.beq t 0 then .xor (fld x 3 20) (fld x 23 20) (fld x 43 20)
  else bif Nat.beq t 1 then .mul (fld x 3 20) (fld x 23 20) (fld x 43 20)
  else bif Nat.beq t 2 then .set (fld x 3 20) (fld x 23 64) (fld x 87 64)
  else bif Nat.beq t 3 then .deref (fld x 3 20) (fld x 23 40) (fld x 63 20) (modeOf (fld x 83 2))
  else bif Nat.beq t 4 then .jump (fld x 3 20) (fld x 23 20) (fld x 43 20)
  else .keccak (fld x 3 20) (fld x 23 20) (fld x 43 20) (fld x 63 20) (fld x 83 20) (fld x 103 20)
    (fld x 123 20) (fld x 143 20) (Nat.beq (fld x 163 1) 1) (Nat.beq (fld x 164 1) 1) (outOf (fld x 165 2))

def modeNat : DerefMode → ℕ
  | .cell => 0
  | .pc => 1
  | .fp => 2

def outNat : KeccakOutputCells → ℕ
  | .one => 0
  | .two => 1
  | .all => 2

/-- Lane `x` holds `ins` (`laneIs_insOf`), field by field. -/
def laneIs (x : ℕ) : OffsetInstruction → Bool
  | .xor a b c => Nat.beq (fld x 0 3) 0 && Nat.beq (fld x 3 20) a && Nat.beq (fld x 23 20) b && Nat.beq (fld x 43 20) c
  | .mul a b c => Nat.beq (fld x 0 3) 1 && Nat.beq (fld x 3 20) a && Nat.beq (fld x 23 20) b && Nat.beq (fld x 43 20) c
  | .set o k0 k1 => Nat.beq (fld x 0 3) 2 && Nat.beq (fld x 3 20) o && Nat.beq (fld x 23 64) k0 && Nat.beq (fld x 87 64) k1
  | .deref a b c m => Nat.beq (fld x 0 3) 3 && Nat.beq (fld x 3 20) a && Nat.beq (fld x 23 40) b &&
      Nat.beq (fld x 63 20) c && Nat.beq (fld x 83 2) (modeNat m)
  | .jump a b c => Nat.beq (fld x 0 3) 4 && Nat.beq (fld x 3 20) a && Nat.beq (fld x 23 20) b && Nat.beq (fld x 43 20) c
  | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC => Nat.beq (fld x 0 3) 5 && Nat.beq (fld x 3 20) m0 &&
      Nat.beq (fld x 23 20) m1 && Nat.beq (fld x 43 20) m2 && Nat.beq (fld x 63 20) m3 && Nat.beq (fld x 83 20) tail &&
      Nat.beq (fld x 103 20) b8 && Nat.beq (fld x 123 20) cap && Nat.beq (fld x 143 20) out &&
      Nat.beq (fld x 163 1) iO.toNat && Nat.beq (fld x 164 1) oO.toNat && Nat.beq (fld x 165 2) (outNat oC)

theorem modeOf_modeNat (m : DerefMode) : modeOf (modeNat m) = m := by cases m <;> rfl

theorem outOf_outNat (o : KeccakOutputCells) : outOf (outNat o) = o := by cases o <;> rfl

theorem bool_of_bit {a : Bool} {y : ℕ} (h : Nat.beq y a.toNat = true) : Nat.beq y 1 = a := by
  rw [Nat.beq_eq] at h; subst h; cases a <;> rfl

/-- **A lane that `laneIs` accepts decodes to the instruction.** -/
theorem laneIs_insOf {x : ℕ} : ∀ {ins : OffsetInstruction}, laneIs x ins = true → insOf x = ins
  | .xor .., h | .mul .., h | .set .., h | .jump .., h => by
    simp only [laneIs, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    simp [insOf, h0, h1, h2, h3]
  | .deref .., h => by
    simp only [laneIs, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    simp [insOf, h0, h1, h2, h3, h4, modeOf_modeNat]
  | .keccak .., h => by
    simp only [laneIs, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    rw [Nat.beq_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h11
    simp [insOf, h0, h1, h2, h3, h4, h5, h6, h7, h8, h11, bool_of_bit h9, bool_of_bit h10, outOf_outNat]

/-- `keccakIns`, written out for the kernel (`keccakInsK_eq`). -/
def keccakInsK (m0 m1 m2 m3 tail b8 cap : ℕ) : List ℕ :=
  [m0, m1, m2, m3, tail, tail + 1, tail + 2, tail + 3, b8, cap, cap + 1, cap + 2, cap + 3]

theorem keccakInsK_eq (m0 m1 m2 m3 tail b8 cap : ℕ) :
    keccakInsK m0 m1 m2 m3 tail b8 cap = keccakIns m0 m1 m2 m3 tail b8 cap := by
  simp [keccakInsK, keccakIns, keccakInOff, List.range_succ]

/-- A code lane: the instruction (`insOf`, 168 bits), its run's block (16), the block's `cs`,
`ce` (20 each). -/
def codeW : ℕ := 224
/-- Lanes per leaf of the code's tree. -/
def codeC : ℕ := 16
/-- Statement records per chunk of `LCert.stmtS`. -/
def stmtC : ℕ := 17
def cellW : ℕ := 16
def cellC : ℕ := 256

def laneBid (x : ℕ) : ℕ := fld x 168 16
def laneCs (x : ℕ) : ℕ := fld x 184 20
def laneCe (x : ℕ) : ℕ := fld x 204 20

/-- A function's local certificate. -/
structure LCert where
  lay : Layout
  code : RTree
  /-- The leaves of the code tree's left subtree (`RTree.chunk`). -/
  hc : ℕ
  cells : RTree
  hv : ℕ
  /-- The arms' ends, in pre-order (`foldL`). -/
  ends : List ℕ
  /-- Each statement's record in position order (an atom's an `AtomRec`, a control statement's a
  `CtlRec`, in slots of `ctlW` bits), in chunks of `stmtC`: the walk pops one at each statement.
  Only the fields the check reads are set: a record's block, an atom's witnesses, a control
  statement's anchor and (an `ite`'s) zero arm. -/
  stmtS : List ℕ

namespace LCert

variable (D : LCert)

noncomputable def lane (o : ℕ) : ℕ := RTree.get codeW codeC D.hc D.code o

noncomputable def cellAt (v : V) : ℕ := RTree.get cellW cellC D.hv D.cells v.idx

/-! ## Whole-vector checks -/

/-- The code from offset `o`, against the lanes of the current leaf `x` (`k` left in it), the
leaves `ls` after it, and the current run (its block `b`, range `[cs, ce)`, end `e`, index `r`). -/
noncomputable def codeFrom (code : List OffsetInstruction) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ _ ↦ true)
    (fun ins _ rest o x k ls b cs ce e r ↦
      -- the next leaf when this one is used up, the next run when this one has ended
      Bool.rec
        (List.rec (motive := fun _ ↦ Bool) false
          (fun x' ls' _ ↦ codeAt ins rest o x' codeC ls' b cs ce e r) ls)
        (codeAt ins rest o x k ls b cs ce e r) (Nat.blt 0 k))
  code
where
  /-- `ins` at `o` against lane `x`'s low bits. -/
  codeAt (ins : OffsetInstruction) (rest : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (o x k : ℕ) (ls : List ℕ) (b cs ce e r : ℕ) : Bool :=
    let go (b cs ce e r : ℕ) : Bool :=
      let y := Nat.mod x (Nat.pow 2 codeW)
      laneIs y ins && Nat.beq (laneBid y) b && Nat.beq (laneCs y) cs && Nat.beq (laneCe y) ce &&
        seqN (o + 1) fun o ↦ seqN (k - 1) fun k ↦ rest o (Nat.shiftRight x codeW) k ls b cs ce e r
    Bool.rec (go b cs ce e r)
      (let R := D.lay.run (r + 1)
       let B := D.lay.blk R.b
       Nat.beq R.x o && seqN R.b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦
         seqN (D.lay.rEnd (r + 1)) fun e ↦ go b cs ce e (r + 1)) (Nat.beq o e)

/-- **The code's lanes**: offset `o`'s is the instruction at `o`, and its run's block and range. -/
noncomputable def codeOk (f : CompiledFunction) : Bool :=
  let R := D.lay.run 0
  let B := D.lay.blk R.b
  Nat.beq f.code.length D.lay.n &&
    List.rec (motive := fun _ ↦ Bool) false
      (fun x ls _ ↦ seqN R.b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (D.lay.rEnd 0) fun e ↦
        D.codeFrom f.code 0 x codeC ls b cs ce e 0) (D.code.leaves)

/-- The cells from value `v`, against the current leaf `x` (`k` lanes left), the leaves after it;
past the list, every lane `0`. -/
noncomputable def cellsFrom (cs : List ℕ) : ℕ → ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ → Bool)
    (fun x _ ls ↦ Nat.beq x 0 && List.rec (motive := fun _ ↦ Bool) true (fun y _ r ↦ Nat.beq y 0 && r) ls)
    (fun c _ rest x k ls ↦
      Bool.rec
        (List.rec (motive := fun _ ↦ Bool) false
          (fun x' ls' _ ↦ Nat.beq (Nat.mod x' (Nat.pow 2 cellW)) c &&
            rest (Nat.shiftRight x' cellW) (cellC - 1) ls') ls)
        (Nat.beq (Nat.mod x (Nat.pow 2 cellW)) c && seqN (k - 1) fun k ↦ rest (Nat.shiftRight x cellW) k ls)
        (Nat.blt 0 k))
    cs

/-- **The cells**: value `v`'s is `Cert.locs`'. -/
noncomputable def cellsOk (C : Check.Cert) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun x ls _ ↦ cellsFrom C.locs x cellC ls) D.cells.leaves

/-! ## Statements -/

/-- The walk's state: the current block, its range and context, and the statement records left: the
current chunk `ax` (`ak` records), the chunks after it. -/
structure St where
  b : ℕ
  cs : ℕ
  ce : ℕ
  c : Ctx
  ax : ℕ
  ak : ℕ
  ar : List ℕ

/-- The state at a statement of block `b` and context `c`: the same block, or `b` read and its
context compared. The state is taken apart by its recursor and rebuilt from its fields, never
from projections of it, so a field is never a chain of projections through the earlier states. -/
noncomputable def enter (st : St) (b : ℕ) (c : Ctx) : Option St :=
  St.rec (motive := fun _ ↦ Option St) (fun b0 _ _ c0 ax ak ar ↦
    Ctx.rec (motive := fun _ ↦ Option St) (fun e0 t0 a0 ↦
      Ctx.rec (motive := fun _ ↦ Option St) (fun e t a ↦
        bif Nat.beq e0 e && Nat.beq t0 t && Nat.beq a0 a && Nat.beq b0 b then some st
        else
          let B := D.lay.blk b
          bif Nat.blt b D.lay.nb && Nat.beq B.se e && Nat.beq B.br t && Nat.beq B.sa a then
            seqN b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ some ⟨b, cs, ce, ⟨e, t, a⟩, ax, ak, ar⟩
          else none) c) c0) st

/-- The next statement record and the state after it. -/
noncomputable def pop (st : St) : Option (ℕ × St) :=
  St.rec (motive := fun _ ↦ Option (ℕ × St)) (fun b cs ce c ax ak ar ↦
    Nat.rec (motive := fun _ ↦ Option (ℕ × St))
      (List.rec (motive := fun _ ↦ Option (ℕ × St)) none
        (fun x xs _ ↦ seqN (Nat.mod x (Nat.pow 2 ctlW)) fun y ↦ seqN (Nat.shiftRight x ctlW) fun ax ↦
          some (y, ⟨b, cs, ce, c, ax, stmtC - 1, xs⟩)) ar)
      (fun k _ ↦ seqN (Nat.mod ax (Nat.pow 2 ctlW)) fun y ↦ seqN (Nat.shiftRight ax ctlW) fun ax ↦
        some (y, ⟨b, cs, ce, c, ax, k, ar⟩)) ak) st

/-- Witness `k` of an atom record: its instruction, if it is one whose block's range holds the
block's start `cs` and that lies before the block's end `ce`. -/
noncomputable def witAt (r : AtomRec) (k cs ce : ℕ) : Option OffsetInstruction :=
  seqN (r.wit k) fun w1 ↦
  bif Nat.beq w1 0 then none else
  seqN (w1 - 1) fun w ↦ seqN (D.lane w) fun x ↦
  bif Nat.blt w D.lay.n && Nat.ble (laneCs x) cs && Nat.blt cs (laneCe x) && Nat.blt w ce then some (insOf x)
  else none

/-- `p` of the witness `k`, `false` without one. -/
noncomputable def witIs (r : AtomRec) (k cs ce : ℕ) (p : OffsetInstruction → Bool) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false p (D.witAt r k cs ce)

def isSet (o k0 k1 : ℕ) : OffsetInstruction → Bool
  | .set o' a b => Nat.beq o' o && Nat.beq a k0 && Nat.beq b k1
  | _ => false

def isMul (d a b : ℕ) : OffsetInstruction → Bool
  | .mul x y z => Nat.beq z d && ((Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a))
  | _ => false

def isLoad (d p off : ℕ) : OffsetInstruction → Bool
  | .deref o1 o2 o3 .cell => Nat.beq o1 p && Nat.beq o2 off && Nat.beq o3 d
  | _ => false

/-- `fp[a] = fp[b]`: one cell, `MUL` of one by a `SET` one, or `XOR` into a `SET` zero. -/
noncomputable def sameOk (r : AtomRec) (cs ce a b : ℕ) : Bool :=
  Nat.beq a b || D.witIs r 0 cs ce fun
    | .mul x y z =>
      ((Nat.beq z a && Nat.beq x b) || (Nat.beq z b && Nat.beq x a)) && D.witIs r 1 cs ce (isSet y 1 0) ||
        ((Nat.beq z a && Nat.beq y b) || (Nat.beq z b && Nat.beq y a)) && D.witIs r 1 cs ce (isSet x 1 0)
    | .xor x y z => ((Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a)) && D.witIs r 1 cs ce (isSet z 0 0)
    | _ => false

/-- The cells of `vs` are `base`, `base + 1`, …. -/
noncomputable def runFrom (vs : List V) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun v _ r base ↦ Nat.beq (D.cellAt v) base && r (base + 1)) vs

/-- The cells of `vs` are `cs`. -/
noncomputable def cellsAre (vs : List V) (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun cs ↦ List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) cs)
    (fun v _ r cs ↦ List.rec (motive := fun _ ↦ Bool) false (fun c cs _ ↦ Nat.beq (D.cellAt v) c && r cs) cs) vs cs

/-- The entry environment's exponent of a self cell `fp·g^e`. -/
def selfOf (env : List (ℕ × Exec.Sym)) (o : ℕ) : Option ℕ :=
  List.rec (motive := fun _ ↦ Option ℕ) none (fun p _ r ↦ bif Nat.beq p.1 o then
    (match p.2 with
      | .fpg e => some e
      | _ => none) else r) env

/-- `fp[x] = fp` through a bounce, witnesses `2` and `3`: `DEREF *(fp[h]) = fp[x]` and `DEREF *(fp[h]) = fp`. -/
noncomputable def bounceAt (r : AtomRec) (cs ce x : ℕ) : Option ℕ :=
  match D.witAt r 2 cs ce, D.witAt r 3 cs ce with
  | some (.deref h 0 x' .cell), some (.deref h' 0 _ .fp) => bif Nat.beq x' x && Nat.beq h' h then some 0 else none
  | _, _ => none

/-- A frame address's base `fp[x] = fp·g^e`: a self cell of the entry environment, or a bounce. -/
noncomputable def selfAt (F : Exec.Facts) (r : AtomRec) (cs ce x : ℕ) : Option ℕ :=
  match (Exec.envOf F.env).get x with
  | some (.fpg e) => some e
  | _ => D.bounceAt r cs ce x

/-- **An atom from its witnesses**, in a block of range `[cs, ce)`. -/
noncomputable def atomOk (F : Exec.Facts) (r : AtomRec) (cs ce : ℕ) : Atom → Bool
  | .const d x => D.witIs r 0 cs ce (isSet (D.cellAt d) (Check.limbNat x 0) (Check.limbNat x 1))
  | .add d a b => D.witIs r 0 cs ce fun
      | .xor x y z => Check.perm3 x y z (D.cellAt a) (D.cellAt b) (D.cellAt d)
      | _ => false
  | .mul d a b => D.witIs r 0 cs ce (isMul (D.cellAt d) (D.cellAt a) (D.cellAt b))
  | .copy d s => D.sameOk r cs ce (D.cellAt d) (D.cellAt s)
  | .assertEq a b => D.sameOk r cs ce (D.cellAt a) (D.cellAt b)
  | .load d p off => D.witIs r 0 cs ce (isLoad (D.cellAt d) (D.cellAt p) off)
  | .touch d p => D.witIs r 0 cs ce (isLoad (D.cellAt d) (D.cellAt p) 0)
  | .assertNe x i p =>
      let cp := D.cellAt p
      D.witIs r 0 cs ce (isMul cp (D.cellAt x) (D.cellAt i)) && D.witIs r 1 cs ce (isSet cp 1 0)
  | .rangeCheck x y t1 t2 k =>
      let cx := D.cellAt x
      let cy := D.cellAt y
      D.witIs r 0 cs ce (isLoad (D.cellAt t1) cx 0) && D.witIs r 1 cs ce (isMul (D.cellAt k) cx cy) &&
        D.witIs r 2 cs ce (isLoad (D.cellAt t2) cy 0)
  | .assertInK a b => D.witIs r 0 cs ce fun
      | .jump _ od of => Nat.beq od (D.cellAt a) && Nat.beq of (D.cellAt b)
      | _ => false
  | .keccak ins outs inOdd outOdd => D.witIs r 0 cs ce fun
      | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC =>
        (iO == inOdd) && (oO == outOdd) && D.cellsAre ins (keccakInsK m0 m1 m2 m3 tail b8 cap) &&
          D.cellsAre outs (keccakOuts out oC.cellCount) &&
          List.rec (motive := fun _ ↦ Bool) false (fun o _ _ ↦ Nat.beq (D.cellAt o) out) outs
      | _ => false
  | .frameAddr p run => D.witIs r 0 cs ce fun
      | .mul x y z => Nat.beq z (D.cellAt p) &&
          (match D.selfAt F r cs ce x, D.witAt r 1 cs ce with
            | some e1, some (.set o k0 k1) => Nat.beq o y && Nat.beq k1 0 &&
                (match F.symOf k0 0 with
                  | some (.gp e2) => D.runFrom run (e1 + e2)
                  | _ => false)
            | _, _ => false)
      | _ => false
  | .hint _ => true

/-- A control statement's anchor: a `JUMP` on block `b`'s path. -/
noncomputable def anchorJump (x b : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let y := D.lane x
  bif Nat.blt x D.lay.n && Nat.beq (laneBid y) b then
    (match insOf y with
      | .jump oc od of => some (oc, od, of)
      | _ => none)
  else none

/-- **A control statement** of record `r`: its anchor a `JUMP` on its block's path (a branch's
reading its condition's cell, an `ite`'s zero arm starting after it). -/
noncomputable def ctlOk (st : St) (r : CtlRec) : Stmt → Bool
  | .ite c _ _ =>
    (match D.anchorJump r.anchor st.b with
      | some (oc, _, _) => Nat.beq oc (D.cellAt c)
      | none => false) &&
      Nat.beq (D.lay.blk r.arm0).cs (r.anchor + 1)
  | .match_ _ _ => true
  | .callIf c _ _ =>
    (match D.anchorJump r.anchor st.b with
      | some (oc, _, _) => Nat.beq oc (D.cellAt c)
      | none => false)
  | .ret _ => (D.anchorJump r.anchor st.b).isSome && Nat.beq (r.anchor + 1) st.ce
  | _ => (D.anchorJump r.anchor st.b).isSome

/-- The walk's step at position `q`: the statement's record popped, its block entered, the
statement checked against it. -/
noncomputable def step (F : Exec.Facts) (st : St) (_q : ℕ) (s : Stmt) (c : Ctx) : Option St :=
  bindO (pop st) fun (x, st) ↦
  match s with
  | .atom a =>
    let r := AtomRec.ofNat x
    bindO (D.enter st r.blk c) fun st ↦ bif D.atomOk F r st.cs st.ce a then some st else none
  | s =>
    let r := CtlRec.ofNat x
    bindO (D.enter st r.blk c) fun st ↦ bif D.ctlOk st r s then some st else none

/-- **The local check of a function's body.** -/
noncomputable def bodyOk (F : Exec.Facts) (cf : Fn) : Bool :=
  let B := D.lay.blk 0
  seqN (sizeL cf.body) fun n ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦
  let c : Ctx := ⟨n, 0, 0⟩
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Nat.beq r.1 n && List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) r.2.2)
    (foldL (D.step F) cf.body c 0 ⟨0, cs, ce, c, 0, 0, D.stmtS⟩ D.ends)

/-! ## Ranges

A large function is checked in ranges, each its own declaration: the code from offset `a` (a leaf
boundary) on, and the body from a top-level position `p` on. A range starts from a state read off
the certificate: for the code, the run holding `a`; for the body, block `0` and the records and arm
ends from `p` (`stAt`). -/

/-- The code's lanes at the `k` offsets from `a` (a multiple of `codeC`), from run `r`, which holds `a`. -/
noncomputable def codeRange (f : CompiledFunction) (a k r : ℕ) : Bool :=
  let R := D.lay.run r
  let B := D.lay.blk R.b
  Nat.ble R.x a && Nat.blt a (D.lay.rEnd r) && Nat.beq (Nat.mod a codeC) 0 &&
    List.rec (motive := fun _ ↦ Bool) false
      (fun x ls _ ↦ seqN R.b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (D.lay.rEnd r) fun e ↦
        D.codeFrom ((f.code.drop a).take k) a x codeC ls b cs ce e r) (D.code.leaves.drop (Nat.div a codeC))

/-- The walk's state at top-level position `p` of a body of context `c`: block `0`, the records
from `p`. -/
noncomputable def stAt (c : Ctx) (p : ℕ) : St :=
  let B := D.lay.blk 0
  seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (Nat.mod p stmtC) fun j ↦
    List.rec (motive := fun _ ↦ St) ⟨0, cs, ce, c, 0, 0, []⟩
      (fun x xs _ ↦ Bool.rec (seqN (Nat.shiftRight x (ctlW * j)) fun ax ↦ ⟨0, cs, ce, c, ax, stmtC - j, xs⟩)
        ⟨0, cs, ce, c, 0, 0, x :: xs⟩ (Nat.beq j 0))
      (D.stmtS.drop (Nat.div p stmtC))

/-- The body's top-level statements `ss`, from position `p` (`nb` arms before it) to `pN`, in a body
of `n` positions. -/
noncomputable def partOk (F : Exec.Facts) (ss : List Stmt) (n p pN nb : ℕ) : Bool :=
  let c : Ctx := ⟨n, 0, 0⟩
  Option.rec (motive := fun _ ↦ Bool) false (fun r ↦ Nat.beq r.1 pN)
    (foldL (D.step F) ss c p (D.stAt c p) (D.ends.drop nb))

end LCert

/-- **The local soundness check**: the code's lanes, the cells, the body. -/
noncomputable def LocalOk (D : LCert) (f : CompiledFunction) (cf : Fn) (C : Check.Cert) : Bool :=
  D.codeOk f && D.cellsOk C && D.bodyOk C.facts cf

end

end LeanVM.Guest.Local
