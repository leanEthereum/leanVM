/-
  Guest.BytecodeLevel.CompletenessCerts.Check

  The local completeness check of one compiled function: each instruction it runs on a path is
  justified by one static fact of the statements of its block and its ancestors.
-/

module

public import Guest.Local.Tables
public import Guest.Code
public import Guest.ExecCore

/-!
# The offsets' justifications

A function's certificate (`CD`, written by `guest-cert` into its pack's `Cplc.lean`) is its
layout (`Local.Layout`: blocks and runs), its shared tables (`Local.Tables`: a lane per offset,
the atoms by position, the control statements by pre-order index) and a few tables of its own:
the constants and `KECCAK` input cells the atoms name through `aux` (`cst`, `wide`; a `KECCAK`'s outputs are
consecutive from its cell `0`, their number its cell `2`), the callee frames'
cells (`frame`, by control statement `i` and offset `o` at `i·ff + o`: an argument's or return's
cell), the callees' self cells (`self`, by callee `c` at `256c + o`, its entry at `256c`), the
chained arms' table reads (`chain`, by arm block), the fixed cells (`stat`), a loop helper's next
frame (`nx`), and the witnesses of a jump's condition cell (`jw`, by the jump's ordinal) and of a
product by a frame address (`xw`, by offset). A jump's or branch's other two cells' witnesses are
its lane's references.

An offset's lane (`Local.PcLane`) names its block `bid`, a rule tag and two references: an atom
by its position plus one, a control statement by its index plus one, an arm block. A fact is in
scope at block `B` when its block `b` has `b ≤ B < hi b` (`hi` from the layout's blocks).

A number of more than 63 bits (a record, a block of a table) is never cased (`natSeq`): the kernel
keys the result by the number's low word, and records sharing it make its caches collide. It is
read in place instead, bound by `let` to the term that names it (`atomIn D B a`), which the kernel
evaluates once and finds again by that term.

`pcOk` walks the code, the lanes and the layout's runs together with loose numbers as state: each
offset's block is its run's, and each offset of tag `0` carries no obligation (no path runs it,
or the skeleton never passes it); each other one passes its rule (`instrOk`, `jumpOk`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-- A function's certificate. -/
structure CD where
  fs : ℕ
  main : Bool
  /-- The entry pc: a call's return offset is relative to it. -/
  entry : ℕ
  /-- The frame table's row width: each call's argument and return cells are at `i·ff + o`. -/
  ff : ℕ
  L : Local.Layout
  T : Local.Tables
  cst : PTree
  wide : PTree
  frame : PTree
  self : PTree
  chain : PTree
  stat : PTree
  nx : PTree
  jw : PTree
  xw : PTree

/-- Bits `[o, o + w)` of `x`. -/
def bits (x o w : ℕ) : ℕ := Nat.land (Nat.shiftRight x o) (Nat.sub (Nat.pow 2 w) 1)

/-- The value at `k`, `0` if none. -/
noncomputable def gv (w : ℕ) (t : PTree) (k : ℕ) : ℕ := natSeq k fun k ↦ Option.getD (PTree.get w t k) 0

/-- Block `i` of a table in blocks of `b` entries of `w` bits (`Local.blkGet`). -/
noncomputable def blk (w b : ℕ) (t : PTree) (i : ℕ) : ℕ := gv (Nat.add (Nat.mul w b) 1) t i

/-- Entry `k` of a table in blocks of `b` entries of `w` bits (`Local.blkGet`). -/
noncomputable def gvB (w b : ℕ) (t : PTree) (k : ℕ) : ℕ :=
  natSeq k fun k ↦ bits (blk w b t (Nat.div k b)) (Nat.mul w (Nat.mod k b)) w

/-- Slot widths of the certificate's own tables. -/
def wCst : ℕ := 128
def wWide : ℕ := 208
/-- The constants and `KECCAK` inputs by blocks, numbered by `aux` in position order. -/
def cstB : ℕ := 32
def wideB : ℕ := 16
def wFrame : ℕ := 24
def wSelf : ℕ := 21
def wChain : ℕ := 65
def wStat : ℕ := 136
def wNx : ℕ := 24
def wJw : ℕ := 22
def wXw : ℕ := 24

/-- Block `b`'s `hi`. -/
noncomputable def hiOf (D : CD) (b : ℕ) : ℕ := bits (gv Local.blockW D.L.blocks b) 16 16

/-- Block `b`, one of the layout's, is `B` or an ancestor of it. -/
noncomputable def anc (D : CD) (b B : ℕ) : Bool := Nat.blt b D.L.nb && Nat.ble b B && Nat.blt B (hiOf D b)

/-! ## Facts -/

/-- The atom at position `q`'s record (`Local.AtomRec`, `Local.Tables.atom`). -/
noncomputable def atomRow (D : CD) (q : ℕ) : ℕ := gvB Local.atomW Local.atomB D.T.atoms q

/-- The atom at position `a`'s record (`Local.AtomRec`), if its block encloses `B` (else `0`,
kind none). -/
noncomputable def atomIn (D : CD) (B a : ℕ) : ℕ :=
  bif anc D (bits (atomRow D a) 104 16) B then atomRow D a else 0

def kind (x : ℕ) : ℕ := bits x 0 4
def c0 (x : ℕ) : ℕ := bits x 4 16
def c1 (x : ℕ) : ℕ := bits x 20 16
def c2 (x : ℕ) : ℕ := bits x 36 16
def c3 (x : ℕ) : ℕ := bits x 52 16
def c4 (x : ℕ) : ℕ := bits x 68 16
def aux (x : ℕ) : ℕ := bits x 84 20

/-- A constant atom's word, `k0 + 2^64·k1`. -/
noncomputable def cstOf (D : CD) (x : ℕ) : ℕ := gvB wCst cstB D.cst (aux x)

/-- A `KECCAK` atom's input cells, `16` bits each. -/
noncomputable def wideOf (D : CD) (x : ℕ) : ℕ := gvB wWide wideB D.wide (aux x)

/-- The word of cell `o` in block `B` by reference `r`: a fixed constant (`r = 0`), the constant
atom at position `r - 1`, or `1` for its `ne` atom; `0` otherwise. -/
noncomputable def kwOf (D : CD) (B o r : ℕ) : ℕ :=
  bif Nat.beq r 0 then (let s := gv wStat D.stat o; bif Nat.beq (Nat.land s 3) 2 then Nat.shiftRight s 2 else 0)
  else
    let y := atomIn D B (Nat.sub r 1)
    bif Nat.beq (kind y) 1 then cstOf D y else bif Nat.beq (kind y) 6 then 1 else 0

/-- `{x, y} = {a, b}`. -/
def pairEq (x y a b : ℕ) : Bool := (Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a)

/-- `(a, b, c)` a permutation of `(x, y, z)`. -/
def perm3 (a b c x y z : ℕ) : Bool :=
  (Nat.beq a x && pairEq b c y z) || (Nat.beq a y && pairEq b c x z) || (Nat.beq a z && pairEq b c x y)

/-- The fixed cell `o`'s code: `4·(k0 + 2^64·k1) + 2` for a constant, `4e + 1` for `fp·g^e`, `0` none. -/
noncomputable def statC (D : CD) (o : ℕ) : ℕ := gv wStat D.stat o

/-- Cell `o` holds the constant `(k0, k1)` in block `B`: a fixed cell (`r = 0`), or the atom at
position `r - 1` (`const` on `o`, or `ne` with `o` its product cell, `1`). -/
noncomputable def cstEq (D : CD) (B o r k0 k1 : ℕ) : Bool :=
  bif Nat.beq r 0 then Nat.beq (statC D o) (Nat.add (Nat.mul 4 (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1))) 2)
  else
    let x := atomIn D B (Nat.sub r 1)
    (Nat.beq (kind x) 1 && Nat.beq (c0 x) o && Nat.beq (cstOf D x) (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1))) ||
    (Nat.beq (kind x) 6 && Nat.beq (c2 x) o && Nat.beq k0 1 && Nat.beq k1 0)

/-- The keys an atom row is filed under contain `o`. -/
def keyOf (x o : ℕ) : Bool :=
  natSeq (kind x) fun k ↦
  (Nat.ble 1 k && Nat.ble k 3 && Nat.beq (c0 x) o) || (Nat.beq k 5 && Nat.beq (c0 x) o) ||
  ((Nat.beq k 4 || Nat.beq k 8) && (Nat.beq (c0 x) o || Nat.beq (c1 x) o)) ||
  (Nat.beq k 6 && Nat.beq (c2 x) o) || (Nat.beq k 7 && (Nat.beq (c0 x) o || Nat.beq (c1 x) o)) ||
  ((Nat.beq k 9 || Nat.beq k 10) && Nat.beq (c0 x) o)

/-- Cell `o` holds a word: the header, a fixed cell (`r = 0`), or an atom filed under it. -/
noncomputable def known (D : CD) (B o r : ℕ) : Bool :=
  bif Nat.beq r 0 then Nat.ble o 1 || !Nat.beq (statC D o) 0 else keyOf (atomIn D B (Nat.sub r 1)) o

/-- Cells `a`, `b` hold one word: one cell known, or a `same` atom. -/
noncomputable def same (D : CD) (B a b r : ℕ) : Bool :=
  bif Nat.beq a b then known D B a r
  else
    let x := atomIn D B (Nat.sub r 1)
    !Nat.beq r 0 && Nat.beq (kind x) 4 && pairEq (c0 x) (c1 x) a b

/-- One cell, or a `same` atom (`r ≠ 0`). -/
noncomputable def eqv (D : CD) (B a b r : ℕ) : Bool :=
  bif Nat.beq r 0 then Nat.beq a b
  else
    let x := atomIn D B (Nat.sub r 1)
    Nat.beq (kind x) 4 && pairEq (c0 x) (c1 x) a b

/-- `k0` is the bits of `g^e`. -/
noncomputable def gpEq (P : PowTree) (k0 e : ℕ) : Bool :=
  bif Nat.beq k0 1 then Nat.beq e 0 else Option.rec false (fun x ↦ Nat.beq x e) (PowTree.find P k0)

/-! ## Control statements (`Local.CtlRec`) -/

def ctlIte : ℕ := 1
def ctlMatch : ℕ := 2
def ctlCall : ℕ := 3
def ctlDispatch : ℕ := 4
def ctlCallIf : ℕ := 5
def ctlTail : ℕ := 6
def ctlChained : ℕ := 7
def ctlRet : ℕ := 8
def ctlJumpMatch : ℕ := 9

def cKind (x : ℕ) : ℕ := bits x 0 4
def cBlk (x : ℕ) : ℕ := bits x 4 16
def cQ (x : ℕ) : ℕ := bits x 40 16
def cR (x : ℕ) : ℕ := bits x 56 20
def cTgt (x : ℕ) : ℕ := bits x 76 20
def cSel (x : ℕ) : ℕ := bits x 96 16
def cBase (x : ℕ) : ℕ := bits x 112 20
/-- A call's callee, by its index in `self`. -/
def cCallee (x : ℕ) : ℕ := bits x 132 16

/-- Control statement `i`'s record, if it is a call (`call`, `dispatch`, `callIf`) whose block
encloses `B` (else `0`). -/
noncomputable def callIn (D : CD) (B i : ℕ) : ℕ :=
  let x := gv Local.ctlW D.T.ctls i
  natSeq (cKind x) fun k ↦
  bif Nat.ble ctlCall k && Nat.ble k ctlCallIf && anc D (cBlk x) B then x else 0

/-- Control statement `i`'s record, if it reads a jump table (a `match` through a table, a
`dispatch`) and its block encloses `B` (else `0`). -/
noncomputable def tabIn (D : CD) (B i : ℕ) : ℕ :=
  let x := gv Local.ctlW D.T.ctls i
  natSeq (cKind x) fun k ↦
  bif (Nat.beq k ctlMatch || Nat.beq k ctlDispatch) && anc D (cBlk x) B then x else 0

/-- Arm block `a`'s chained table read, if `a` encloses `B` (else `0`). -/
noncomputable def chainIn (D : CD) (B a : ℕ) : ℕ :=
  bif anc D a B then gv wChain D.chain a else 0

/-- A list of cells packed, `16` bits each, the first lowest. -/
noncomputable def packL (cs : List ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun c _ r ↦ Nat.lor (Nat.land c 65535) (Nat.shiftLeft r 16)) cs

/-- The next frame's cell `o`: `1 + 4c` a value's cell `c`, `2 + 4i` the header cell `i`, `3` a self cell. -/
noncomputable def nxC (D : CD) (o : ℕ) : ℕ := gv wNx D.nx o

/-! ## Instructions -/

/-- `instrOk`'s `XOR`. -/
noncomputable def iXor (D : CD) (B t r1 : ℕ) (a b d : ℕ) : Bool :=
    let x := atomIn D B (Nat.sub r1 1)
    Nat.beq t 3 && !Nat.beq r1 0 && Nat.beq (kind x) 2 && perm3 a b d (c0 x) (c1 x) (c2 x)

/-- `instrOk`'s `MUL`. -/
noncomputable def iMul (D : CD) (P : PowTree) (pc B : ℕ) (t r1 r2 : ℕ) (a b d : ℕ) : Bool :=
    let x := atomIn D B (Nat.sub r1 1)
    (Nat.beq t 10 && !Nat.beq r1 0 && Nat.beq (kind x) 3 && Nat.beq (c0 x) d && pairEq (c1 x) (c2 x) a b) ||
    (Nat.beq t 11 && !Nat.beq r1 0 && Nat.beq (kind x) 6 && Nat.beq (c2 x) d && pairEq (c0 x) (c1 x) a b) ||
    (Nat.beq t 12 && !Nat.beq r1 0 && Nat.beq (kind x) 7 && Nat.beq (c4 x) d && pairEq (c0 x) (c1 x) a b) ||
    (Nat.beq t 13 && !Nat.beq r1 0 && Nat.beq (kind x) 10 && Nat.beq (c0 x) d &&
      (let kw := kwOf D B b r2
       let k0 := bits kw 0 64
       -- `fp[a] = fp·g^(e1)`, as `e1 + 1` (`0`: none): a fixed cell, or the frame address atom `xw`
       natSeq (natSeq (gv wXw D.xw pc) fun w ↦
         bif Nat.beq w 0 then
           (let sa := statC D a; bif Nat.beq (Nat.land sa 3) 1 then Nat.add (Nat.shiftRight sa 2) 1 else 0)
         else (let y := atomIn D B (Nat.sub w 1)
           bif Nat.beq (kind y) 10 && Nat.beq (c0 y) a then Nat.add (c1 y) 1 else 0)) fun e1 ↦
       !Nat.beq e1 0 && Nat.beq (Nat.shiftRight kw 64) 0 &&
         Nat.ble e1 (Nat.add (c1 x) 1) && gpEq P k0 (Nat.sub (Nat.add (c1 x) 1) e1) && cstEq D B b r2 k0 0)) ||
    (Nat.beq t 14 && cstEq D B b r1 1 0 && same D B a d r2) ||
    (Nat.beq t 18 && Nat.ble D.fs d && Nat.beq (nxC D (Nat.sub d D.fs)) 3 &&
      (let sa := statC D a
       let e1 := Nat.shiftRight sa 2
       let kw := kwOf D B b r1
       let k0 := bits kw 0 64
       Nat.beq (Nat.land sa 3) 1 && Nat.beq (Nat.shiftRight kw 64) 0 && Nat.ble e1 D.fs && gpEq P k0 (Nat.sub D.fs e1) &&
         cstEq D B b r1 k0 0))

/-- `instrOk`'s `SET`. -/
noncomputable def iSet (D : CD) (B t r1 : ℕ) (o k0 k1 : ℕ) : Bool :=
  (Nat.beq t 1 || Nat.beq t 2) && cstEq D B o r1 k0 k1 && Nat.blt k0 18446744073709551616

/-- `instrOk`'s `DEREF` of a cell. -/
noncomputable def iCell (D : CD) (P : PowTree) (B t : ℕ) (r1 r2 : ℕ) (o1 o2 o3 : ℕ) : Bool :=
    (Nat.beq t 20 && (let x := atomIn D B (Nat.sub r1 1)
      !Nat.beq r1 0 && Nat.beq (kind x) 5 && Nat.beq (c0 x) o3 && Nat.beq (c1 x) o1 && Nat.beq (aux x) o2)) ||
    (Nat.beq t 21 && (let x := atomIn D B (Nat.sub r1 1)
      !Nat.beq r1 0 && Nat.beq (kind x) 7 && Nat.beq o2 0 &&
        ((Nat.beq (c0 x) o1 && Nat.beq (c2 x) o3) || (Nat.beq (c1 x) o1 && Nat.beq (c3 x) o3)))) ||
    ((Nat.beq t 22 || Nat.beq t 25) && Nat.blt o2 D.ff && (let x := callIn D B (Nat.sub r1 1)
      natSeq (gv wFrame D.frame (Nat.add (Nat.mul (Nat.sub r1 1) D.ff) o2)) fun f ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (cQ x) o1 && Nat.beq (Nat.land f 3) 1 &&
        eqv D B (Nat.shiftRight f 2) o3 r2)) ||
    (Nat.beq t 23 && Nat.blt 0 o2 && Nat.blt o2 256 && (let x := callIn D B (Nat.sub r1 1)
      natSeq (Nat.mul (cCallee x) 256) fun c ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && !Nat.beq (cKind x) ctlDispatch && Nat.beq (cQ x) o1 && Nat.beq o3 o1 &&
        Nat.beq (gv wSelf D.self c) (Nat.add (cTgt x) 2) && Nat.beq (gv wSelf D.self (Nat.add c o2)) 1)) ||
    (Nat.beq t 24 && (let x := callIn D B (Nat.sub r1 1)
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (cQ x) o1 && Nat.beq o2 0 &&
        (let r2x := atomIn D B (Nat.sub r2 1)
         let k0 := bif Nat.beq r2 0 then bits (statC D o3) 2 64 else bif Nat.beq (kind r2x) 1 then bits (cstOf D r2x) 0 64 else 1
         gpEq P k0 (Nat.add D.entry (cR x)) && cstEq D B o3 r2 k0 0))) ||
    (Nat.beq t 26 && (let x := tabIn D B (Nat.sub r1 1)
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (cTgt x) o3 && Nat.beq (cSel x) o1 && Nat.beq (cBase x) o2)) ||
    (Nat.beq t 27 && (let x := chainIn D B r1
      !Nat.beq x 0 && Nat.beq (bits x 0 16) o3 && Nat.beq (bits x 16 16) o1 && Nat.beq (bits x 32 32) o2)) ||
    (Nat.beq t 28 && Nat.beq o2 0 && Nat.beq (statC D o1) (Nat.add (Nat.mul 4 o3) 1) && known D B o3 r1) ||
    (Nat.beq t 29 && Nat.ble D.fs o1 && Nat.beq (nxC D (Nat.sub o1 D.fs)) 3 &&
      (natSeq (nxC D o2) fun n ↦
       (Nat.beq (Nat.land n 3) 1 && eqv D B (Nat.shiftRight n 2) o3 r1) ||
       (Nat.beq (Nat.land n 3) 2 && Nat.beq (Nat.shiftRight n 2) o3 && Nat.ble o3 1)))

/-- `instrOk`'s `DEREF` of the return address. -/
noncomputable def iPc (D : CD) (pc B : ℕ) (t r1 r2 : ℕ) (o1 o2 o3 : ℕ) : Bool :=
    Nat.beq t 32 && Nat.beq o2 0 && (let x := callIn D B (Nat.sub r1 1)
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (cQ x) o1 && Nat.beq (cR x) (Nat.add pc 2)) &&
      known D B o3 r2

/-- `instrOk`'s `DEREF` of the frame pointer. -/
noncomputable def iFp (D : CD) (B t : ℕ) (r1 r2 : ℕ) (o1 o2 o3 : ℕ) : Bool :=
    (Nat.beq t 30 && Nat.beq o2 1 && (let x := callIn D B (Nat.sub r1 1)
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (cQ x) o1) && known D B o3 r2) ||
    (Nat.beq t 31 && Nat.beq o2 0 && known D B o3 r1 &&
      (let s := statC D o1
       Nat.beq (Nat.land s 3) 1 && Nat.beq (statC D (Nat.shiftRight s 2)) 1))

/-- `instrOk`'s `KECCAK`. -/
noncomputable def iKeccak (D : CD) (B t r1 : ℕ) (m0 m1 m2 m3 tail b8 cap out : ℕ) (inOdd outOdd : Bool)
    (oC : LeanVM.Semantics.KeccakOutputCells) : Bool :=
    let x := atomIn D B (Nat.sub r1 1)
    Nat.beq t 40 && !Nat.beq r1 0 && Nat.beq (kind x) 9 && Nat.beq (c0 x) out &&
      Nat.blt m0 65536 && Nat.blt m1 65536 && Nat.blt m2 65536 && Nat.blt m3 65536 &&
      Nat.blt (Nat.add tail 3) 65536 && Nat.blt b8 65536 && Nat.blt (Nat.add cap 3) 65536 &&
      Nat.beq (c1 x) (Nat.add (bif inOdd then 1 else 0) (bif outOdd then 2 else 0)) &&
      Nat.beq (c2 x) oC.cellCount && Nat.beq (wideOf D x) (packL (keccakIns m0 m1 m2 m3 tail b8 cap))

/-- **A non-jump instruction at offset `pc` of block `B` holds by its rule `t` and references
`r1`, `r2`** (and `xw` at `pc` for the rare third): one
small function per instruction kind, which the kernel instantiates alone. -/
noncomputable def instrOk (D : CD) (P : PowTree) (pc B t r1 r2 : ℕ) (ins : OffsetInstruction) : Bool :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) ins (iXor D B t r1) (iMul D P pc B t r1 r2)
    (iSet D B t r1)
    (fun o1 o2 o3 m ↦ LeanVM.Semantics.DerefMode.casesOn (motive := fun _ ↦ Bool) m (iCell D P B t r1 r2 o1 o2 o3)
      (iPc D pc B t r1 r2 o1 o2 o3) (iFp D B t r1 r2 o1 o2 o3))
    (fun _ _ _ ↦ false) (iKeccak D B t r1)

/-- Cell `o` holds a word of `K` in block `B` by the witness `w` (`3` bits of kind, `18` of reference). -/
noncomputable def cellK (D : CD) (B o w : ℕ) : Bool :=
  natSeq (bits w 0 3) fun k ↦
  natSeq (bits w 3 18) fun r ↦
  (Nat.beq k 0 && Nat.ble o 1 && !D.main) ||
  (Nat.beq k 1 && (let s := statC D o; Nat.beq (Nat.land s 3) 1 || (Nat.beq (Nat.land s 3) 2 && Nat.beq (Nat.shiftRight s 66) 0))) ||
  (Nat.beq k 2 && (let x := atomIn D B r
    natSeq (kind x) fun q ↦
    (Nat.beq q 1 && Nat.beq (c0 x) o && Nat.blt (cstOf D x) (Nat.pow 2 64)) ||
    (Nat.beq q 7 && (Nat.beq (c0 x) o || Nat.beq (c1 x) o)) ||
    (Nat.beq q 8 && (Nat.beq (c0 x) o || Nat.beq (c1 x) o)) ||
    (Nat.beq q 10 && Nat.beq (c0 x) o) || (Nat.beq q 6 && Nat.beq (c2 x) o))) ||
  (Nat.beq k 3 && (let x := callIn D B r; !Nat.beq x 0 && Nat.beq (cQ x) o)) ||
  (Nat.beq k 4 && (let x := tabIn D B r; !Nat.beq x 0 && Nat.beq (cTgt x) o)) ||
  (Nat.beq k 5 && (let x := chainIn D B r; !Nat.beq x 0 && Nat.beq (bits x 0 16) o)) ||
  (Nat.beq k 6 && Nat.ble D.fs o && Nat.beq (nxC D (Nat.sub o D.fs)) 3)

/-- A jump's cells `od`, `of` hold words of `K` by its lane's references `w1`, `w2`, and, unless
it is a branch (whose condition is the skeleton's), its cell `oc` by `jw` at its ordinal `jn`. -/
noncomputable def jumpOk (D : CD) (br : Bool) (jn B w1 w2 : ℕ) : OffsetInstruction → Bool
  | .jump oc od of =>
    cellK D B od w1 && cellK D B of w2 && (br || cellK D B oc (gv wJw D.jw jn))
  | _ => false

/-- One offset's lane in block `B` (its run's): its `bid` is `B`, and no obligation (tag `0`), a
jump (tag `41`, its ordinal `jn`; a branch, `42`), or an instruction's rule. -/
noncomputable def laneOk (D : CD) (P : PowTree) (pc jn B lane : ℕ) (ins : OffsetInstruction) : Bool :=
  natSeq (bits lane 16 6) fun t ↦
  natSeq (bits lane 22 21) fun r1 ↦
  natSeq (bits lane 43 21) fun r2 ↦
  Nat.beq (bits lane 0 16) B &&
  bif Nat.beq t 0 then true
  else bif Nat.beq t 41 then jumpOk D false jn B r1 r2 ins
  else bif Nat.beq t 42 then jumpOk D true jn B r1 r2 ins
  else instrOk D P pc B t r1 r2 ins

/-- Lane `l` of offset `pc` in block `B`, then the rest `r` from the chunk `c'` with `k` lanes left
and the chunks `cs`: the jumps' ordinal `jn` counts the jumps (tag `41`). -/
noncomputable def pcLane (D : CD) (P : PowTree) (ins : OffsetInstruction)
    (r : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (pc l c' k : ℕ) (cs : List ℕ) (jn rn e B : ℕ) : Bool :=
  laneOk D P pc jn B l ins &&
    natSeq (bif Nat.beq (bits l 16 6) 41 then Nat.add jn 1 else jn) fun jn ↦ r (Nat.add pc 1) c' k cs jn rn e B

/-- Offset `pc`'s lane in block `B`, then the rest `r`: the current chunk of lanes `cur` with `k`
lanes left, the chunks after it (`64` lanes of `64` bits each), the jumps' ordinal `jn`, the next
run `rn` and the current run's end `e`. -/
noncomputable def pcAt (D : CD) (P : PowTree) (ins : OffsetInstruction)
    (r : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (pc cur k : ℕ) (cs : List ℕ) (jn rn e B : ℕ) : Bool :=
  bif Nat.beq k 0 then
    List.rec (motive := fun _ ↦ Bool) false
      (fun c cs' _ ↦ pcLane D P ins r pc (Nat.land c 18446744073709551615) (Nat.shiftRight c 64) 63 cs' jn rn e B) cs
  else pcLane D P ins r pc (Nat.land cur 18446744073709551615) (Nat.shiftRight cur 64) (Nat.sub k 1) cs jn rn e B

/-- **Every offset of the code passes its lane**, its block that of the layout's run holding it:
at the current run's end `e`, run `rn` starts (its block `B`, its end the next run's start). -/
noncomputable def pcRun (D : CD) (P : PowTree) (code : List OffsetInstruction) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ _ _ _ ↦ true)
    (fun ins _ r pc cur k cs jn rn e B ↦
      bif Nat.beq pc e then
        natSeq (bits (gv Local.runW D.L.runs rn) 20 16) fun B' ↦
        natSeq (bif Nat.blt (Nat.add rn 1) D.L.nr then bits (gv Local.runW D.L.runs (Nat.add rn 1)) 0 20 else D.L.n) fun e' ↦
        pcAt D P ins r pc cur k cs jn (Nat.add rn 1) e' B'
      else pcAt D P ins r pc cur k cs jn rn e B) code

/-- **The local completeness check of a function's offsets.** -/
noncomputable def pcOk (D : CD) (P : PowTree) (f : CompiledFunction) : Bool :=
  pcRun D P f.chunks.flatten 0 0 0 D.T.pcs 0 0 0 0

/-- Offsets `[a, a + n)` of `f`'s code, its whole chunks before `a` dropped unflattened, by the recursors. -/
noncomputable def codeRange (f : CompiledFunction) (a n : ℕ) : List OffsetInstruction :=
  Core.takeR (Core.dropR (Core.flatR (Core.dropR f.chunks (Nat.div a chunkSize))) (Nat.mod a chunkSize)) n

/-- **The check of the offsets `[a, a + n)`** of a large function, `a` a multiple of `64`, from
the walk's state at `a`: the jumps before it `jn`, the next run `rn`, the current run's end `e`
and block `B` (at a run's start, `rn` that run and `e = a`). -/
noncomputable def pcRange (D : CD) (P : PowTree) (f : CompiledFunction) (a n jn rn e B : ℕ) : Bool :=
  pcRun D P (codeRange f a n) a 0 0 (D.T.pcs.drop (Nat.div a 64)) jn rn e B

/-- The run state at offset `pc` (`RunAt`), decided (a few lookups): a range's starting state. -/
noncomputable def runAtB (L : Local.Layout) (pc rn e B : ℕ) : Bool :=
  (Nat.beq pc e && Nat.blt rn L.nr && Nat.beq (L.run rn).x pc) ||
  (Nat.blt 0 rn && Nat.blt (rn - 1) L.nr && Nat.ble (L.run (rn - 1)).x pc && Nat.blt pc (L.rEnd (rn - 1)) &&
    Nat.beq e (L.rEnd (rn - 1)) && Nat.beq B (L.run (rn - 1)).b)

/-- Consecutive ranges `(a, n, jn, rn, e, B)` (`pcRange`'s) from offset `a`, each starting at a
multiple of `64` in its run state, the last reaching the layout's end. -/
noncomputable def cutsCover (L : Local.Layout) : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | a, [] => Nat.ble L.n a
  | a, c :: cs => Nat.beq c.1 a && Nat.beq (a % 64) 0 && runAtB L a c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 &&
      cutsCover L (a + c.2.1) cs

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
