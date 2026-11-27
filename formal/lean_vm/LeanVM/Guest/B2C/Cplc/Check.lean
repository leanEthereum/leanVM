/-
  LeanVM.Guest.B2C.Cplc.Check

  The local completeness check of one compiled function: each instruction it runs on a path is
  justified by one static fact of the statements of its block and its ancestors.
-/

module

public import LeanVM.Guest.Packed.PTree
public import LeanVM.Guest.Code
public import LeanVM.Guest.ExecCore

/-!
# The offsets' justifications

A function's certificate (`CD`, written by `scripts/cplc`) gives each offset a lane of `64` bits:
its block (`16` bits, pre-order), a rule tag (`6` bits) and two references (`21` bits each), and
the facts the references name, in packed trees keyed by number: the atoms of the body in
pre-order (`atoms`: kind, block, the block's `hi`, cells, a constant's limbs; `wide`: a `KECCAK`'s
cells), the calls (`calls`: block, `hi`, frame pointer cell, return pc) and their frames' cells
(`frame`, by call and offset: an argument's or return's cell, a self cell), the table reads
(`tabs`), the chained arms' reads (`chain`, by arm block), the fixed cells (`stat`), a loop
helper's next frame (`nx`), and the witnesses of the jumps' cells (`jw`, by offset). A fact is in
scope at block `B` when its block `b` has `b ≤ B < hi`.

`pcOk` walks the code and the lanes together, a lane at a time, with loose numbers as state:
each offset of tag `0` carries no obligation (no path runs it, or the skeleton never passes it);
each other one passes its rule (`instrOk`, `jumpOk`).
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-- A function's certificate. -/
structure CD where
  fs : ℕ
  main : Bool
  /-- The entry pc: the return pcs are absolute. -/
  entry : ℕ
  atoms : PTree
  wide : PTree
  calls : PTree
  frame : PTree
  tabs : PTree
  chain : PTree
  stat : PTree
  nx : PTree
  jw : PTree
  xw : PTree

/-- Bits `[o, o + w)` of `x`. -/
def bits (x o w : ℕ) : ℕ := Nat.land (Nat.shiftRight x o) (Nat.sub (Nat.pow 2 w) 1)

/-- The value at `k`, `0` if none. -/
noncomputable def gv (w : ℕ) (t : PTree) (k : ℕ) : ℕ := natSeq k fun k ↦ Option.getD (PTree.get w t k) 0

/-- Slot widths. -/
def wAtom : ℕ := 248
def wWide : ℕ := 512
def wCall : ℕ := 80
def wFrame : ℕ := 24
def wTab : ℕ := 96
def wStat : ℕ := 136
def wNx : ℕ := 24
def wJw : ℕ := 72
def wXw : ℕ := 24

/-! ## Facts -/

/-- Atom `a`'s row, if its block encloses `B` (else `0`, kind none). -/
noncomputable def atomIn (D : CD) (B a : ℕ) : ℕ :=
  natSeq (gv wAtom D.atoms a) fun x ↦
  bif Nat.ble (bits x 4 16) B && Nat.blt B (bits x 20 16) then x else 0

def kind (x : ℕ) : ℕ := bits x 0 4
def c0 (x : ℕ) : ℕ := bits x 36 16
def c1 (x : ℕ) : ℕ := bits x 52 16
def c2 (x : ℕ) : ℕ := bits x 68 16
def c3 (x : ℕ) : ℕ := bits x 84 16
def c4 (x : ℕ) : ℕ := bits x 100 16
def lo0 (x : ℕ) : ℕ := bits x 116 64
def lo1 (x : ℕ) : ℕ := bits x 180 64

/-- `{x, y} = {a, b}`. -/
def pairEq (x y a b : ℕ) : Bool := (Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a)

/-- `(a, b, c)` a permutation of `(x, y, z)`. -/
def perm3 (a b c x y z : ℕ) : Bool :=
  (Nat.beq a x && pairEq b c y z) || (Nat.beq a y && pairEq b c x z) || (Nat.beq a z && pairEq b c x y)

/-- The fixed cell `o`'s code: `4·(k0 + 2^64·k1) + 2` for a constant, `4e + 1` for `fp·g^e`, `0` none. -/
noncomputable def statC (D : CD) (o : ℕ) : ℕ := gv wStat D.stat o

/-- Cell `o` holds the constant `(k0, k1)` in block `B`: a fixed cell (`r = 0`), or atom `r - 1`
(`const` on `o`, or `ne` with `o` its product cell, `1`). -/
noncomputable def cstEq (D : CD) (B o r k0 k1 : ℕ) : Bool :=
  bif Nat.beq r 0 then Nat.beq (statC D o) (Nat.add (Nat.mul 4 (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1))) 2)
  else
    natSeq (atomIn D B (Nat.sub r 1)) fun x ↦
    (Nat.beq (kind x) 1 && Nat.beq (c0 x) o && Nat.beq (lo0 x) k0 && Nat.beq (lo1 x) k1) ||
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
  else natSeq (atomIn D B (Nat.sub r 1)) fun x ↦ !Nat.beq r 0 && Nat.beq (kind x) 4 && pairEq (c0 x) (c1 x) a b

/-- One cell, or a `same` atom (`r ≠ 0`). -/
noncomputable def eqv (D : CD) (B a b r : ℕ) : Bool :=
  bif Nat.beq r 0 then Nat.beq a b
  else natSeq (atomIn D B (Nat.sub r 1)) fun x ↦ Nat.beq (kind x) 4 && pairEq (c0 x) (c1 x) a b

/-- `k0` is the bits of `g^e`. -/
noncomputable def gpEq (P : PowTree) (k0 e : ℕ) : Bool :=
  bif Nat.beq k0 1 then Nat.beq e 0 else Option.rec false (fun x ↦ Nat.beq x e) (PowTree.find P k0)

/-- Call `i`'s row, if its block encloses `B`. -/
noncomputable def callIn (D : CD) (B i : ℕ) : ℕ :=
  natSeq (gv wCall D.calls i) fun x ↦
  bif Nat.ble (bits x 0 16) B && Nat.blt B (bits x 16 16) then x else 0

/-- A list of cells packed, `16` bits each, the first lowest. -/
def packL : List ℕ → ℕ
  | [] => 0
  | c :: cs => Nat.lor (Nat.land c 65535) (Nat.shiftLeft (packL cs) 16)

/-- The next frame's cell `o`: `1 + 4c` a value's cell `c`, `2 + 4i` the header cell `i`, `3` a self cell. -/
noncomputable def nxC (D : CD) (o : ℕ) : ℕ := gv wNx D.nx o

/-! ## Instructions -/

/-- **A non-jump instruction at offset `pc` of block `B` holds by its rule `t` and references
`r1`, `r2`** (and `xw` at `pc` for the rare third). -/
noncomputable def instrOk (D : CD) (P : PowTree) (pc B t r1 r2 : ℕ) : OffsetInstruction → Bool
  | .set o k0 k1 => (Nat.beq t 1 || Nat.beq t 2) && cstEq D B o r1 k0 k1
  | .xor a b d =>
    natSeq (atomIn D B (Nat.sub r1 1)) fun x ↦
    Nat.beq t 3 && !Nat.beq r1 0 && Nat.beq (kind x) 2 && perm3 a b d (c0 x) (c1 x) (c2 x)
  | .mul a b d =>
    natSeq (atomIn D B (Nat.sub r1 1)) fun x ↦
    (Nat.beq t 10 && !Nat.beq r1 0 && Nat.beq (kind x) 3 && Nat.beq (c0 x) d && pairEq (c1 x) (c2 x) a b) ||
    (Nat.beq t 11 && !Nat.beq r1 0 && Nat.beq (kind x) 6 && Nat.beq (c2 x) d && pairEq (c0 x) (c1 x) a b) ||
    (Nat.beq t 12 && !Nat.beq r1 0 && Nat.beq (kind x) 7 && Nat.beq (c4 x) d && pairEq (c0 x) (c1 x) a b) ||
    (Nat.beq t 13 && !Nat.beq r1 0 && Nat.beq (kind x) 10 && Nat.beq (c0 x) d &&
      (natSeq (statC D b) fun s ↦
       natSeq (bits s 2 64) fun k0 ↦
       natSeq (natSeq (gv wXw D.xw pc) fun w ↦
         bif Nat.beq w 0 then (natSeq (statC D a) fun sa ↦ bif Nat.beq (Nat.land sa 3) 1 then Nat.shiftRight sa 2 else 0)
         else (natSeq (atomIn D B (Nat.sub w 1)) fun y ↦ bif Nat.beq (kind y) 10 && Nat.beq (c0 y) a then c1 y else 0)) fun e1 ↦
       !Nat.beq e1 0 && Nat.beq (Nat.land s 3) 2 && Nat.beq (Nat.shiftRight s 66) 0 &&
         Nat.ble e1 (c1 x) && gpEq P k0 (Nat.sub (c1 x) e1) && cstEq D B b r2 k0 0)) ||
    (Nat.beq t 14 && cstEq D B b r1 1 0 && same D B a d r2) ||
    (Nat.beq t 18 && Nat.ble D.fs d && Nat.beq (nxC D (Nat.sub d D.fs)) 3 &&
      (natSeq (statC D a) fun sa ↦
       natSeq (Nat.shiftRight sa 2) fun e1 ↦
       natSeq (statC D b) fun s ↦
       natSeq (bits s 2 64) fun k0 ↦
       Nat.beq (Nat.land sa 3) 1 && Nat.ble e1 D.fs && gpEq P k0 (Nat.sub D.fs e1) && cstEq D B b r1 k0 0))
  | .deref o1 o2 o3 .cell =>
    (Nat.beq t 20 && (natSeq (atomIn D B (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && Nat.beq (kind x) 5 && Nat.beq (c0 x) o3 && Nat.beq (c1 x) o1 && Nat.beq (c2 x) o2)) ||
    (Nat.beq t 21 && (natSeq (atomIn D B (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && Nat.beq (kind x) 7 && Nat.beq o2 0 &&
        ((Nat.beq (c0 x) o1 && Nat.beq (c2 x) o3) || (Nat.beq (c1 x) o1 && Nat.beq (c3 x) o3)))) ||
    ((Nat.beq t 22 || Nat.beq t 25) && (natSeq (callIn D B (Nat.sub r1 1)) fun x ↦
      natSeq (gv wFrame D.frame (Nat.add (Nat.mul (Nat.sub r1 1) 256) o2)) fun f ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (bits x 32 16) o1 && Nat.beq (Nat.land f 3) 1 &&
        eqv D B (Nat.shiftRight f 2) o3 r2)) ||
    (Nat.beq t 23 && (natSeq (callIn D B (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (bits x 32 16) o1 && Nat.beq o3 o1 &&
        Nat.beq (gv wFrame D.frame (Nat.add (Nat.mul (Nat.sub r1 1) 256) o2)) 2)) ||
    (Nat.beq t 24 && (natSeq (callIn D B (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (bits x 32 16) o1 && Nat.beq o2 0 &&
        (natSeq (atomIn D B (Nat.sub r2 1)) fun r2x ↦
         natSeq (bif Nat.beq r2 0 then bits (statC D o3) 2 64 else bif Nat.beq (kind r2x) 1 then lo0 r2x else 1) fun k0 ↦
         gpEq P k0 (bits x 48 20) && cstEq D B o3 r2 k0 0))) ||
    (Nat.beq t 26 && (natSeq (gv wTab D.tabs (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && Nat.ble (bits x 0 16) B && Nat.blt B (bits x 16 16) && Nat.beq (bits x 32 16) o3 &&
        Nat.beq (bits x 48 16) o1 && Nat.beq (bits x 64 32) o2)) ||
    (Nat.beq t 27 && (natSeq (gv wTab D.chain r1) fun x ↦
      Nat.ble r1 B && Nat.blt B (bits x 16 16) && !Nat.beq x 0 && Nat.beq (bits x 32 16) o3 &&
        Nat.beq (bits x 48 16) o1 && Nat.beq (bits x 64 32) o2)) ||
    (Nat.beq t 28 && Nat.beq o2 0 && Nat.beq (statC D o1) (Nat.add (Nat.mul 4 o3) 1) && known D B o3 r1) ||
    (Nat.beq t 29 && Nat.ble D.fs o1 && Nat.beq (nxC D (Nat.sub o1 D.fs)) 3 &&
      (natSeq (nxC D o2) fun n ↦
       (Nat.beq (Nat.land n 3) 1 && eqv D B (Nat.shiftRight n 2) o3 r1) ||
       (Nat.beq (Nat.land n 3) 2 && Nat.beq (Nat.shiftRight n 2) o3 && Nat.ble o3 1)))
  | .deref o1 o2 o3 .fp =>
    (Nat.beq t 30 && Nat.beq o2 1 && (natSeq (callIn D B (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (bits x 32 16) o1) && known D B o3 r2) ||
    (Nat.beq t 31 && Nat.beq o2 0 && known D B o3 r1 &&
      (natSeq (statC D o1) fun s ↦
       Nat.beq (Nat.land s 3) 1 && Nat.beq (statC D (Nat.shiftRight s 2)) 1))
  | .deref o1 o2 o3 .pc =>
    Nat.beq t 32 && Nat.beq o2 0 && (natSeq (callIn D B (Nat.sub r1 1)) fun x ↦
      !Nat.beq r1 0 && !Nat.beq x 0 && Nat.beq (bits x 32 16) o1 && Nat.beq (bits x 48 20) (Nat.add (Nat.add D.entry pc) 2)) &&
      known D B o3 r2
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oC =>
    natSeq (atomIn D B (Nat.sub r1 1)) fun x ↦
    Nat.beq t 40 && !Nat.beq r1 0 && Nat.beq (kind x) 9 && Nat.beq (c0 x) out &&
      Nat.beq (c1 x) (Nat.add (bif inOdd then 1 else 0) (bif outOdd then 2 else 0)) &&
      Nat.beq (gv wWide D.wide (Nat.sub r1 1)) (packL (keccakIns m0 m1 m2 m3 tail b8 cap ++ keccakOuts out oC.cellCount))
  | .jump .. => false

/-- Cell `o` holds a word of `K` in block `B` by the witness `w` (`3` bits of kind, `18` of reference). -/
noncomputable def cellK (D : CD) (B o w : ℕ) : Bool :=
  natSeq (bits w 0 3) fun k ↦
  natSeq (bits w 3 18) fun r ↦
  (Nat.beq k 0 && Nat.ble o 1 && !D.main) ||
  (Nat.beq k 1 && (natSeq (statC D o) fun s ↦ Nat.beq (Nat.land s 3) 1 || (Nat.beq (Nat.land s 3) 2 && Nat.beq (Nat.shiftRight s 66) 0))) ||
  (Nat.beq k 2 && (natSeq (atomIn D B r) fun x ↦
    natSeq (kind x) fun q ↦
    (Nat.beq q 1 && Nat.beq (c0 x) o && Nat.beq (lo1 x) 0) ||
    (Nat.beq q 7 && (Nat.beq (c0 x) o || Nat.beq (c1 x) o)) ||
    (Nat.beq q 8 && (Nat.beq (c0 x) o || Nat.beq (c1 x) o)) ||
    (Nat.beq q 10 && Nat.beq (c0 x) o) || (Nat.beq q 6 && Nat.beq (c2 x) o))) ||
  (Nat.beq k 3 && (natSeq (callIn D B r) fun x ↦ !Nat.beq x 0 && Nat.beq (bits x 32 16) o)) ||
  (Nat.beq k 4 && (natSeq (gv wTab D.tabs r) fun x ↦
    Nat.ble (bits x 0 16) B && Nat.blt B (bits x 16 16) && Nat.beq (bits x 32 16) o)) ||
  (Nat.beq k 5 && (natSeq (gv wTab D.chain r) fun x ↦
    Nat.ble r B && Nat.blt B (bits x 16 16) && Nat.beq (bits x 32 16) o)) ||
  (Nat.beq k 6 && Nat.ble D.fs o && Nat.beq (nxC D (Nat.sub o D.fs)) 3)

/-- A jump's three cells hold words of `K`, by the witnesses at its offset. -/
noncomputable def jumpOk (D : CD) (pc B : ℕ) : OffsetInstruction → Bool
  | .jump oc od of =>
    natSeq (gv wJw D.jw pc) fun w ↦
    cellK D B oc (bits w 0 21) && cellK D B od (bits w 21 21) && cellK D B of (bits w 42 21)
  | _ => false

/-- One offset's lane: no obligation (tag `0`), a jump (tag `41`; a branch, `42`, its condition the
skeleton's), or an instruction's rule. -/
noncomputable def laneOk (D : CD) (P : PowTree) (pc lane : ℕ) (ins : OffsetInstruction) : Bool :=
  natSeq (bits lane 16 6) fun t ↦
  bif Nat.beq t 0 then true
  else bif Nat.beq t 41 then jumpOk D pc (bits lane 0 16) ins
  else bif Nat.beq t 42 then (match ins with
    | .jump _ od of => natSeq (gv wJw D.jw pc) fun w ↦ natSeq (bits lane 0 16) fun B ↦
        cellK D B od (bits w 21 21) && cellK D B of (bits w 42 21)
    | _ => false)
  else instrOk D P pc (bits lane 0 16) t (bits lane 22 21) (bits lane 43 21) ins

/-- **Every offset of the code passes its lane**: the code from offset `pc`, the current chunk of
lanes `cur` with `k` lanes left, the chunks after it (`64` lanes of `64` bits each). -/
noncomputable def pcRun (D : CD) (P : PowTree) (code : List OffsetInstruction) :
    ℕ → ℕ → ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ ↦ true)
    (fun ins _ r pc cur k cs ↦
      bif Nat.beq k 0 then
        List.rec (motive := fun _ ↦ Bool) false
          (fun c cs' _ ↦ natSeq (Nat.land c 18446744073709551615) fun l ↦ laneOk D P pc l ins &&
            natSeq (Nat.shiftRight c 64) fun c' ↦ r (Nat.add pc 1) c' 63 cs') cs
      else natSeq (Nat.land cur 18446744073709551615) fun l ↦ laneOk D P pc l ins &&
        natSeq (Nat.shiftRight cur 64) fun c' ↦ r (Nat.add pc 1) c' (Nat.sub k 1) cs) code

/-- **The local completeness check of a function's offsets.** -/
noncomputable def pcOk (D : CD) (P : PowTree) (f : CompiledFunction) (lanes : List ℕ) : Bool :=
  pcRun D P f.chunks.flatten 0 0 0 lanes

end
end LeanVM.Guest.B2C.Cplc
