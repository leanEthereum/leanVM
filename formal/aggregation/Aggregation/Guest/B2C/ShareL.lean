/-
  Aggregation.Guest.B2C.ShareL

  The sharing check by a local certificate: one walk of a core body's positions, each value's
  facts checked where it first occurs and its sharing justified there.
-/

module

public import Aggregation.Guest.Local.Fold
public import Aggregation.Guest.B2C.ShareDefs
public import Aggregation.Guest.B2C.Tail
public import Aggregation.Guest.Packed.Lanes

/-!
# The local sharing check

The compiler puts several values in one frame cell; on the honest memory a cell holds one word,
so the values a path names in one cell must be equal. A cell holding one value needs nothing. A
**shared** value (in a cell with others, or in a fixed constant cell) is justified once, where it
first occurs (its **home**, the values being numbered in order of first occurrence, so the walk
knows a home as the next number), by one of:

* `root`: no other shared value of its cell can come before it on a path: it is the first site
  of its cell, or the sites before it are in earlier arms of its innermost branch (its cell's
  first site is after the branch, the previous one before its arm);
* `eq`: a `copy` or `assert ==` with another shared value of the cell, justified before it;
* `constK`: its `SET` constant is its fixed cell's (`Plumb.stat`);
* `constA`, `key`: an **anchor**, an earlier atom whose block holds this home, gives its cell
  the same constant, or the same operation of the same input cells (a sum, a product, a load, a
  `KECCAK` output), and its inputs are justified before it.

Every other occurrence of a shared value lies after its home, in its home's block (the home
dominates it). The certificate (`Tabs`, tables of lanes in blocks) gives each value its cell and shared
index, each shared value its home, block end, justification, and its neighbours at its cell in
home order (a list whose head the cell's owner lane names); each cell its owner; the fixed
constants; the anchors, by position. The walk (`Local.foldL`) visits positions in pre-order with
a state of two numbers: the next value number, the next anchor.
## The modules

* `ShareDefs`: the definitions the check shares with its consumers (bit sets, the certificate's
  lists, keys' input cells); `ShareFacts`: their facts.
* `ShareL` (here): the check, `shareCheckL`, its once-per-function part `staticL` and its walk;
  `ShareLSeg`: the walk in pieces, each its own kernel evaluation, joined.
* `ShareChecked`: the check holds on a compiled function's data, what the generated glue proves.
* `ShareLSpec`, `ShareLHome`: the check unpacked into propositions, position by position and home
  by home; `ShareLAtom`: what an atom's operand says of its word.
* `ShareLSound`: on every returning path, one word per cell (`path_of_check`); `ShareLStatic`:
  the values' cells and the lists (`staticD_of_check`).
* `ShareLink`: from both, `ShareOk`, the structure the proofs read (`ShareOk.lean`).
-/

namespace LeanVM.Guest.B2C.ShareL

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Local LeanVM.Guest.Check
open LeanVM.Guest.Packed (fld fld_lt)
open LeanVM.Guest.Exec

@[expose] public section

/-! ## Lanes -/

/-- Block `i` of a list of blocks (`0` past its end). -/
noncomputable def nthR (bs : List ℕ) (i : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0) (fun b _ r i ↦ bif Nat.beq i 0 then b else r (Nat.sub i 1)) bs i

/-- Group `i` of a list of groups (`[]` past its end). -/
noncomputable def nthG (gs : List (List ℕ)) (i : ℕ) : List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ []) (fun g _ r i ↦ bif Nat.beq i 0 then g else r (Nat.sub i 1)) gs i

/-- Lane `k` of a table of `w`-bit lanes, in blocks of `2^b` lanes, in groups of `2^c` blocks: the block
number forced first by the recursor, so that the lanes of one block read one cached block. -/
noncomputable def tget (w b c : ℕ) (t : List (List ℕ)) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) (pick w b c t 0 k) (fun i _ ↦ pick w b c t (Nat.succ i) k) (Nat.shiftRight k b)
where
  /-- Lane `k` of block `i`. -/
  pick (w b c : ℕ) (t : List (List ℕ)) (i k : ℕ) : ℕ :=
    Nat.mod (Nat.shiftRight (nthR (nthG t (Nat.shiftRight i c)) (Nat.mod i (Nat.pow 2 c)))
      (Nat.mul w (Nat.mod k (Nat.pow 2 b)))) (Nat.pow 2 w)

/-- A function's sharing certificate: five tables of lanes (`tget`), each lane a record of fields
at fixed bits, read by the accessors below (`Packed.fld`), which the generator's encoder
(`GuestCert`'s `ShareX.tabs`) mirrors.

* `vl`, by value (`vLane`, 80 bits): its cell `[0, 16)` (`vCell`); its shared index + 1
  `[16, 34)` (`vSh`, `0` if not shared); a shared value's home position `[34, 52)` (`vHp`), operand
  `[52, 60)` (`vHj`) and home block end `[60, 78)` (`vSe`).
* `sl`, by shared index (`sLane`, 144 bits): the cell `[0, 16)` (`sCell`), home position
  `[16, 34)` (`sHp`) and operand `[34, 42)` (`sHj`); bits `[42, 60)` unused; the justification's
  kind `[60, 63)` (`sKind`); the values before and after it at its cell in home order, value + 1
  or `0` for none, `[63, 81)` and `[81, 99)` (`sPrev`, `sNext`); the cell's first home position
  `[99, 117)` (`sHead`); the justification's fixed constant or anchor `[117, 137)` (`sAux`).
* `ot`, by cell (`oLane`, 24 bits): its kind `[0, 2)`, `0` a free cell (no value), `1` one value,
  `2` shared, `3` a fixed constant; above it, `[2, 24)`, the value (one value) or the first shared
  value + 1 (`0` if none).
* `st`, the fixed constants, `Plumb.stat`'s `PC.k` entries in order (`tLane`, 160 bits): the cell
  `[0, 16)` (`tO`) and the limbs `[16, 80)`, `[80, 144)` (`tK0`, `tK1`).
* `an`, the anchors the justifications cite, by position (`aLane`, 432 bits): position `[0, 18)`
  (`aP`), block end `[18, 36)` (`aE`), cell `[36, 52)` (`aCell`), operand `[52, 60)` (`aJ`),
  operation `[60, 76)` (`aOp`), constant or not `[76, 77)` (`aConst`), and the input cells
  (`packCells`, `[80, 304)`, `aIns`) or the constant's limbs (`[304, 368)`, `[368, 432)`, `aK0`,
  `aK1`). -/
structure Tabs where
  vl : List (List ℕ)
  sl : List (List ℕ)
  ot : List (List ℕ)
  st : List (List ℕ)
  an : List (List ℕ)
  /-- The number of fixed constants. -/
  nst : ℕ
  /-- The number of anchors. -/
  nat : ℕ
  /-- The number of values (`Cert.locs`'s length, checked once). -/
  nv : ℕ
  /-- The body's end, one past its last position (the body starting at `1`, the parameters at
  `0`). -/
  e : ℕ
  /-- The arms' ends, in the order the arms start. -/
  ends : List ℕ

namespace Tabs

/-- Value `v`'s lane. -/
noncomputable def vLane (T : Tabs) (v : ℕ) : ℕ := tget (nat_lit 80) (nat_lit 8) (nat_lit 5) T.vl v

/-- Shared value `i`'s lane, `i` its shared index. -/
noncomputable def sLane (T : Tabs) (i : ℕ) : ℕ := tget (nat_lit 144) (nat_lit 6) (nat_lit 5) T.sl i

/-- Cell `c`'s owner lane. -/
noncomputable def oLane (T : Tabs) (c : ℕ) : ℕ := tget (nat_lit 24) (nat_lit 8) (nat_lit 5) T.ot c

/-- Fixed constant `n`'s lane. -/
noncomputable def tLane (T : Tabs) (n : ℕ) : ℕ := tget (nat_lit 160) (nat_lit 6) (nat_lit 5) T.st n

/-- Anchor `k`'s lane. -/
noncomputable def aLane (T : Tabs) (k : ℕ) : ℕ := tget (nat_lit 432) (nat_lit 4) (nat_lit 5) T.an k

end Tabs

/-! ### Fields -/

def sCell (s : ℕ) : ℕ := Nat.mod s (nat_lit 65536)
def sHp (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 16)) (nat_lit 262144)
def sHj (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 34)) (nat_lit 256)
def sKind (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 60)) (nat_lit 8)
def sPrev (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 63)) (nat_lit 262144)
def sNext (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 81)) (nat_lit 262144)
def sHead (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 99)) (nat_lit 262144)
def sAux (s : ℕ) : ℕ := Nat.mod (Nat.shiftRight s (nat_lit 117)) (nat_lit 1048576)

def aP (a : ℕ) : ℕ := Nat.mod a (nat_lit 262144)
def aE (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 18)) (nat_lit 262144)
def aCell (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 36)) (nat_lit 65536)
def aJ (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 52)) (nat_lit 256)
def aOp (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 60)) (nat_lit 65536)
def aConst (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 76)) (nat_lit 2)
def aIns (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 80)) (nat_lit 26959946667150639794667015087019630673637144422540572481103610249216)
def aK0 (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 304)) (nat_lit 18446744073709551616)
def aK1 (a : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (nat_lit 368)) (nat_lit 18446744073709551616)

def tO (x : ℕ) : ℕ := Nat.mod x (nat_lit 65536)
def tK0 (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (nat_lit 16)) (nat_lit 18446744073709551616)
def tK1 (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (nat_lit 80)) (nat_lit 18446744073709551616)

/-- A value's cell, shared index + 1, home position, operand and home block end, from its lane. -/
def vCell (x : ℕ) : ℕ := Nat.mod x (nat_lit 65536)
def vSh (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (nat_lit 16)) (nat_lit 262144)
def vHp (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (nat_lit 34)) (nat_lit 262144)
def vHj (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (nat_lit 52)) (nat_lit 256)
def vSe (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (nat_lit 60)) (nat_lit 262144)

/-- The kinds of justification. -/
def kRoot : ℕ := 0
def kEq : ℕ := 1
def kConstK : ℕ := 2
def kConstA : ℕ := 3
def kKey : ℕ := 4

/-! ## A statement's values -/

/-- `l ++ l'`, by the recursor. -/
noncomputable def appR {α : Type} (l l' : List α) : List α :=
  List.rec (motive := fun _ ↦ List α) l' (fun a _ r ↦ a :: r) l

theorem appR_eq {α : Type} (l l' : List α) : appR l l' = l ++ l' := by
  induction l with
  | nil => rfl
  | cons a l ih => show a :: appR l l' = _; rw [ih]; rfl

/-- An atom's values in numbering order (`Atom.vals`), lists joined by the recursor. -/
noncomputable def atomVals (a : Core.Atom) : List V :=
  match a with
  | .keccak ins outs _ _ => appR ins outs
  | .frameAddr p run => p :: run
  | a => a.vals

theorem atomVals_eq (a : Core.Atom) : atomVals a = a.vals := by
  cases a <;> simp [atomVals, appR_eq, Core.Atom.vals]

/-- The values a statement names at its own position, in numbering order (`Stmt.vals`). -/
noncomputable def ownVals : Stmt → List V
  | .atom a => atomVals a
  | .ite c _ _ => [c]
  | .match_ x _ => [x]
  | .call _ args rets => appR args rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: appR args rets
  | .ret vs => vs

/-- The constant operand `i` of an atom is given, as limbs. -/
noncomputable def constAt (a : Core.Atom) (i : ℕ) : Option (ℕ × ℕ) :=
  match a with
  | .const _ x => bif Nat.beq i 0 then some (limbNat x 0, limbNat x 1) else none
  | .assertNe _ _ _ => bif Nat.beq i 2 then some (1, 0) else none
  | _ => none

/-- The value operand `i` of a `copy` or `assert ==` equals. -/
def eqAt (a : Core.Atom) (i : ℕ) : Option V :=
  match a with
  | .copy d s => bif Nat.beq i 0 then some s else bif Nat.beq i 1 then some d else none
  | .assertEq x y => bif Nat.beq i 0 then some y else bif Nat.beq i 1 then some x else none
  | _ => none

/-- The key operand `i` of an atom is the output of: a sum (`0`), a product (`1`), a load at
offset `off` (`off + 56`), a `KECCAK` output cell (`keccakOp`), of the inputs given. -/
def keyAt (a : Core.Atom) (i : ℕ) : Option (ℕ × List V) :=
  match a with
  | .add d x y => bif Nat.beq i 0 then some (0, [x, y]) else bif Nat.beq i 1 then some (0, [d, y])
      else bif Nat.beq i 2 then some (0, [d, x]) else none
  | .mul _ x y => bif Nat.beq i 0 then some (1, [x, y]) else none
  | .load _ p off => bif Nat.beq i 0 then some (off + 56, [p]) else none
  | .keccak ins outs inOdd outOdd =>
      bif Nat.ble ins.length i && Nat.blt (i - ins.length) outs.length then
        some (keccakOp (i - ins.length) inOdd outOdd, ins) else none
  | _ => none

/-! ## The function's constants -/

/-- What the walk reads of the function besides the tables. -/
structure FnK where
  T : Tabs
  /-- The frame size. -/
  fs : ℕ
  /-- The next frame's cells a tail call's arguments may sit in. -/
  nx : List ℕ
  /-- The fixed frame pointer cells (a bit set). -/
  fc : ℕ
  /-- The temporaries by cell. -/
  tt : Trie ℕ
  /-- The frame runs' values and cells. -/
  runs : List (ℕ × ℕ)
  /-- A bound on every value's cell: `mainCells` in `main`, else `cellLimit`. -/
  mb : ℕ

/-- The cells a lane holds: 16 bits. -/
def cellLimit : ℕ := 65536

/-- The most anchors at one position (`anchorsOk`'s fuel; `ShareX.tabs` fails past it). -/
def anchorFuel : ℕ := 32

section Walk

variable (K : FnK)

/-- Value `v`'s lane. -/
noncomputable def vlane (v : ℕ) : ℕ := K.T.vLane v

/-- Value `v`'s cell. -/
noncomputable def cellOf (v : ℕ) : ℕ := vCell (vlane K v)

/-- Value `w`, an input of a home at operand `i` of position `q`, holds its cell's word by then:
in a cell of its own, or justified before (an earlier home, or a root earlier at `q`). -/
noncomputable def known (q i w : ℕ) : Bool :=
  let x := vlane K w
  bif Nat.beq (vSh x) 0 then Nat.ble 2 (vCell x)
  else
    let s := K.T.sLane (vSh x - 1)
    Nat.ble 2 (sCell s) && (Nat.blt (sHp s) q || (Nat.beq (sHp s) q &&
      (Nat.beq (sKind s) kRoot || Nat.blt (sHj s) i)))

/-- A key's input cells, as the anchors pack them. -/
noncomputable def keyPack (op : ℕ) (ins : List V) : ℕ :=
  packCells (keyCells op (mapR (fun w ↦ cellOf K w.idx) ins))

/-- The justification of a shared home (lane `s`) at operand `i` of statement `st` at `q`, in
cell `c` whose owner lane is `o`. -/
noncomputable def justOk (st : Stmt) (q i c s o : ℕ) : Bool :=
  let k := sKind s
  bif Nat.beq k kRoot then !Nat.beq (Nat.mod o 4) 3
  else match st with
  | .atom a =>
    bif Nat.beq k kEq then
      (match eqAt a i with
        | some u => let x := vlane K u.idx;
            !Nat.beq (vSh x) 0 && Nat.beq (vCell x) c && known K q i u.idx
        | none => false)
    else bif Nat.beq k kConstK then
      (match constAt a i with
        | some y => let t := K.T.tLane (sAux s);
            Nat.blt (sAux s) K.T.nst && Nat.beq (tO t) c && Nat.beq (tK0 t) y.1 && Nat.beq (tK1 t) y.2
        | none => false)
    else bif Nat.beq k kConstA then
      (match constAt a i with
        | some y => let an := K.T.aLane (sAux s);
            Nat.blt (sAux s) K.T.nat && Nat.beq (aConst an) 1 && Nat.beq (aCell an) c &&
              Nat.beq (aK0 an) y.1 && Nat.beq (aK1 an) y.2 && Nat.blt (aP an) q && Nat.blt q (aE an)
        | none => false)
    else bif Nat.beq k kKey then
      (match keyAt a i with
        | some (op, ins) => let an := K.T.aLane (sAux s);
            Nat.blt (sAux s) K.T.nat && Nat.beq (aConst an) 0 && Nat.beq (aCell an) c &&
              Nat.beq (aOp an) op && Nat.beq (aIns an) (keyPack K op ins) &&
              Nat.blt (aP an) q && Nat.blt q (aE an) && allR (fun w ↦ known K q i w.idx) ins
        | none => false)
    else false
  | _ => false

/-- A shared home, of shared index `si` (+ 1) in cell `c` (owner lane `o`): its lane's home, its
place in its cell's list, its justification. -/
noncomputable def sharedOk (st : Stmt) (q i : ℕ) (cx : Ctx) (v c si o : ℕ) : Bool :=
  let s := K.T.sLane (si - 1)
  Nat.beq (sCell s) c && Nat.beq (sHp s) q && Nat.beq (sHj s) i && Nat.ble 2 (Nat.mod o 4) &&
  (bif Nat.beq (sPrev s) 0 then Nat.beq (Nat.shiftRight o 2) (v + 1) && Nat.beq (sHead s) q
   else
     let w := sPrev s - 1
     let xw := vlane K w
     let p := K.T.sLane (vSh xw - 1)
     Nat.blt w K.T.nv && !Nat.beq (vSh xw) 0 && Nat.beq (sCell p) c && Nat.beq (sNext p) (v + 1) && Nat.beq (sHead p) (sHead s) &&
     (Nat.blt (sHp p) q || (Nat.beq (sHp p) q && Nat.blt (sHj p) i)) &&
     (bif Nat.beq (sKind s) kRoot then Nat.ble (cx.t + 1) (sHead s) && Nat.blt (sHp p) cx.a else true)) &&
  justOk K st q i c s o

/-- **A home**: value `v` (lane `x`) first occurs at operand `i` of statement `st` at `q`. Its
cell is in the frame or a tail call's next frame, below the bound, no fixed frame pointer's; a
cell of its own is owned by it, a shared one is justified. -/
noncomputable def homeOk (st : Stmt) (q i : ℕ) (cx : Ctx) (v x : ℕ) : Bool :=
  let c := vCell x
  (Nat.blt c K.fs || anyR (Nat.beq c) K.nx) && !bitN K.fc c && Nat.blt c K.mb &&
  (bif Nat.blt c 2 then Nat.beq (vSh x) 0
   else
     let o := K.T.oLane c
     bif Nat.beq (vSh x) 0 then Nat.beq o (4 * v + 1)
     else Nat.beq (vHp x) q && Nat.beq (vHj x) i && Nat.beq (vSe x) cx.e &&
       sharedOk K st q i cx v c (vSh x) o)

/-- A value numbered before, shared with lane `x`: its home before operand `i` of `q`, its home's
block holding `q`. -/
noncomputable def covOk (q i n x : ℕ) : Option ℕ :=
  bif (Nat.blt (vHp x) q || (Nat.beq (vHp x) q && Nat.blt (vHj x) i)) && Nat.blt q (vSe x) then some n else none

/-- An occurrence of value number `v` (lane `x`), the next number `n`. -/
noncomputable def occN (st : Stmt) (q i : ℕ) (cx : Ctx) (v n x : ℕ) : Option ℕ :=
  bif Nat.beq v n then (bif homeOk K st q i cx v x then some (n + 1) else none)
  else bif Nat.blt v n then (bif Nat.beq (vSh x) 0 then some n else covOk q i n x)
  else none

/-- `v` is `V.n v.idx`. -/
def vnOk (v : V) : Bool := List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) v.path && Nat.beq v.tag 0

/-- **An occurrence** of value `v` at operand `i` of statement `st` at `q`, the next number
`n`: a home (`v = n`), or a value numbered before, which, shared, has its home before and its
home's block holding `q`. Returns the next number. -/
noncomputable def occOk (st : Stmt) (q i : ℕ) (cx : Ctx) (v : V) (n : ℕ) : Option ℕ :=
  bif vnOk v then occN K st q i cx v.idx n (vlane K v.idx) else none

/-- The occurrences of a statement's values, from operand `i`. -/
noncomputable def occsOk (st : Stmt) (q : ℕ) (cx : Ctx) (vs : List V) : ℕ → ℕ → Option ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → Option ℕ) (fun _ n ↦ some n)
    (fun v _ r i n ↦ Local.bindO (occOk K st q i cx v n) fun n ↦ r (i + 1) n) vs

/-- An anchor `an` is made by statement `st`: its operand `aJ` (in cell `aCell`, a shared one) is
given the constant, or is the key output of the operation on the input cells; its block ends at
`aE`. -/
noncomputable def anchorOk (st : Stmt) (cx : Ctx) (an : ℕ) : Bool :=
  match st with
  | .atom a =>
    Nat.beq (aE an) cx.e && Nat.ble 2 (aCell an) &&
    (match (atomVals a)[aJ an]? with
      | some w => Nat.beq (cellOf K w.idx) (aCell an)
      | none => false) &&
    (bif Nat.beq (aConst an) 1 then
      (match constAt a (aJ an) with
        | some y => Nat.beq (aK0 an) y.1 && Nat.beq (aK1 an) y.2
        | none => false)
     else match keyAt a (aJ an) with
      | some (op, ins) => Nat.beq (aOp an) op && Nat.beq (aIns an) (keyPack K op ins) &&
          allR (fun w ↦ Nat.ble 2 (cellOf K w.idx)) ins
      | none => false)
  | _ => false

/-- The anchors at position `q`, from anchor `k`: the next anchor not at `q` (at most `f` of
them). -/
noncomputable def anchorsOk (st : Stmt) (q : ℕ) (cx : Ctx) : ℕ → ℕ → Option ℕ :=
  fun f ↦ Nat.rec (motive := fun _ ↦ ℕ → Option ℕ) (fun k ↦ some k)
    (fun _ r k ↦ bif Nat.blt k K.T.nat then
        let an := K.T.aLane k;
          bif Nat.beq (aP an) q then (bif anchorOk K st cx an then r (k + 1) else none) else some k
      else some k) f

/-- Temporaries and frame runs are listed with their cells (`listedT`, `listed`), the cells
from the table. -/
noncomputable def listedOk : Stmt → Bool
  | .atom (.rangeCheck _ _ t1 t2 _) => listedT K.tt t1 (cellOf K t1.idx) && listedT K.tt t2 (cellOf K t2.idx)
  | .atom (.touch t _) => listedT K.tt t (cellOf K t.idx)
  | .atom (.frameAddr _ (r :: rs)) => runListedL (cellOf K r.idx) 0 (r :: rs)
  | _ => true
where
  /-- A frame run's values in consecutive cells from `base`, listed. -/
  runListedL (base : ℕ) : ℕ → List V → Bool
    | _, [] => true
    | k, v :: vs => Nat.beq (cellOf K v.idx) (base + k) && listed K.runs v (base + k) &&
        runListedL base (k + 1) vs

/-- **The step at a position**: its anchors, its listed temporaries and runs, its values'
occurrences. The state is the next value number and the next anchor. -/
noncomputable def step (st : ℕ × ℕ) (q : ℕ) (s : Stmt) (cx : Ctx) : Option (ℕ × ℕ) :=
  Local.bindO (anchorsOk K s q cx anchorFuel st.2) fun k ↦
  bif listedOk K s then
    Local.bindO (occsOk K s q cx (ownVals s) 0 st.1) fun n ↦ Local.seqN n fun n ↦ Local.seqN k fun k ↦ some (n, k)
  else none

/-! ## The walk on the recursors

The check as the kernel evaluates it. Each function below computes one of the above with its
connectives, options and arithmetic written on the recursors and the raw `Nat` operations (`kif`,
`kand`, `kor`, `knot`, `kbind`: `Bool.rec` and `Option.rec`), its lanes read by `tget` directly,
and the statement and atom kinds dispatched once (`stepK`): the kernel then takes a step per test
rather than unfolding a matcher, an instance or a `cond` at each. `stepK_eq` proves it `step`. -/

/-- `bif c then a else b`, on the recursor. -/
local macro "kif " c:term:max a:term:max b:term:max : term => `(Bool.rec (motive := fun _ ↦ _) $b $a $c)
/-- `a && b`, on the recursor. -/
local macro "kand " a:term:max b:term:max : term => `(Bool.rec (motive := fun _ ↦ Bool) false $b $a)
/-- `a || b`, on the recursor. -/
local macro "kor " a:term:max b:term:max : term => `(Bool.rec (motive := fun _ ↦ Bool) $b true $a)
/-- `!a`, on the recursor. -/
local macro "knot " a:term:max : term => `(Bool.rec (motive := fun _ ↦ Bool) true false $a)
/-- `bindO o k`, on the recursor. -/
local macro "kbind " o:term:max k:term:max : term => `(Option.rec (motive := fun _ ↦ _) none $k $o)
/-- Value `v`'s lane, read directly. -/
local macro "vlk " K:term:max v:term:max : term => `(tget (nat_lit 80) (nat_lit 8) (nat_lit 5) (Tabs.vl (FnK.T $K)) $v)
/-- Shared value `i`'s lane, read directly. -/
local macro "slk " K:term:max i:term:max : term => `(tget (nat_lit 144) (nat_lit 6) (nat_lit 5) (Tabs.sl (FnK.T $K)) $i)

theorem kif_eq {α : Type} (c : Bool) (a b : α) : (Bool.rec (motive := fun _ ↦ α) b a c) = (bif c then a else b) := by
  cases c <;> rfl
theorem kand_eq (a b : Bool) : (Bool.rec (motive := fun _ ↦ Bool) false b a) = (a && b) := by cases a <;> rfl
theorem kor_eq (a b : Bool) : (Bool.rec (motive := fun _ ↦ Bool) b true a) = (a || b) := by cases a <;> rfl
theorem knot_eq (a : Bool) : (Bool.rec (motive := fun _ ↦ Bool) true false a) = !a := by cases a <;> rfl
theorem kbind_eq {α β : Type} (o : Option α) (k : α → Option β) :
    (Option.rec (motive := fun _ ↦ Option β) none k o) = Local.bindO o k := rfl

/-- `covOk`. -/
noncomputable def covK (q i n x : ℕ) : Option ℕ :=
  kif (kand (kor (Nat.ble (Nat.succ (vHp x)) q) (kand (Nat.beq (vHp x) q) (Nat.ble (Nat.succ (vHj x)) i))) (Nat.ble (Nat.succ q) (vSe x)))
    (some n) none

/-- `known`, the input's lane `x`. -/
noncomputable def knownX (q i x : ℕ) : Bool :=
  kif (Nat.beq (vSh x) (nat_lit 0)) (Nat.ble (nat_lit 2) (vCell x)) (knownS q i (slk K (Nat.sub (vSh x) (nat_lit 1))))
where
  /-- Its shared lane `s`. -/
  knownS (q i s : ℕ) : Bool :=
    kand (Nat.ble (nat_lit 2) (sCell s)) (kor (Nat.ble (Nat.succ (sHp s)) q) (kand (Nat.beq (sHp s) q)
      (kor (Nat.beq (sKind s) (nat_lit 0)) (Nat.ble (Nat.succ (sHj s)) i))))

/-- `justOk`, a root's case first. -/
noncomputable def justK (st : Stmt) (q i c s o : ℕ) : Bool :=
  kif (Nat.beq (sKind s) (nat_lit 0)) (knot (Nat.beq (Nat.mod o (nat_lit 4)) (nat_lit 3))) (justOk K st q i c s o)

/-- `sharedOk`'s list, from the previous value `w` of the cell, of lane `xw`, shared lane `p`. -/
noncomputable def prevK (q i : ℕ) (cx : Ctx) (v c s w xw p : ℕ) : Bool :=
  kand (kand (kand (kand (kand (kand (Nat.ble (Nat.succ w) K.T.nv) (knot (Nat.beq (vSh xw) (nat_lit 0)))) (Nat.beq (sCell p) c))
    (Nat.beq (sNext p) (Nat.succ v))) (Nat.beq (sHead p) (sHead s)))
    (kor (Nat.ble (Nat.succ (sHp p)) q) (kand (Nat.beq (sHp p) q) (Nat.ble (Nat.succ (sHj p)) i))))
    (kif (Nat.beq (sKind s) (nat_lit 0)) (kand (Nat.ble (Nat.succ cx.t) (sHead s)) (Nat.ble (Nat.succ (sHp p)) cx.a)) true)

/-- `sharedOk` at the previous value `w` of the cell, of lane `xw`. -/
noncomputable def prevW (q i : ℕ) (cx : Ctx) (v c s w xw : ℕ) : Bool :=
  prevK K q i cx v c s w xw (slk K (Nat.sub (vSh xw) (nat_lit 1)))

/-- `sharedOk` at the shared lane `s`. -/
noncomputable def sharedK (st : Stmt) (q i : ℕ) (cx : Ctx) (v c o s : ℕ) : Bool :=
  kand (kand (kand (kand (kand (Nat.beq (sCell s) c) (Nat.beq (sHp s) q)) (Nat.beq (sHj s) i)) (Nat.ble (nat_lit 2) (Nat.mod o (nat_lit 4))))
    (kif (Nat.beq (sPrev s) (nat_lit 0)) (kand (Nat.beq (Nat.shiftRight o (nat_lit 2)) (Nat.succ v)) (Nat.beq (sHead s) q))
      (prevW K q i cx v c s (Nat.sub (sPrev s) (nat_lit 1)) (vlk K (Nat.sub (sPrev s) (nat_lit 1))))))
    (justK K st q i c s o)

/-- `homeOk` at the cell `c` of at least `2` of lane `x`, its owner lane `o`. -/
noncomputable def homeO (st : Stmt) (q i : ℕ) (cx : Ctx) (v x c o : ℕ) : Bool :=
  kif (Nat.beq (vSh x) (nat_lit 0)) (Nat.beq o (Nat.succ (Nat.mul (nat_lit 4) v)))
    (kand (kand (kand (Nat.beq (vHp x) q) (Nat.beq (vHj x) i)) (Nat.beq (vSe x) cx.e))
      (sharedK K st q i cx v c o (slk K (Nat.sub (vSh x) (nat_lit 1)))))

/-- `homeOk` at the cell `c` of the lane `x`. -/
noncomputable def homeK (st : Stmt) (q i : ℕ) (cx : Ctx) (v x c : ℕ) : Bool :=
  kand (kand (kand (kor (Nat.ble (Nat.succ c) K.fs) (anyR (Nat.beq c) K.nx)) (knot (Nat.beq (Nat.mod (Nat.shiftRight K.fc c) (nat_lit 2)) (nat_lit 1)))) (Nat.ble (Nat.succ c) K.mb))
    (kif (Nat.ble (Nat.succ c) (nat_lit 2)) (Nat.beq (vSh x) (nat_lit 0)) (homeO K st q i cx v x c (K.T.oLane c)))

/-- `occN`, the lane `x` of value `v`. -/
noncomputable def occNK (st : Stmt) (q i : ℕ) (cx : Ctx) (v n x : ℕ) : Option ℕ :=
  kif (Nat.beq v n) (kif (homeK K st q i cx v x (vCell x)) (some (Nat.succ n)) none)
    (kif (Nat.ble (Nat.succ v) n) (kif (Nat.beq (vSh x) (nat_lit 0)) (some n) (covK q i n x)) none)

/-- `occOk`. -/
noncomputable def occK (st : Stmt) (q i : ℕ) (cx : Ctx) (v : V) (n : ℕ) : Option ℕ :=
  V.rec (motive := fun _ ↦ Option ℕ) (fun path tag idx ↦
    List.rec (motive := fun _ ↦ Option ℕ) (kif (Nat.beq tag (nat_lit 0)) (occNK K st q i cx idx n (vlk K idx)) none)
      (fun _ _ _ ↦ none) path) v

/-- `occsOk`. -/
noncomputable def occsK (st : Stmt) (q : ℕ) (cx : Ctx) (vs : List V) : ℕ → ℕ → Option ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → Option ℕ) (fun _ n ↦ some n)
    (fun v _ r i n ↦ kbind (occK K st q i cx v n) (fun n ↦ r (Nat.succ i) n)) vs

/-- `anchorsOk` at anchor `k`, of lane `an`. -/
noncomputable def anchorAt (st : Stmt) (q : ℕ) (cx : Ctx) (r : ℕ → Option ℕ) (k an : ℕ) : Option ℕ :=
  kif (Nat.beq (aP an) q) (kif (anchorOk K st cx an) (r (Nat.succ k)) none) (some k)

/-- `anchorsOk` at an atom. -/
noncomputable def anchorsK (st : Stmt) (q : ℕ) (cx : Ctx) : ℕ → ℕ → Option ℕ :=
  fun f ↦ Nat.rec (motive := fun _ ↦ ℕ → Option ℕ) (fun k ↦ some k)
    (fun _ r k ↦ kif (Nat.ble (Nat.succ k) K.T.nat) (anchorAt K st q cx r k (K.T.aLane k)) (some k)) f

/-- `anchorsOk` at a statement other than an atom, which makes no anchor. -/
noncomputable def noAnchorK (q k : ℕ) : Option ℕ :=
  kif (Nat.ble (Nat.succ k) K.T.nat) (kif (Nat.beq (aP (K.T.aLane k)) q) none (some k)) (some k)

/-- The state after a step, `n` forced, then `k`. -/
noncomputable def finN (n k : ℕ) : Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ ↦ Option (ℕ × ℕ)) (some (n, (nat_lit 0))) (fun k _ ↦ some (n, Nat.succ k)) k

/-- The state after a step, its numbers forced. -/
noncomputable def finK (n k : ℕ) : Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ ↦ Option (ℕ × ℕ)) (finN 0 k) (fun n _ ↦ finN (Nat.succ n) k) n

/-- An atom's values from number `n`, after its anchors (`k`) and listed cells. -/
noncomputable def atomK (st : ℕ × ℕ) (q : ℕ) (cx : Ctx) (a : Core.Atom) (vs : List V) (ls : Bool) : Option (ℕ × ℕ) :=
  kbind (anchorsK K (.atom a) q cx anchorFuel st.2) (fun k ↦
    kif ls (kbind (occsK K (.atom a) q cx vs 0 st.1) (fun n ↦ finK n k)) none)

/-- A statement other than an atom: no anchor, its values. -/
noncomputable def otherK (s : Stmt) (st : ℕ × ℕ) (q : ℕ) (cx : Ctx) (vs : List V) : Option (ℕ × ℕ) :=
  kbind (noAnchorK K q st.2) (fun k ↦ kbind (occsK K s q cx vs 0 st.1) (fun n ↦ finK n k))

/-- `step` at an atom, each kind its values and listed cells. -/
noncomputable def stepA (st : ℕ × ℕ) (q : ℕ) (cx : Ctx) (a : Core.Atom) : Option (ℕ × ℕ) :=
  Core.Atom.casesOn (motive := fun _ ↦ Option (ℕ × ℕ)) a
    (fun d _ ↦ atomK K st q cx a [d] true)
    (fun d x y ↦ atomK K st q cx a [d, x, y] true)
    (fun d x y ↦ atomK K st q cx a [d, x, y] true)
    (fun d s ↦ atomK K st q cx a [d, s] true)
    (fun d p _ ↦ atomK K st q cx a [d, p] true)
    (fun x y ↦ atomK K st q cx a [x, y] true)
    (fun x i p ↦ atomK K st q cx a [x, i, p] true)
    (fun x y t1 t2 k ↦ atomK K st q cx a [x, y, t1, t2, k] (listedOk K (.atom a)))
    (fun x y ↦ atomK K st q cx a [x, y] true)
    (fun ins outs _ _ ↦ atomK K st q cx a (appR ins outs) true)
    (fun p run ↦ atomK K st q cx a (p :: run) (listedOk K (.atom a)))
    (fun h ↦ atomK K st q cx a h.vals true)
    (fun t p ↦ atomK K st q cx a [t, p] (listedOk K (.atom a)))

/-- **`step` on the recursors.** -/
noncomputable def stepK (st : ℕ × ℕ) (q : ℕ) (s : Stmt) (cx : Ctx) : Option (ℕ × ℕ) :=
  Stmt.casesOn (motive_1 := fun _ ↦ Option (ℕ × ℕ)) s
    (fun a ↦ stepA K st q cx a)
    (fun c z nz ↦ otherK K (.ite c z nz) st q cx [c])
    (fun x arms ↦ otherK K (.match_ x arms) st q cx [x])
    (fun f args rets ↦ otherK K (.call f args rets) st q cx (appR args rets))
    (fun c f args ↦ otherK K (.callIf c f args) st q cx (c :: args))
    (fun x fs args rets ↦ otherK K (.dispatch x fs args rets) st q cx (x :: appR args rets))
    (fun vs ↦ otherK K (.ret vs) st q cx vs)


/-! ### Equal to the check -/

theorem covK_eq (q i n x : ℕ) : covK q i n x = covOk q i n x := by
  simp only [covK, covOk, kand_eq, kor_eq]; simp only [kif_eq]; rfl

theorem knownK_eq (q i w : ℕ) : knownX K q i (vlk K w) = known K q i w := by
  simp only [knownX, knownX.knownS, known, kand_eq, kor_eq]; simp only [kif_eq]; rfl

theorem justK_eq (st : Stmt) (q i c s o : ℕ) : justK K st q i c s o = justOk K st q i c s o := by
  unfold justK
  rw [kif_eq]
  cases h : Nat.beq (sKind s) 0
  · rfl
  · simp only [justOk, show kRoot = 0 from rfl, h, Bool.cond_true, knot_eq]

theorem homeK_eq (st : Stmt) (q i : ℕ) (cx : Ctx) (v x : ℕ) :
    homeK K st q i cx v x (vCell x) = homeOk K st q i cx v x := by
  simp only [homeK, homeO, sharedK, prevW, prevK, justK_eq, kand_eq, kor_eq, knot_eq]
  simp only [kif_eq]; rfl

theorem occK_eq (st : Stmt) (q i : ℕ) (cx : Ctx) (v : V) (n : ℕ) : occK K st q i cx v n = occOk K st q i cx v n := by
  obtain ⟨path, tag, idx⟩ := v
  cases path with
  | cons _ _ => rfl
  | nil =>
    simp only [occK, occOk, vnOk, kif_eq, Bool.true_and]
    congr 1
    simp only [occNK, homeK_eq, covK_eq]; simp only [kif_eq]; rfl

theorem occsK_eq (st : Stmt) (q : ℕ) (cx : Ctx) : ∀ (vs : List V) (i n : ℕ),
    occsK K st q cx vs i n = occsOk K st q cx vs i n
  | [], _, _ => rfl
  | v :: vs, i, n => by
    show Option.rec none (fun n ↦ occsK K st q cx vs (Nat.succ i) n) (occK K st q i cx v n) =
      Local.bindO (occOk K st q i cx v n) fun n ↦ occsOk K st q cx vs (i + 1) n
    rw [occK_eq]
    cases occOk K st q i cx v n with
    | none => rfl
    | some m => exact occsK_eq st q cx vs (i + 1) m

theorem anchorsK_eq (st : Stmt) (q : ℕ) (cx : Ctx) : ∀ (f k : ℕ), anchorsK K st q cx f k = anchorsOk K st q cx f k
  | 0, _ => rfl
  | f + 1, k => by
    have ih := anchorsK_eq st q cx f
    show (kif (Nat.blt k K.T.nat) (anchorAt K st q cx (anchorsK K st q cx f) k (K.T.aLane k)) (some k)) =
      (bif Nat.blt k K.T.nat then (bif Nat.beq (aP (K.T.aLane k)) q then
        (bif anchorOk K st cx (K.T.aLane k) then anchorsOk K st q cx f (k + 1) else none) else some k) else some k)
    simp only [anchorAt, kif_eq, ih]

theorem finK_eq (n k : ℕ) : finK n k = Local.seqN n fun n ↦ Local.seqN k fun k ↦ some (n, k) := by
  simp only [Local.seqN_eq]
  cases n <;> cases k <;> rfl

theorem otherK_eq (s : Stmt) (hs : ∀ a, s ≠ .atom a) (st : ℕ × ℕ) (q : ℕ) (cx : Ctx) :
    otherK K s st q cx (ownVals s) = step K st q s cx := by
  have ha : ∀ k, noAnchorK K q k = anchorsOk K s q cx anchorFuel k := by
    intro k
    have hn : ∀ an, anchorOk K s cx an = false := by
      intro an; cases s with
      | atom a => exact absurd rfl (hs a)
      | _ => rfl
    simp only [noAnchorK, anchorsOk, anchorFuel, kif_eq, hn]
    rfl
  have hl : listedOk K s = true := by
    cases s with
    | atom a => exact absurd rfl (hs a)
    | _ => rfl
  simp only [otherK, step, ha, hl, kbind_eq, Bool.cond_true, finK_eq, occsK_eq]

theorem atomK_eq (a : Core.Atom) (st : ℕ × ℕ) (q : ℕ) (cx : Ctx) :
    atomK K st q cx a (atomVals a) (listedOk K (.atom a)) = step K st q (.atom a) cx := by
  simp only [atomK, step, kbind_eq, kif_eq, finK_eq, occsK_eq, anchorsK_eq, ownVals]

/-- **The walk's step on the recursors is `step`.** -/
theorem stepK_eq (st : ℕ × ℕ) (q : ℕ) (s : Stmt) (cx : Ctx) : stepK K st q s cx = step K st q s cx := by
  cases s with
  | atom a => rw [← atomK_eq]; cases a <;> rfl
  | ite c z nz => exact otherK_eq K _ (fun _ h ↦ by cases h) st q cx
  | match_ x arms => exact otherK_eq K _ (fun _ h ↦ by cases h) st q cx
  | call f args rets => exact otherK_eq K _ (fun _ h ↦ by cases h) st q cx
  | callIf c f args => exact otherK_eq K _ (fun _ h ↦ by cases h) st q cx
  | dispatch x fs args rets => exact otherK_eq K _ (fun _ h ↦ by cases h) st q cx
  | ret vs => exact otherK_eq K _ (fun _ h ↦ by cases h) st q cx

theorem stepK_fun : stepK K = step K := funext fun st ↦ funext fun q ↦ funext fun s ↦ funext fun cx ↦ stepK_eq K st q s cx

end Walk

/-! ## The function -/

/-- The fixed constants in the table, the fixed constant cells' owner lanes. -/
noncomputable def statOk (T : Tabs) (stat : List (ℕ × PC)) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun n ↦ Nat.beq n T.nst)
    (fun q _ r n ↦ match q.2 with
      | .k a b => natSeq (T.tLane n) fun t ↦
          Nat.beq (tO t) q.1 && Nat.beq (tK0 t) a && Nat.beq (tK1 t) b &&
            Nat.beq (Nat.mod (T.oLane q.1) 4) 3 && Local.seqN (n + 1) r
      | .fpg _ => r n) stat 0

/-- The temporaries own their cells. -/
noncomputable def tmpsOk (T : Tabs) (tmps : List (ℕ × ℕ)) : Bool :=
  allR (fun p ↦ Nat.beq (T.oLane p.2) (4 * p.1 + 1)) tmps

/-- The table's cells are the certificate's (`Cert.locs`), value by value. -/
noncomputable def locsOk (T : Tabs) (locs : List ℕ) : Bool := locsFrom T locs 0
where
  /-- From value `v`. -/
  locsFrom (T : Tabs) (locs : List ℕ) : ℕ → Bool :=
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun c _ r v ↦ Nat.beq (vCell (T.vLane v)) c && Local.seqN (v + 1) r) locs

/-- `k (v + 1)`, the number forced by the recursor: a chain of `Nat.succ` handed on would be compared
term by term in the kernel's caches. -/
noncomputable def nextN (v : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) (k 0) (fun m _ ↦ k (Nat.succ m)) (Nat.succ v)

theorem nextN_eq (v : ℕ) (k : ℕ → Bool) : nextN v k = k (v + 1) := rfl

/-- `locsOk` over a window of the certificate's cells from value `v`, then `k` of the value after
it, on the recursors. -/
noncomputable def locsIn (T : Tabs) (w : List ℕ) (k : ℕ → Bool) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) k
    (fun c _ r v ↦ Bool.rec (motive := fun _ ↦ Bool) false (nextN v r) (Nat.beq (vCell (T.vLane v)) c)) w

/-- **The table's cells are the certificate's and `T.nv` counts them**, window by window
(`Cert.locs` is the windows' cells joined): `locsOk T C.locs` and `T.nv = C.locs.length`
(`locsW_spec`) without joining the windows or counting by `List.length`. -/
noncomputable def locsW (T : Tabs) (cells : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun v ↦ Nat.beq v T.nv) (fun w _ r v ↦ locsIn T w r v) cells 0

theorem locsIn_eq (T : Tabs) (k : ℕ → Bool) : ∀ (w : List ℕ) (v : ℕ),
    locsIn T w k v = (locsOk.locsFrom T w v && k (v + w.length))
  | [], v => by simp [locsIn, locsOk.locsFrom]
  | c :: cs, v => by
    show Bool.rec false (nextN v (locsIn T cs k)) (Nat.beq (vCell (T.vLane v)) c) =
      ((Nat.beq (vCell (T.vLane v)) c && Local.seqN (v + 1) (locsOk.locsFrom T cs)) && k (v + (cs.length + 1)))
    rw [nextN_eq, locsIn_eq T k cs, Local.seqN_eq, show v + (cs.length + 1) = v + 1 + cs.length by omega]
    cases Nat.beq (vCell (T.vLane v)) c <;> rfl

theorem locsFrom_append (T : Tabs) : ∀ (l l' : List ℕ) (v : ℕ),
    locsOk.locsFrom T (l ++ l') v = (locsOk.locsFrom T l v && locsOk.locsFrom T l' (v + l.length))
  | [], l', v => by simp [locsOk.locsFrom]
  | c :: cs, l', v => by
    show (Nat.beq (vCell (T.vLane v)) c && Local.seqN (v + 1) (locsOk.locsFrom T (cs ++ l'))) =
      ((Nat.beq (vCell (T.vLane v)) c && Local.seqN (v + 1) (locsOk.locsFrom T cs)) &&
        locsOk.locsFrom T l' (v + (cs.length + 1)))
    rw [Local.seqN_eq, Local.seqN_eq, locsFrom_append T cs l', Bool.and_assoc,
      show v + 1 + cs.length = v + (cs.length + 1) by omega]

theorem locsW_go (T : Tabs) : ∀ (cells : List (List ℕ)) (v : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun v ↦ Nat.beq v T.nv) (fun w _ r v ↦ locsIn T w r v) cells v =
      (locsOk.locsFrom T cells.flatten v && Nat.beq (v + cells.flatten.length) T.nv)
  | [], v => by simp [locsOk.locsFrom]
  | w :: ws, v => by
    show locsIn T w _ v = _
    rw [locsIn_eq, locsW_go T ws, List.flatten_cons, locsFrom_append, List.length_append, Bool.and_assoc,
      Nat.add_assoc]

theorem locsW_spec {T : Tabs} {cells : List (List ℕ)} (h : locsW T cells = true) :
    locsOk T cells.flatten = true ∧ T.nv = cells.flatten.length := by
  have h' := (locsW_go T cells 0).symm.trans h
  simp only [Bool.and_eq_true, Nat.zero_add] at h'
  exact ⟨h'.1, (Nat.eq_of_beq_eq_true h'.2).symm⟩

/-- No value in the cells `cs` (their owner lanes empty). -/
noncomputable def freeOk (T : Tabs) (cs : List ℕ) : Bool :=
  allR (fun c ↦ Nat.ble 2 c && Nat.beq (T.oLane c) 0) cs

/-- The cells apart: the fixed cells, the temporaries' and runs', the call sites' and the table
targets', each once; the values' cells are kept apart from the call sites' and the table targets'
by `freeOk`. -/
noncomputable def apartOkL (C : Cert) (P : Plumb) (main : Bool) (mc : ℕ) : Bool :=
  natSeq (Nat.lor (tmpCells P) (bitsOf (P.runs.map Prod.snd))) fun tr ↦
  natSeq (bitsOf (P.stat.map Prod.fst)) fun st ↦
  natSeq (Nat.lor tr st) fun trs ↦
  natSeq (bitsOf (siteCells P)) fun sc ↦
  natSeq (bitsOf (P.arms.map fun a ↦ a.2.1)) fun ac ↦
  apart st (tmpCells P) && apart sc trs && apart ac (Nat.lor trs sc) &&
    bitsNodup (P.stat.map Prod.fst) 0 && bitsNodup (siteCells P) 0 &&
    bitsNodup (P.arms.map fun a ↦ a.2.1) 0 &&
    C.facts.env.all (fun p ↦ P.stat.any fun q ↦ Nat.beq q.1 p.1 && q.2 == .fpg 0) &&
    (bif main then Nat.blt (Nat.lor trs (Nat.lor sc ac)) (2 ^ mc) else true)

/-- `nextCells` over the table's cells (`vCell`), the values numbered below `T.nv`: equal to it
when the table's cells are the certificate's (`ShareLStatic`'s `nextCellsT_eq`), without reading
the certificate's cells. -/
noncomputable def nextCellsT (T : Tabs) (n : ℕ) (ta : List V) : List ℕ :=
  ta.zipIdx.filterMap fun p ↦
    bif Nat.blt p.1.idx T.nv && Nat.beq (vCell (T.vLane p.1.idx)) (n + (2 + p.2)) then some (n + (2 + p.2)) else none

/-- The function's constants for the walk. -/
noncomputable def fnK (cf : Core.Fn) (_C : Cert) (P : Plumb) (fs : ℕ) (main : Bool) (mc : ℕ) (T : Tabs) :
    FnK :=
  ⟨T, fs, nextCellsT T fs (tailArgsL cf), fpgCells P, byCell P.tmps, P.runs,
    bif main then mc else cellLimit⟩

/-- The parameters' occurrences, at position `0`. -/
noncomputable def paramsOk (K : FnK) (params : List V) : Option ℕ :=
  occsOk K (.ret params) 0 ⟨K.T.e, 0, 0⟩ params 0 0

/-! ## Lists by the recursors -/

/-- `l.drop n`, by the recursor. -/
noncomputable def dropR {α : Type} (n : ℕ) (l : List α) : List α :=
  List.rec (motive := fun _ ↦ ℕ → List α) (fun _ ↦ [])
    (fun a t r n ↦ Nat.casesOn (motive := fun _ ↦ List α) n (a :: t) fun m ↦ r m) l n

/-- `l.take n`, by the recursor. -/
noncomputable def takeR {α : Type} (n : ℕ) (l : List α) : List α :=
  List.rec (motive := fun _ ↦ ℕ → List α) (fun _ ↦ [])
    (fun a _ r n ↦ Nat.casesOn (motive := fun _ ↦ List α) n [] fun m ↦ a :: r m) l n

/-- `l == l'` on numbers, by the recursor. -/
noncomputable def eqNL (l l' : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun l' ↦ List.casesOn (motive := fun _ ↦ Bool) l' true fun _ _ ↦ false)
    (fun a _ r l' ↦ List.casesOn (motive := fun _ ↦ Bool) l' false fun b t ↦ Nat.beq a b && r t) l l'

theorem dropR_eq {α : Type} : ∀ (n : ℕ) (l : List α), dropR n l = l.drop n
  | _, [] => by cases ‹ℕ› <;> rfl
  | 0, _ :: _ => rfl
  | n + 1, _ :: t => dropR_eq n t

theorem takeR_eq {α : Type} : ∀ (n : ℕ) (l : List α), takeR n l = l.take n
  | _, [] => by cases ‹ℕ› <;> rfl
  | 0, _ :: _ => rfl
  | n + 1, a :: t => congrArg (a :: ·) (takeR_eq n t)

theorem eqNL_eq : ∀ (l l' : List ℕ), eqNL l l' = (l == l')
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: t, b :: t' => by
      show (Nat.beq a b && eqNL t t') = _
      rw [eqNL_eq t t', List.cons_beq_cons]
      congr 1

/-! ## Pieces of a walk

A large function's walk is checked in pieces, each in its own kernel evaluation: statements
`[a, b)` of the body (`segL`), and arms `[a, b)` of a `match` of the body (`segHead`, `segArms`),
each from the position, state and arm end the previous one reaches. -/

/-- The walk of statements `[a, b)` of block `ss` (context `cx`), from position `p`, state `st`
and arm end `ea`, reaches position `p'`, state `st'` and arm end `eb`. -/
noncomputable def segL (K : FnK) (ss : List Stmt) (cx : Ctx) (a b p : ℕ) (st : ℕ × ℕ) (ea p' : ℕ)
    (st' : ℕ × ℕ) (eb : ℕ) : Bool :=
  match Local.foldL (stepK K) (takeR (b - a) (dropR a ss)) cx p st (dropR ea K.T.ends) with
  | some r => Nat.beq r.1 p' && Nat.beq r.2.1.1 st'.1 && Nat.beq r.2.1.2 st'.2 && eqNL r.2.2 (dropR eb K.T.ends)
  | none => false

/-- Statement `m` of block `ss` is a `match`, and its own step at position `p` takes `st` to
`st'`. -/
noncomputable def segHead (K : FnK) (ss : List Stmt) (cx : Ctx) (m p : ℕ) (st st' : ℕ × ℕ) : Bool :=
  match (dropR m ss).head? with
  | some (.match_ x arms) => match stepK K st p (.match_ x arms) cx with
    | some r => Nat.beq r.1 st'.1 && Nat.beq r.2 st'.2
    | none => false
  | _ => false

/-- Statement `m` of block `ss` is a `match` at position `t`, and the walk of its arms `[a, b)`,
from position `pa`, state `st` and arm end `ea`, reaches position `pb`, state `st'` and arm end
`eb`. -/
noncomputable def segArms (K : FnK) (ss : List Stmt) (m t a b pa : ℕ) (st : ℕ × ℕ) (ea pb : ℕ)
    (st' : ℕ × ℕ) (eb : ℕ) : Bool :=
  match (dropR m ss).head? with
  | some (.match_ _ arms) =>
    match Local.foldA (stepK K) (takeR (b - a) (dropR a arms)) t pa st (dropR ea K.T.ends) with
    | some r => Nat.beq r.1 pb && Nat.beq r.2.1.1 st'.1 && Nat.beq r.2.1.2 st'.2 && eqNL r.2.2 (dropR eb K.T.ends)
    | none => false
  | _ => false

/-- Statement `m` of block `ss` is a `match` of `n` arms. -/
noncomputable def segArity (ss : List Stmt) (m n : ℕ) : Bool :=
  match (dropR m ss).head? with
  | some (.match_ _ arms) => Nat.beq arms.length n
  | _ => false

/-! ### The pieces in their list form -/

theorem segL_def (K : FnK) (ss : List Stmt) (cx : Ctx) (a b p : ℕ) (st : ℕ × ℕ) (ea p' : ℕ) (st' : ℕ × ℕ)
    (eb : ℕ) : segL K ss cx a b p st ea p' st' eb =
      match Local.foldL (step K) ((ss.drop a).take (b - a)) cx p st (K.T.ends.drop ea) with
      | some r => Nat.beq r.1 p' && Nat.beq r.2.1.1 st'.1 && Nat.beq r.2.1.2 st'.2 && r.2.2 == K.T.ends.drop eb
      | none => false := by
  simp only [segL, dropR_eq, takeR_eq, eqNL_eq, stepK_fun]

theorem segHead_def (K : FnK) (ss : List Stmt) (cx : Ctx) (m p : ℕ) (st st' : ℕ × ℕ) :
    segHead K ss cx m p st st' =
      match (ss.drop m).head? with
      | some (.match_ x arms) => match step K st p (.match_ x arms) cx with
        | some r => Nat.beq r.1 st'.1 && Nat.beq r.2 st'.2
        | none => false
      | _ => false := by
  simp only [segHead, dropR_eq, stepK_fun]

theorem segArms_def (K : FnK) (ss : List Stmt) (m t a b pa : ℕ) (st : ℕ × ℕ) (ea pb : ℕ) (st' : ℕ × ℕ)
    (eb : ℕ) : segArms K ss m t a b pa st ea pb st' eb =
      match (ss.drop m).head? with
      | some (.match_ _ arms) =>
        match Local.foldA (step K) ((arms.drop a).take (b - a)) t pa st (K.T.ends.drop ea) with
        | some r => Nat.beq r.1 pb && Nat.beq r.2.1.1 st'.1 && Nat.beq r.2.1.2 st'.2 && r.2.2 == K.T.ends.drop eb
        | none => false
      | _ => false := by
  simp only [segArms, dropR_eq, takeR_eq, eqNL_eq, stepK_fun]

theorem segArity_def (ss : List Stmt) (m n : ℕ) :
    segArity ss m n = match (ss.drop m).head? with
      | some (.match_ _ arms) => Nat.beq arms.length n
      | _ => false := by
  simp only [segArity, dropR_eq]

/-- The once-per-function parts of the check. -/
noncomputable def staticL (cf : Core.Fn) (C : Cert) (P : Plumb) (fs : ℕ) (main : Bool) (mc : ℕ) (T : Tabs) : Bool :=
  listsOk P fs && apartOkL C P main mc && freeOk T (siteCells P) && freeOk T (P.arms.map fun a ↦ a.2.1) &&
  statOk T P.stat && tmpsOk T P.tmps && locsW T C.cells &&
  allR (fun v ↦ Nat.blt (vCell (T.vLane v.idx)) fs) cf.params

/-- The walk of the parameters and the body. -/
noncomputable def walkL (K : FnK) (cf : Core.Fn) : Bool :=
  match paramsOk K cf.params with
  | some n => segL K cf.body ⟨K.T.e, 0, 0⟩ 0 cf.body.length 1 (n, 0) 0 K.T.e (K.T.nv, K.T.nat) K.T.ends.length
  | none => false

/-- **The sharing check of a function**, of core IR `cf`, certificate `C`, completeness data
`P`, frame size `fs`, with its sharing certificate `T`. -/
noncomputable def shareCheckL (cf : Core.Fn) (C : Cert) (P : Plumb) (fs : ℕ) (main : Bool) (mc : ℕ)
    (T : Tabs) : Bool :=
  staticL cf C P fs main mc T && walkL (fnK cf C P fs main mc T) cf

end
end LeanVM.Guest.B2C.ShareL
