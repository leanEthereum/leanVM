/-
  LeanVM.Compiler.Check.Complete.State

  The state of the completeness check.
-/

module

public import LeanVM.Compiler.Check.Sound.Parts
public import LeanVM.Compiler.Complete.Cells
public import LeanVM.Compiler.Kernel.Prim
public import LeanVM.Compiler.PlaceTable
public import LeanVM.Compiler.Sound.Ops
public import LeanVM.Core.Memory.Fresh

/-!
# The state of the completeness check

`CSt` is what the walk (`Check.lean`) knows between two statements: four sets, each a number (`Kernel.bit`), and a list
of definitions. What a cell was computed from is read from the table of instructions the check is given (`Tabs`), once
the walk has met that instruction, or from the list, which has the definitions of new cells that the table has not
(`CSt.D`), and every definition of a cell the table marks (`Tabs.lists`). The table is not trusted: a wrong entry can
only make the check refuse.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

export CheckS (nextSel sameFlags)

local infixr:35 " &. " => band
local infixr:30 " |. " => bor

/-! ## Sets

As `Kernel.bit` has them, the low 64 bits changed by every operation. -/

/-- `X` with its low 64 bits changed by `r`. -/
def stir (X r : Nat) : Nat := Nat.xor X (Nat.mod r 18446744073709551557)
/-- The union. -/
def un (A B : Nat) : Nat := stir (Nat.lor A B) B
/-- The intersection. -/
def it (A B : Nat) : Nat := stir (Nat.land A B) (Nat.xor A B)
/-- `S` with `c`. -/
def ins (S c : Nat) : Nat := un S (Nat.shiftLeft 1 (Nat.add c 64))
/-- The sets have the same members. -/
def sameSet (A B : Nat) : Bool := Nat.beq (Nat.shiftRight A 64) (Nat.shiftRight B 64)

/-! ## The table of instructions -/

/-- How a cell was computed. -/
inductive Def where
  | const (x y z : Nat)
  | xor (a b : Nat)
  | mul (a b : Nat)
  /-- The word at the pointer in the cell `p` past `off`. -/
  | load (p off : Nat)
  /-- The frame pointer. -/
  | fpw
  /-- The address of the next cell. -/
  | self
  deriving DecidableEq

/-- A table of numbers: a tree on the low bits of an index divided by 256, each leaf 256 entries packed. -/
inductive T where
  | leaf (n : Nat)
  | node (l r : T)
  deriving Inhabited

/-- The tables of the instructions: the code of each cell's instruction, the constants of several limbs by number. -/
structure Tabs where
  c : T
  w : T

/-- The leaf at `i`. -/
def T.get : T → Nat → Nat
  | .leaf n, _ => n
  | .node l r, i => natSeqK (Nat.shiftRight i 1) fun h => ife (Nat.beq (Nat.land i 1) 0) (l.get h) (r.get h)

/-- The code at a cell, 68 bits. -/
def Tabs.at (tb : Tabs) (n : Nat) : Nat :=
  match tb with
  | ⟨c, _⟩ => Nat.land (Nat.shiftRight (c.get (Nat.shiftRight n 8)) (Nat.mul 68 (Nat.land n 255))) 295147905179352825855

/-- The cell `n` is marked: its definitions are all listed, those met once it is written included. -/
def Tabs.lists (tb : Tabs) (n : Nat) : Bool := Nat.beq (tb.at n) 7

/-- The limbs of the constant `p`, 64 bits each. -/
def Tabs.wat (tb : Tabs) (p : Nat) : Nat :=
  match tb with
  | ⟨_, w⟩ => Nat.land (Nat.shiftRight (w.get (Nat.shiftRight p 5)) (Nat.mul 192 (Nat.land p 31)))
      6277101735386680763835789423207666416102355444464034512895

/-- The code of an instruction on two numbers, the first below `2^20`: its kind `t` in the low 3 bits. -/
def enc (t x y : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.lor x (Nat.shiftLeft y 20)) 3) t

/-- The definition a code gives. The code `7` gives none: the walk lists every definition of the cell it meets. -/
def Tabs.dec (tb : Tabs) (x : Nat) : Option Def :=
  natSeqK (Nat.land x 7) fun t => natSeqK (Nat.shiftRight x 3) fun p =>
    ife (Nat.beq t 0) (some (.mul (Nat.land p 1048575) (Nat.shiftRight p 20)))
    (ife (Nat.beq t 1) (some (.const p 0 0))
    (ife (Nat.beq t 2) (some (.xor (Nat.land p 1048575) (Nat.shiftRight p 20)))
    (ife (Nat.beq t 3) (some .fpw)
    (ife (Nat.beq t 4) (some (.load (Nat.land p 1048575) (Nat.shiftRight p 20)))
    (ife (Nat.beq t 5) (natSeqK (tb.wat p) fun w => some (.const (Nat.land w 18446744073709551615)
        (Nat.land (Nat.shiftRight w 64) 18446744073709551615) (Nat.shiftRight w 128)))
    (ife (Nat.beq t 6) (some .self) none))))))

/-- The cell `n` has the code of `d`. -/
def Tabs.has (tb : Tabs) (n : Nat) (d : Def) : Bool :=
  match d with
  | .const a b c => ife (Nat.beq (Nat.lor b c) 0) (Nat.beq (tb.at n) (Nat.add (Nat.mul a 8) 1))
      (natSeqK (tb.at n) fun x => Nat.beq (Nat.land x 7) 5 &. natSeqK (tb.wat (Nat.shiftRight x 3)) fun w =>
        Nat.beq (Nat.land w 18446744073709551615) a &.
          (Nat.beq (Nat.land (Nat.shiftRight w 64) 18446744073709551615) b &. Nat.beq (Nat.shiftRight w 128) c))
  | .xor a b => Nat.blt a 1048576 &. Nat.beq (tb.at n) (enc 2 a b)
  | .mul a b => Nat.blt a 1048576 &. Nat.beq (tb.at n) (enc 0 a b)
  | .load p off => Nat.blt p 1048576 &. Nat.beq (tb.at n) (enc 4 p off)
  | .fpw => Nat.beq (tb.at n) 3
  | .self => Nat.beq (tb.at n) 6

def Def.eqB : Def → Def → Bool
  | .const a b c, .const x y z => Nat.beq a x &. (Nat.beq b y &. Nat.beq c z)
  | .xor a b, .xor x y => Nat.beq a x &. Nat.beq b y
  | .mul a b, .mul x y => Nat.beq a x &. Nat.beq b y
  | .load a b, .load x y => Nat.beq a x &. Nat.beq b y
  | .fpw, .fpw => true
  | .self, .self => true
  | _, _ => false

/-- A definition of the cell `n` in the list satisfies `p`. -/
def anyD (n : Nat) (p : Def → Bool) : List (Nat × Def) → Bool
  | [] => false
  | (m, d) :: l => (Nat.beq m n &. p d) |. anyD n p l

/-! ## The state -/

/-- The cells written on some path (`W`) and on every path (`L`), the values, by index, whose word their place has
(`K`), the cells whose instruction, met on every path, is the table's (`F`), and the definitions met that the table has
not (`D`). -/
structure CSt where
  W : Nat
  L : Nat
  K : Nat
  F : Nat
  D : List (Nat × Def)
  deriving Inhabited

/-- What the walk reads of the function. -/
structure Env where
  P : PlaceTable
  tb : Tabs
  size : Nat
  id : FnId
  nargs : Nat
  reg : FnId → Bool
  /-- The jump tables of callees the program is given, each with its first slot. -/
  shared : List (List FnId × Nat)
  /-- Constant parameters of the function, by position, as limbs. -/
  kcs : List (Nat × Nat × Nat × Nat)
  /-- The jump tables' slots past the function's frame, if it is `main`. -/
  tabs : List KVal

/-- How a block leaves: by a return on every path, or falling through with these placed statements left. -/
inductive Res where
  | ret
  | fall (st : CSt) (ps : List PStmt)

/-- A cell in the frame no path has written. -/
def fr (e : Env) (st : CSt) (n : Nat) : Bool := ife (bit st.W n) false (Nat.blt n e.size)

def CSt.wr (st : CSt) (n : Nat) : CSt :=
  match st with
  | ⟨W, L, K, F, D⟩ => natSeqK (ins W n) fun W => natSeqK (ins L n) fun L => ⟨W, L, K, F, D⟩

def CSt.know (st : CSt) (i : Nat) : CSt :=
  match st with
  | ⟨W, L, K, F, D⟩ => natSeqK (ins K i) fun K => ⟨W, L, K, F, D⟩

/-- The cell `n` was computed as `d`: known by the table or, if the cell is new or marked, listed. -/
def CSt.df (e : Env) (st : CSt) (n : Nat) (d : Def) (new : Bool) : CSt :=
  match st with
  | ⟨W, L, K, F, D⟩ => ife (e.tb.has n d) (natSeqK (ins F n) fun F => ⟨W, L, K, F, D⟩)
      ⟨W, L, K, F, ife new ((n, d) :: D) D⟩

/-- A definition of the cell `n` satisfies `p`. -/
def hit (e : Env) (st : CSt) (n : Nat) (p : Def → Bool) : Bool :=
  (bit st.F n &. match e.tb.dec (e.tb.at n) with
    | some d => p d
    | none => false) |. anyD n p st.D

/-- The cell `n` was computed as `d`. -/
def isDef (e : Env) (st : CSt) (n : Nat) (d : Def) : Bool := (bit st.F n &. e.tb.has n d) |. anyD n d.eqB st.D

def isOne (e : Env) (st : CSt) (n : Nat) : Bool := isDef e st n (.const 1 0 0)

/-- The cell holds the frame pointer (`main`, at frame `0`: `1`). -/
def isFp (e : Env) (st : CSt) (n : Nat) : Bool := isDef e st n .fpw |. (Nat.beq e.id 1 &. isOne e st n)

/-! ## Values and their places -/

/-- `k i y` on the index and the place's code `y` of a value named by its index alone, else `z`: `z` for no place. The
code is that of `PlaceTable`: a cell, or a cell and its shift plus one above the low 20 bits. -/
noncomputable def pl {β : Type} (P : PlaceTable) (v : V) (z : β) (k : Nat → Nat → β) : β :=
  V.rec (motive := fun _ => β) (fun p t i => List.rec (motive := fun _ => β)
    (Nat.rec (motive := fun _ => β) (Nat.rec (motive := fun _ => β) z (fun m _ => k i (Nat.succ m)) (P.code i))
      (fun _ _ => z) t) (fun _ _ _ => z) p) v

def plC {β : Type} (P : PlaceTable) (v : V) (z : β) (k : Nat → Nat → β) : β :=
  match v with
  | ⟨[], 0, i⟩ => match P.code i with
    | 0 => z
    | m + 1 => k i (m + 1)
  | _ => z

@[csimp] theorem pl_eq_plC : @pl = @plC := by
  funext β P v z k
  have h : ∀ i c, Nat.rec (motive := fun _ => β) z (fun m _ => k i (Nat.succ m)) c = match c with
    | 0 => z
    | m + 1 => k i (m + 1) := fun _ c => by cases c <;> rfl
  rcases v with ⟨_ | _, _ | _, i⟩ <;> first | exact h i _ | rfl

/-- The place of code `y` is a cell. -/
def isCell (y : Nat) : Bool := Nat.blt y 1048576
/-- The cell of a shifted place's code. -/
def base (y : Nat) : Nat := Nat.land y 1048575
/-- Its shift. -/
def shift (y : Nat) : Nat := Nat.pred (Nat.shiftRight y 20)

def cellV (e : Env) (v : V) : Option Nat := pl e.P v none fun _ y => ife (isCell y) (some y) none

def CSt.known (st : CSt) (v : V) : Bool :=
  match v with
  | ⟨[], 0, i⟩ => bit st.K i
  | _ => false

def allKnown (st : CSt) : List V → Bool
  | [] => true
  | v :: vs => st.known v &. allKnown st vs

/-- The products a shifted value's cell may be made through. -/
def matFuel : Nat := 64

/-- The cell `x` is a product of a cell `stop` accepts by constants which, times `acc`, multiply to `g^s`. -/
def mat (e : Env) (st : CSt) (stop : Nat → Bool) (s : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, x, acc =>
    ife (stop x) (Nat.blt s 1048576 &. Nat.beq acc (gpowBits s))
      (hit e st x fun d => match d with
       | .mul a c => hit e st c fun d => match d with
         | .const c0 c1 c2 =>
           Nat.beq c1 0 &. (Nat.beq c2 0 &. natSeqK (Parameters.mulN acc c0) fun acc => mat e st stop s n a acc)
         | _ => false
       | _ => false)

/-- The shift `s` with the word of the cell `x` times `g^s` that of a known value whose place has the code `y`. -/
def offsY (e : Env) (st : CSt) (y x : Nat) : Option Nat :=
  ife (isCell y) (ife (Nat.beq y x) (some 0) none)
    (natSeqK (base y) fun n => natSeqK (shift y) fun s =>
      ife (Nat.beq n x) (some s) (ife (mat e st (Nat.beq n) s matFuel x 1) (some 0) none))

def offs (e : Env) (st : CSt) (v : V) (x : Nat) : Option Nat :=
  pl e.P v none fun i y => ife (bit st.K i) (offsY e st y x) none

/-- A known value whose place has the code `y` is the word of the cell `x`. -/
def isAt (e : Env) (st : CSt) (y x : Nat) : Bool :=
  ife (isCell y) (Nat.beq y x) (match offsY e st y x with
    | some s => Nat.beq s 0
    | none => false)

/-- The cell `x` holds the known value `v`: its place, or a shifted value made a product. -/
def atCell (e : Env) (st : CSt) (v : V) (x : Nat) : Bool := pl e.P v false fun i y => bit st.K i &. isAt e st y x

/-- `v` is known, its place the cell `n`. -/
def inCell (e : Env) (st : CSt) (v : V) (n : Nat) : Bool :=
  pl e.P v false fun i y => bit st.K i &. (isCell y &. Nat.beq y n)

/-- The values are known at these cells. -/
def atCells (e : Env) (st : CSt) (vs : List V) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun cs => List.isEmpty cs)
    (fun v _ r cs => List.rec (motive := fun _ => Bool) false (fun c cs _ => atCell e st v c &. r cs) cs) vs

/-- The values are known, their places the cells from `c` on. -/
def atRun (e : Env) (st : CSt) : List V → Nat → Bool
  | [], _ => true
  | v :: vs, c => inCell e st v c &. atRun e st vs (Nat.succ c)

/-- The cells `x`, `y` hold `a`, `b`, in some order. -/
def pair (e : Env) (st : CSt) (a b : V) (x y : Nat) : Bool :=
  (atCell e st a x &. atCell e st b y) |. (atCell e st a y &. atCell e st b x)

/-- `a + b = s` for shifts found. -/
def sumIs (a b : Option Nat) (s : Nat) : Bool :=
  match a, b with
  | some a, some b => Nat.beq (Nat.add a b) s
  | _, _ => false

/-- `a · b` is the product of the cells `x`, `y` times `g^s`. -/
def prodIs (e : Env) (st : CSt) (a b : V) (x y s : Nat) : Bool :=
  sumIs (offs e st a x) (offs e st b y) s |. sumIs (offs e st a y) (offs e st b x) s

/-- A pointer known, as the cell and the offset an instruction loads through. -/
def ptr (e : Env) (st : CSt) (p : V) (off : Nat) : Option (Nat × Nat) :=
  pl e.P p none fun i y => ife (bit st.K i) (some (base y, Nat.add (shift y) off)) none

/-! ## Values that get their cells -/

/-- The block equates `d` with a value that satisfies `p`, before anything can return. -/
def eqP (d : V) (p : V → Bool) : List Stmt → Bool
  | .atom a :: ss =>
    match a with
    | .assertEq x y | .copy x y =>
      ife (decide (x = d) &. p y) true (ife (decide (y = d) &. p x) true (eqP d p ss))
    | _ => eqP d p ss
  | .call _ _ _ :: ss => eqP d p ss
  | _ => false

/-- **The value `v` is in the cell `c`, or gets it.** It gets its own cell if no path has written it. If every path has,
the block `ss` must equate `v` with the value there. -/
def put (e : Env) (ss : List Stmt) (st : CSt) (v : V) (c : Nat) : Option CSt :=
  pl e.P v none fun i y =>
    ife (bit st.K i) (ife (isAt e st y c) (some st) none)
      (ife (isCell y &. Nat.beq y c)
        (ife (bit st.W c) (ife (bit st.L c &. eqP v (fun u => atCell e st u c) ss) (some (st.know i)) none)
          (ife (Nat.blt c e.size) (some ((st.wr c).know i)) none)) none)

/-- The values are in these cells, or get them. -/
def puts (e : Env) (ss : List Stmt) : List V → List Nat → CSt → Option CSt
  | [], [], st => some st
  | v :: vs, c :: cs, st =>
    match put e ss st v c with
    | some st => puts e ss vs cs st
    | none => none
  | _, _, _ => none

/-- The same of the cells from `c` on. -/
def putRun (e : Env) (ss : List Stmt) : List V → Nat → CSt → Option CSt
  | [], _, st => some st
  | v :: vs, c, st =>
    match put e ss st v c with
    | some st => natSeqK (Nat.succ c) fun c => putRun e ss vs c st
    | none => none

/-- The values are in their own cells, or get them. -/
def putOwn (e : Env) (ss : List Stmt) : List V → CSt → Option CSt
  | [], st => some st
  | v :: vs, st =>
    match cellV e v with
    | some c =>
      match put e ss st v c with
      | some st => putOwn e ss vs st
      | none => none
    | none => none

/-- The cells `x`, `y` hold `a`, `b` in some order, or get them. -/
def put2 (e : Env) (ss : List Stmt) (st : CSt) (a b : V) (x y : Nat) : Option CSt :=
  match puts e ss [a, b] [x, y] st with
  | some st => some st
  | none => puts e ss [a, b] [y, x] st

end
end LeanVM.Compiler.CheckC
