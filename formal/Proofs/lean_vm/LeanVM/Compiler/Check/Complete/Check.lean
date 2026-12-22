/-
  LeanVM.Compiler.Check.Complete.Check

  The check that a placed function writes each cell once, before it reads it.
-/

module

public import LeanVM.Compiler.Check.Sound.Parts
public import LeanVM.Compiler.Complete.Cells
public import LeanVM.Compiler.Sound.Ops
public import LeanVM.Core.Memory.Fresh

/-!
# `checkC`: a placed function writes each cell once, before it reads it

`checkC G fn pf` walks the core body and the placed body together, along every path at once. The state has the
cells written so far on some path (`W`), the cells written on every path (`L`), the values whose cell holds their word
(`K`), each of the three a bit set in one `Nat`, and, by cell, how the cell was computed (`D`) and the loads it holds
(`R`). A cell is defined only when it is in no path's `W`; an instruction on cells already written must be the assertion its core statement makes.

What it knows of the program is `Given`: the places, a function `V → Option Loc`, the registered loop helpers, shared
jump tables and constant parameters.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

export CheckS (nextSel sameFlags)

/-- How a cell was computed. -/
inductive Def where
  | const (x y z : Nat)
  | xor (a b : Nat)
  | mul (a b : Nat)
  /-- The frame pointer. -/
  | fpw
  deriving DecidableEq, Repr, Inhabited

/-- The state of the walk: the cells written on some path, those certainly written, the values known in their cells (by
index), how cells were computed, and the loads each cell holds, a pointer's cell and an offset. -/
structure CSt where
  W : Nat
  L : Nat
  K : Nat
  D : NMap Def
  R : NMap (List (Nat × Nat)) := {}
  deriving Inhabited

/-- What the walk reads of the function. -/
structure Env where
  P : V → Option Loc
  size : Nat
  id : FnId
  nargs : Nat
  reg : FnId → Bool
  /-- The jump tables of callees the program is given, each with its first slot. -/
  shared : List (List FnId × Nat)
  /-- Constant parameters of the function, by position, as limbs. -/
  kcs : List (Nat × Nat × Nat × Nat)

/-- How a block leaves: by a return on every path, or falling through with these placed statements left. -/
inductive Res where
  | ret
  | fall (st : CSt) (ps : List PStmt)
  deriving Inhabited

/-- A value named by its index alone, as the exported core has them. -/
def canon : V → Bool
  | ⟨[], 0, _⟩ => true
  | _ => false

def cellV (e : Env) (v : V) : Option Nat :=
  match e.P v with
  | some (.cell n) => some n
  | _ => none

def CSt.known (st : CSt) (v : V) : Bool := canon v && st.K.testBit v.idx

/-- The cell of a value whose word it holds. -/
def kc (e : Env) (st : CSt) (v : V) : Option Nat :=
  bif st.known v then cellV e v else none

/-- A cell in the frame no path has written. -/
def fr (e : Env) (st : CSt) (n : Nat) : Bool := !st.W.testBit n && Nat.blt n e.size

def CSt.wr (st : CSt) (n : Nat) : CSt :=
  { st with W := st.W ||| 1 <<< n, L := st.L ||| 1 <<< n }

def CSt.df (st : CSt) (n : Nat) (d : Def) : CSt := { st with D := st.D.insert n d }

/-- The cell `n` holds the word at the pointer in the cell `p` past `off`. -/
def CSt.ld (st : CSt) (n p off : Nat) : CSt :=
  match st.R.get? n with
  | some l => { st with R := st.R.insert n ((p, off) :: l) }
  | none => { st with R := st.R.insert n [(p, off)] }

def isLoad (p off : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: l => bif Nat.beq a p && Nat.beq b off then true else isLoad p off l

/-- The cell `n` holds the load of `p` past `off`. -/
def loaded (st : CSt) (n p off : Nat) : Bool :=
  match st.R.get? n with
  | some l => isLoad p off l
  | none => false

def CSt.know (st : CSt) (v : V) : CSt := { st with K := st.K ||| 1 <<< v.idx }

def isConst (st : CSt) (n x y z : Nat) : Bool :=
  match st.D.get? n with
  | some (.const x1 y1 z1) => Nat.beq x1 x && (Nat.beq y1 y && Nat.beq z1 z)
  | _ => false

def isOne (st : CSt) (n : Nat) : Bool := isConst st n 1 0 0

/-- The cell holds the frame pointer (`main`, at frame `0`: `1`). -/
def isFp (e : Env) (st : CSt) (n : Nat) : Bool :=
  match st.D.get? n with
  | some .fpw => true
  | some (.const x y z) => Nat.beq e.id 1 && (Nat.beq x 1 && (Nat.beq y 0 && Nat.beq z 0))
  | _ => false

/-- The products a shifted value's cell may be made through. -/
def matFuel : Nat := 64

/-- The cell `x` is a product of a cell `stop` accepts by constants which, times `acc`, multiply to `g^s`. -/
def mat (st : CSt) (stop : Nat → Bool) (s : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, x, acc =>
    bif stop x then Nat.blt s 1048576 && Nat.beq acc (gpowBits s)
    else match st.D.get? x with
      | some (.mul a c) =>
        match st.D.get? c with
        | some (.const c0 c1 c2) => Nat.beq c1 0 && (Nat.beq c2 0 && mat st stop s n a (Parameters.mulN acc c0))
        | _ => false
      | _ => false

/-- The shift `s` with the known value `v` the word of the cell `x` times `g^s`, if its place gives one. -/
def offs (e : Env) (st : CSt) (v : V) (x : Nat) : Option Nat :=
  bif st.known v then
    match e.P v with
    | some (.cell n) => bif Nat.beq n x then some 0 else none
    | some (.shifted n s) =>
      bif Nat.beq n x then some s else bif mat st (Nat.beq n) s matFuel x 1 then some 0 else none
    | none => none
  else none

/-- The cell `x` holds the known value `v`: its place, or a shifted value made a product. -/
def atCell (e : Env) (st : CSt) (v : V) (x : Nat) : Bool :=
  match offs e st v x with
  | some s => Nat.beq s 0
  | none => false

/-- `a + b = s` for shifts found. -/
def sumIs (a b : Option Nat) (s : Nat) : Bool :=
  match a, b with
  | some a, some b => Nat.beq (a + b) s
  | _, _ => false

/-- The cells `x`, `y` hold `a`, `b`, in some order. -/
def pair (e : Env) (st : CSt) (a b : V) (x y : Nat) : Bool :=
  (atCell e st a x && atCell e st b y) || (atCell e st a y && atCell e st b x)

/-- `a · b` is the product of the cells `x`, `y` times `g^s`. -/
def prodIs (e : Env) (st : CSt) (a b : V) (x y s : Nat) : Bool :=
  sumIs (offs e st a x) (offs e st b y) s || sumIs (offs e st a y) (offs e st b x) s

/-- A pointer known, as the cell and the offset an instruction loads through. -/
def ptr (e : Env) (st : CSt) (p : V) (off : Nat) : Option (Nat × Nat) :=
  bif st.known p then
    match e.P p with
    | some (.cell n) => some (n, off)
    | some (.shifted n s) => some (n, s + off)
    | none => none
  else none

/-- `a` and `b` are in one cell. -/
def sameCell (e : Env) (st : CSt) (a b : V) : Bool :=
  match cellV e b with
  | some B => st.known b && atCell e st a B
  | none =>
    match cellV e a with
    | some A => st.known a && atCell e st b A
    | none => false

/-- The cell of `d` holds the load of the cell `p` past `off`. -/
def loadedAt (e : Env) (st : CSt) (d : V) (p off : Nat) : Bool :=
  match cellV e d with
  | some C => loaded st C p off
  | none => false

/-- The place of `p` is the address of the frame's cell `base`: the frame's own pointer shifted by it, or that made a
product. -/
def isAddr (e : Env) (st : CSt) (p : V) (base : Nat) : Bool :=
  match e.P p with
  | some (.shifted n s) => isFp e st n && Nat.beq s base
  | some (.cell x) => mat st (isFp e st) base matFuel x 1
  | none => false

/-- `{x, y} = {a, b}`. -/
def same2 (x y a b : Nat) : Bool := (Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a)

/-- The straight-line instructions that define a fresh cell from cells already written. -/
def drain (e : Env) : CSt → List PStmt → CSt × List PStmt
  | st, [] => (st, [])
  | st, .op h o :: ps =>
    match o with
    | .set c (.const x y z) =>
      bif fr e st c then drain e ((st.wr c).df c (.const x y z)) ps else (st, .op h o :: ps)
    | .xor a b c =>
      bif fr e st c && (st.L.testBit a && st.L.testBit b) then drain e ((st.wr c).df c (.xor a b)) ps
      else (st, .op h o :: ps)
    | .mul a b c =>
      bif fr e st c && (st.L.testBit a && st.L.testBit b) then drain e ((st.wr c).df c (.mul a b)) ps
      else (st, .op h o :: ps)
    | .deref q 0 0 .fp =>
      match ps with
      | .op h1 (.deref q1 0 d .cell) :: ps1 =>
        bif Nat.beq q1 q && (Nat.beq d (q + 1) && (fr e st q && fr e st (q + 1))) then
          drain e (((st.wr q).wr (q + 1)).df (q + 1) .fpw) ps1
        else (st, .op h (.deref q 0 0 .fp) :: .op h1 (.deref q1 0 d .cell) :: ps1)
      | ps => (st, .op h (.deref q 0 0 .fp) :: ps)
    | o => (st, .op h o :: ps)
  | st, s :: ps => (st, s :: ps)

/-- `v` gets its cell, no path having written it. -/
def defV (e : Env) (st : CSt) (v : V) : Option CSt :=
  match cellV e v with
  | some c => bif canon v && fr e st c then some ((st.wr c).know v) else none
  | none => none

/-- `v` is known or gets its cell. -/
def needV (e : Env) (st : CSt) (v : V) : Option CSt :=
  bif (kc e st v).isSome then some st else defV e st v

def needVs (e : Env) : List V → CSt → Option CSt
  | [], st => some st
  | v :: vs, st =>
    match needV e st v with
    | some st1 => needVs e vs st1
    | none => none

def allKnown (st : CSt) : List V → Bool
  | [] => true
  | v :: vs => st.known v && allKnown st vs

/-- The definition of the cell `c` satisfies `p`. -/
def hitAt (st : CSt) (c : Nat) (p : Def → Bool) : Bool :=
  match st.D.get? c with
  | some x => p x
  | none => false

/-- `v` is known, its place the cell `n`. -/
def inCell (e : Env) (st : CSt) (v : V) (n : Nat) : Bool :=
  match kc e st v with
  | some c => Nat.beq c n
  | none => false

/-- The value `d` in the cell `c`, whose definition is a relation the core statement gives: known from then on. If not
known by its definition it must already be known, and the head instruction (`hd`) assert the relation. -/
def byDef (e : Env) (st : CSt) (ps : List PStmt) (d : V) (hit : Nat → Def → Bool) (hd : Nat → LOp → Bool) :
    Option (CSt × List PStmt) :=
  match cellV e d with
  | none => none
  | some c =>
    bif canon d && hitAt st c (hit c) then some (st.know d, ps)
    else bif st.known d then
      match ps with
      | .op _ o :: ps1 => bif hd c o then some (st, ps1) else none
      | _ => none
    else none

/-- `d = a · b` with the factor `b` not known: the instruction gives it its word. -/
def divA (e : Env) (st : CSt) (ps : List PStmt) (d a b : V) : Option (CSt × List PStmt) :=
  match cellV e b, ps with
  | some B, .op _ (.mul x y z) :: ps1 =>
    bif atCell e st d z && (((atCell e st a x && Nat.beq y B) || (atCell e st a y && Nat.beq x B)) &&
        (canon b && fr e st B)) then some ((st.wr B).know b, ps1) else none
  | _, _ => none

def hintIn : Hint → List V
  | .witness _ d => heapIn d
  | .bits v _ _ d => v :: heapIn d
  | .bitsExp v _ d => v :: heapIn d
  | .digitsExp v _ _ _ _ sc d => v :: (sc.toList ++ heapIn d)
  | .windowsExp v _ _ _ d => v :: heapIn d
  | .limbs v _ => [v]
  | .log2Ceil b _ _ _ => heapIn b
  | .inverse x _ => [x]
  | .alloc _ _ => []
  | .allocDyn _ s => [s]
where
  heapIn : Dest → List V
    | .stack _ => []
    | .heap p _ _ => [p]

/-- The values a hint writes (`log2Ceil` names the bits it reads as a destination). -/
def hintOut : Hint → List V
  | .witness _ d => stackOut d
  | .bits _ _ _ d => stackOut d
  | .bitsExp _ _ d => stackOut d
  | .digitsExp _ _ _ _ _ _ d => stackOut d
  | .windowsExp _ _ _ _ d => stackOut d
  | .limbs _ ds => ds
  | .log2Ceil b _ _ dst => dst :: stackOut b
  | .inverse _ dst => [dst]
  | .alloc dst _ => [dst]
  | .allocDyn dst _ => [dst]
where
  stackOut : Dest → List V
    | .stack cells => cells
    | .heap _ _ _ => []

/-- The values are known at these cells. -/
def atCells (e : Env) (st : CSt) : List V → List Nat → Bool
  | [], [] => true
  | v :: vs, c :: cs =>
    atCell e st v c && atCells e st vs cs
  | _, _ => false

/-- `assert_in_k`: a `JUMP` on a cell holding `0`, its operands the two values' cells. -/
def ckAssertInK (a b : V) (e : Env) (st : CSt) (ps : List PStmt) : Option (CSt × List PStmt) :=
  match ps with
  | .op _ (.jump z x y) :: ps1 =>
    bif isConst st z 0 0 0 && (atCell e st a x && atCell e st b y) then some (st, ps1) else none
  | _ => none

/-- The cell `C` is `SET` to `1`. -/
def setsOne (C : Nat) : LOp → Bool
  | .set o (.const x y z) => Nat.beq o C && (Nat.beq x 1 && (Nat.beq y 0 && Nat.beq z 0))
  | _ => false

/-- `assert a != b`: `p = x · inv`, drained if it is what defines the cell of `p`, then `p = 1`. The cell of `p` holds
its word if `p` is known, or by its definition, the product or the constant `1`. -/
def ckAssertNe (x inv p : V) (e : Env) (st : CSt) (ps : List PStmt) : Option (CSt × List PStmt) :=
  match cellV e p with
  | some C =>
    bif canon p && (st.known x && (st.known inv && (st.known p || hitAt st C (fun d => match d with
        | .mul a b => pair e st x inv a b
        | .const a b c => Nat.beq a 1 && (Nat.beq b 0 && Nat.beq c 0)
        | _ => false)))) then
      match ps with
      | .op _ (.mul a b c) :: .op _ o :: ps1 =>
        bif Nat.beq c C && (pair e st x inv a b && setsOne C o) then some (st.know p, ps1) else none
      | .op _ o :: ps1 => bif setsOne C o then some (st.know p, ps1) else none
      | _ => none
    else none
  | none => none

/-- The values have the consecutive cells from `c` on, all in the frame: the cells of those not in the set `K`, and
those values, as sets. -/
def outRun (e : Env) (K : Nat) : List V → Nat → Option (Nat × Nat)
  | [], c => bif Nat.ble c e.size then some (0, 0) else none
  | v :: vs, c =>
    match cellV e v with
    | some n =>
      bif Nat.beq n c && canon v then
        match outRun e K vs (Nat.succ c) with
        | some (M, N) =>
          bif K.testBit v.idx then some (M, N) else some (M ||| 1 <<< c, N ||| 1 <<< v.idx)
        | none => none
      else none
    | none => none

/-- The cells `M` are written, the values `N` known. -/
def CSt.run (st : CSt) (M N : Nat) : CSt := { st with W := st.W ||| M, L := st.L ||| M, K := st.K ||| N }

/-- `KECCAK`: it reads the cells of the seventeen known values `ins` and writes the run of the values `outs`, each
new, its cell written by no path, or known. -/
def ckKeccak (ins outs : List V) (f : KeccakFlags) (e : Env) (st : CSt) (ps : List PStmt) :
    Option (CSt × List PStmt) :=
  match ps with
  | .op _ (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 g) :: ps1 =>
    bif sameFlags g f && atCells e st ins [m0, m1, m2, m3, t, Nat.add t 1, Nat.add t 2, Nat.add t 3, b8,
        cap, Nat.add cap 1, Nat.add cap 2, Nat.add cap 3, x0, Nat.add x0 1, x1, Nat.add x1 1] then
      match outRun e st.K outs out with
      | some (M, N) =>
        bif Nat.beq (st.W &&& M) 0 then some (st.run M N, ps1) else none
      | none => none
    else none
  | _ => none

/-- An atom. -/
def atomC (e : Env) (st : CSt) (ps : List PStmt) : Atom → Option (CSt × List PStmt)
  | .const d c =>
    byDef e st ps d (fun _ x => match x with
      | .const x y z => decide ((x, y, z) = limbsOf c)
      | _ => false)
      (fun n o => match o with
        | .set z (.const x y w) => Nat.beq z n && decide ((x, y, w) = limbsOf c)
        | _ => false)
  | .add d a b =>
    bif st.known a && st.known b then
      byDef e st ps d (fun _ x => match x with | .xor x y => pair e st a b x y | _ => false)
        (fun c o => match o with | .xor x y z => Nat.beq z c && pair e st a b x y | _ => false)
    else none
  | .mul d a b =>
    bif st.known a then
      bif st.known b then
        match e.P d with
        | some (.shifted o s) =>
          bif canon d && hitAt st o (fun x => match x with | .mul x y => prodIs e st a b x y s | _ => false) then
            some (st.know d, ps)
          else none
        | _ =>
          byDef e st ps d (fun _ x => match x with | .mul x y => prodIs e st a b x y 0 | _ => false)
            (fun c o => match o with | .mul x y z => Nat.beq z c && pair e st a b x y | _ => false)
      else divA e st ps d a b
    else divA e st ps d b a
  | .copy d s =>
    match cellV e d with
    | some C =>
      bif canon d && atCell e st s C then some (st.know d, ps)
      else bif st.known s then
        byDef e st ps d
          (fun _ x => match x with
            | .mul x y => (atCell e st s x && isOne st y) || (atCell e st s y && isOne st x)
            | _ => false)
          (fun c o => match o with
            | .mul x y z => Nat.beq z c && ((atCell e st s x && isOne st y) || (atCell e st s y && isOne st x))
            | _ => false)
      else none
    | none => none
  | .assertEq a b =>
    bif sameCell e st a b then some (st, ps)
    else match ps with
      | .op _ (.mul x y z) :: ps1 => bif isOne st y && pair e st a b x z then some (st, ps1) else none
      | _ => none
  | .load d p off =>
    match ptr e st p off with
    | some (A, o) =>
      bif canon d && loadedAt e st d A o then some (st.know d, ps)
      else match ps with
        | .op _ (.deref x o1 z .cell) :: ps1 =>
          bif Nat.beq x A && Nat.beq o1 o then
            bif atCell e st d z then some (st.ld z A o, ps1)
            else match cellV e d with
              | some C =>
                bif Nat.beq C z && (canon d && fr e st C) then some (((st.wr C).know d).ld C A o, ps1) else none
              | none => none
          else none
        | _ => none
    | none => none
  | .rangeCheck x y t1 t2 k =>
    match cellV e y, cellV e t1, cellV e t2, ps with
    | some Y, some T1, some T2,
        .op _ (.deref x1 0 d1 .cell) :: .op _ (.mul x2 y2 z2) :: .op _ (.deref x3 0 d3 .cell) :: ps1 =>
      bif atCell e st x x1 && (atCell e st k z2 && (Nat.beq d1 T1 && (same2 x2 y2 x1 Y &&
          (Nat.beq x3 Y && Nat.beq d3 T2)))) then
        match needV e st y with
        | some st1 => some (st1, ps1)
        | none => none
      else none
    | _, _, _, _ => none
  | .touch t p =>
    match cellV e t, ps with
    | some T, .op _ (.deref x 0 d .cell) :: ps1 =>
      bif atCell e st p x && Nat.beq d T then some (st, ps1) else none
    | _, _ => none
  | .hint h =>
    bif allKnown st (hintIn h) then
      match needVs e (hintOut h) st with
      | some st1 => some (st1, ps)
      | none => none
    else none
  | .frameAddr p run =>
    match run with
    | r :: _ =>
      match cellV e r, needVs e run st with
      | some base, some st1 =>
        bif canon p && isAddr e st p base then some (st1.know p, ps) else none
      | _, _ => none
    | [] => none
  | .assertInK a b => ckAssertInK a b e st ps
  | .assertNe x inv p => ckAssertNe x inv p e st ps
  | .keccak ins outs f => ckKeccak ins outs f e st ps

/-- A value the block equates with `d` before anything can return, among those that satisfy `p`. -/
def eqP (d : V) (p : V → Bool) : List Stmt → Option V
  | .atom a :: ss =>
    match a with
    | .assertEq x y | .copy x y =>
      bif decide (x = d) && p y then some y else bif decide (y = d) && p x then some x else eqP d p ss
    | _ => eqP d p ss
  | .call _ _ _ :: ss => eqP d p ss
  | _ => none

/-- The values a statement defines. -/
def defsOf : Stmt → List V
  | .atom a =>
    match a with
    | .const d _ | .add d _ _ | .mul d _ _ | .copy d _ | .load d _ _ => [d]
    | .hint h => hintOut h
    | .keccak _ outs _ => outs
    | .frameAddr _ run => run
    | _ => []
  | .call _ _ rets => rets
  | .dispatch _ _ _ rets => rets
  | _ => []

/-- **A joined value**: placed in a cell written already, whose value the block `ss` equates with it later on. It is
known before its own definition, which then asserts a relation. -/
def joinV (e : Env) (st : CSt) (ss : List Stmt) (d : V) : CSt :=
  bif canon d && !st.K.testBit d.idx then
    match cellV e d with
    | some c =>
      bif st.L.testBit c then
        match eqP d (fun y => atCell e st y c) ss with
        | some _ => st.know d
        | none => st
      else st
    | none => st
  else st

def joinVs (e : Env) (ss : List Stmt) : List V → CSt → CSt
  | [], st => st
  | d :: ds, st => joinVs e ss ds (joinV e st ss d)

def Res.isRet : Res → Bool
  | .ret => true
  | .fall _ _ => false

/-- After two branches from the state `s`, whose facts on cells stay: written on some path, written on every path that
falls through. A branch that returns leaves nothing. -/
def joinR (s : CSt) (ps : List PStmt) : Res → Res → Res
  | .ret, .ret => .ret
  | .ret, .fall b _ => .fall { b with D := s.D, R := s.R } ps
  | .fall a _, .ret => .fall { a with D := s.D, R := s.R } ps
  | .fall a _, .fall b _ => .fall ⟨a.W ||| b.W, a.L &&& b.L, a.K &&& b.K, s.D, s.R⟩ ps

/-- A branch ends its placed statements. -/
def Res.done : Res → Bool
  | .ret => true
  | .fall _ [] => true
  | .fall _ _ => false

/-- An arm ends by the jump to the join, the last by falling into it. -/
def Res.armDone (last : Bool) (join one sfp : Nat) : Res → Bool
  | .ret => true
  | .fall _ [] => last
  | .fall _ [.op [] (.jump o j s)] => !last && (Nat.beq o one && (Nat.beq j join && Nat.beq s sfp))
  | .fall _ _ => false

/-- A state with the cell `n` written, by a branch that falls through. -/
def Res.wrF (e : Env) (n : Nat) : Res → Option Res
  | .ret => some .ret
  | .fall st ps => bif fr e st n then some (.fall (st.wr n) ps) else none

/-- The values are known at the cells from `c` on. -/
def atRun (e : Env) (st : CSt) : List V → Nat → Bool
  | [], _ => true
  | v :: vs, c =>
    inCell e st v c && atRun e st vs (Nat.succ c)

def isNil {α : Type} : List α → Bool
  | [] => true
  | _ => false

/-- What every conditional call site must satisfy: its two new cells, the condition's and the arguments' cells, no
return cell; the callee's own pointer is written only for a registered loop helper. -/
def siteC (e : Env) (st : CSt) (c : V) (f : FnId) (args : List V) (s : CallSite) : Bool :=
  Nat.beq s.callee f && ((!s.loop.isSome || e.reg f) && (isNil s.rets && (fr e st s.nfp &&
    (fr e (st.wr s.nfp) s.entry && (atCell e st c s.oc && atCells e st args s.args)))))

/-- `callIf c f args` placed as a call that comes back, `f` another function. -/
def callIfC (c : V) (f : FnId) (args : List V) (e : Env) (st : CSt) : List PStmt → Option Res
  | .call _ s :: ps =>
    bif !s.tail && (!Nat.beq f e.id && siteC e st c f args s) then some (.fall ((st.wr s.nfp).wr s.entry) ps) else none
  | _ => none

/-- The `return []` after a closing call. -/
def endC (e : Env) (st : CSt) (ps : List PStmt) : Option Res :=
  match (drain e st ps).2 with
  | .ret _ one :: _ => bif !Nat.beq e.id 1 && isOne (drain e st ps).1 one then some .ret else none
  | _ => none

/-- `x` is one of the constant parameters `kcs`. -/
def constIn (x : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | y :: ys => (Nat.beq x.1 y.1 && (Nat.beq x.2.1 y.2.1 && (Nat.beq x.2.2.1 y.2.2.1 && Nat.beq x.2.2.2 y.2.2.2))) ||
      constIn x ys

/-- The limbs a closing call writes are of constant parameters. -/
def constsIn (kcs : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | x :: xs => constIn x kcs && constsIn kcs xs

/-- The call into the next frame, whose pointer is in the cell `n`. -/
def nextC (c : V) (f : FnId) (args : List V) (e : Env) (st : CSt) (n : Nat) :
    List PStmt → Option Res
  | .loopNext _ g nfp entry oc one las cs :: ps =>
    bif Nat.beq g f && (Nat.beq nfp n && (fr e st entry && (isOne st one && (atCell e st c oc &&
        (atCells e st args las && constsIn e.kcs cs))))) then endC e (st.wr entry) ps else none
  | _ => none

/-- The block `[callIf c f args, return []]`, its definable instructions drained: a tail call, or the frame's size, the
next frame's pointer and the call into it. -/
def closingC (c : V) (f : FnId) (args : List V) (e : Env) (st : CSt) :
    List PStmt → Option Res
  | .call _ s :: ps =>
    bif s.tail && siteC e st c f args s then endC e ((st.wr s.nfp).wr s.entry) ps else none
  | .op _ (.set k .frameSize) :: .op _ (.mul a b n) :: ps =>
    bif Nat.beq f e.id && (e.reg f && (fr e st k && (fr e (st.wr k) n &&
        ((isFp e st a && Nat.beq b k) || (isFp e st b && Nat.beq a k))))) then
      nextC c f args e (drain e ((st.wr k).wr n) ps).1 n (drain e ((st.wr k).wr n) ps).2
    else none
  | _ => none

/-- `closingC` where the block ends by one. -/
def closeS (e : Env) (s : Stmt) (ss : List Stmt) (st : CSt) (ps : List PStmt) : Option Res :=
  match s, ss with
  | .callIf c f args, [.ret []] => closingC c f args e st ps
  | _, _ => none

/-! ## The fused `match` of calls -/

/-- The core callees are the placed ones and the shared table's, none the function itself: one pass. -/
def calleesOk (id : Nat) : List FnId → List FnId → List FnId → Bool
  | [], [], [] => true
  | f :: fs, c :: cs, t :: ts => Nat.beq c f && (Nat.beq t f && (!Nat.beq f id && calleesOk id fs cs ts))
  | _, _, _ => false

/-- The shared jump table whose first slot is `first`. -/
def tableAt (first : Nat) : List (List FnId × Nat) → Option (List FnId)
  | [] => none
  | (ts, n) :: l => bif Nat.beq n first then some ts else tableAt first l

/-- A fused `match` of calls: the selector and the arguments known, the shared frame's pointer, the join and the entry
fresh, the table one of `e.shared`. -/
def ckDisp (x : V) (fs : List FnId) (args rets : List V) (e : Env) (st : CSt) (ps : List PStmt) : Option Res :=
  match ps with
  | .dispatch _ cs nfp join lx entry one first las lrs :: ps1 =>
    match tableAt first e.shared with
    | some ts =>
      bif calleesOk e.id fs cs ts && (fr e st nfp && (fr e (st.wr nfp) join &&
          (fr e ((st.wr nfp).wr join) entry && (atCell e st x lx && (isOne st one && atCells e st args las))))) then
        match needVs e rets (((st.wr nfp).wr join).wr entry) with
        | some st1 => bif atCells e st1 rets lrs then some (.fall st1 ps1) else none
        | none => none
      else none
    | none => none
  | _ => none

/-! ## Open chains

A chain spans several core `match_`es, one stage each. Between two stages the walk is at an open chain (`Och`): the
stages left, entered by the jump through the table of the first. -/

/-- How an arm of a stage leaves: falling into the join, by the jump to it, or by the jump through the table `nf` of
the next stage, at the selector `x`. -/
inductive Leave where
  | fall
  | join (join one sfp : Nat)
  | next (x : V) (nf one sfp : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What a run of arms leaves: a return on every path, or the cells written on some path (`W`), those written on every
path that falls through (`L`), and the values known on every such path (`K`). -/
inductive Sm where
  | ret
  | fall (W L K : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Two runs of arms of one stage. -/
def Sm.join : Sm → Sm → Sm
  | .ret, b => b
  | .fall W L K, .ret => .fall W L K
  | .fall W L K, .fall W1 L1 K1 => .fall (W ||| W1) (L &&& L1) (K &&& K1)

def CSt.sm (st : CSt) : Sm := .fall st.W st.L st.K

/-- The end of an arm: what is left of its placed statements is how it leaves. The arm reads the next stage's selector,
so it must know it, and writes the entry's cell. -/
def Leave.out (e : Env) (X : Leave) : Res → Option Sm
  | .ret => some .ret
  | .fall st ps =>
    match X with
    | .fall => match ps with
      | [] => some st.sm
      | _ => none
    | .join jn one sfp => match ps with
      | [.op [] (.jump o d s)] =>
        bif Nat.beq o one && (Nat.beq d jn && Nat.beq s sfp) then some st.sm else none
      | _ => none
    | .next x nf one sfp => match ps with
      | [.op [] (.slot lx n c), .op [] (.jump o d s)] =>
        bif Nat.beq n nf && (Nat.beq o one && (Nat.beq d c && (Nat.beq s sfp && (atCell e st x lx && fr e st c))))
        then some (st.wr c).sm else none
      | _ => none

/-- An open chain: its cells, the tables and the arms of the stages left. -/
structure Och where
  join : Nat
  one : Nat
  sfp : Nat
  firsts : List Nat
  stages : List (List (List PStmt))
  deriving Inhabited

/-- `as` is no longer than `bs`. -/
def leLen {α β : Type} : List α → List β → Bool
  | [], _ => true
  | _ :: as, _ :: bs => leLen as bs
  | _ :: _, [] => false

/-- The walk goes on after a stage, its facts on cells those of the state `s` before it. -/
def Sm.go (s : CSt) (k : CSt → Option Res) : Option Sm → Option Res
  | some (.fall W L K) => k ⟨W, L, K, s.D, s.R⟩
  | some .ret => some .ret
  | none => none

/-- A stage of the open chain `o`, `run ex exLast blocks` the check of its arms, the next selector `nx`: then the block
after the chain (`kL`) or the chain left (`kO`). -/
def stageC (o : Och) (nx : Option V) (run : Leave → Leave → List (List PStmt) → Option Sm) (s : CSt)
    (kL : CSt → Option Res) (kO : Och → CSt → Option Res) : Option Res :=
  match o with
  | ⟨join, one, sfp, firsts, stages⟩ =>
    match stages with
    | [] => none
    | [blocks] => Sm.go s kL (run (.join join one sfp) .fall blocks)
    | blocks :: b :: Sg =>
      match firsts, nx with
      | _ :: nf :: fs, some x =>
        Sm.go s (kO ⟨join, one, sfp, nf :: fs, b :: Sg⟩) (run (.next x nf one sfp) (.next x nf one sfp) blocks)
      | _, _ => none

/-- The head of a chain of two stages or more, at the statement `s` with `ss` after it: the chain it opens, the state in
its first stage's arms, the placed statements after it. -/
def openAt (e : Env) (s : Stmt) (ss : List Stmt) (st : CSt) (ps : List PStmt) : Option (Och × CSt × List PStmt) :=
  match s with
  | .match_ x _ =>
    match ps with
    | .chain _ join lx entry one sfp firsts (b :: b1 :: Sg) :: ps1 =>
      bif atCell e st x lx && (isOne st one && (isFp e st sfp &&
          (fr e st join && (fr e (st.wr join) entry && leLen (b1 :: Sg) ss)))) then
        some (⟨join, one, sfp, firsts, b :: b1 :: Sg⟩, (st.wr join).wr entry, ps1)
      else none
    | _ => none
  | _ => none

mutual
/-- A statement, the definable instructions before it drained. -/
def ckS (e : Env) : Stmt → CSt → List PStmt → Option Res
  | .atom a, st, ps =>
    match atomC e st ps a with
    | some (st1, ps1) => some (.fall st1 ps1)
    | none => none
  | .ite c z n, st, ps =>
    match ps with
    | .ite _ lc bd sfp zb he ed one nb :: ps1 =>
      bif atCell e st c lc && (fr e st bd && isFp e st sfp) then
        match ckL e z (st.wr bd) zb with
        | some rz =>
          bif rz.done then
            match he with
            | true =>
              bif isOne st one then
                match rz.wrF e ed, ckL e n (st.wr bd) nb with
                | some rz1, some rn => bif rn.done then some (joinR st ps1 rz1 rn) else none
                | _, _ => none
              else none
            | false => bif isNil n then some (joinR st ps1 rz (.fall (st.wr bd) [])) else none
          else none
        | none => none
      else none
    | _ => none
  | .match_ x arms, st, ps =>
    match ps with
    | .chain _ join lx entry one sfp [_] [blocks] :: ps1 =>
      bif atCell e st x lx && (isOne st one && (isFp e st sfp &&
          (fr e st join && fr e (st.wr join) entry))) then
        ckArms e arms blocks ((st.wr join).wr entry) join one sfp ps1
      else none
    | _ => none
  | .call f args rets, st, ps =>
    match ps with
    | .call _ c :: ps1 =>
      bif Nat.beq c.callee f && (!Nat.beq f e.id && (!c.tail && ((!c.loop.isSome || e.reg f) &&
          (fr e st c.nfp && (fr e (st.wr c.nfp) c.entry && (isOne st c.oc && atCells e st args c.args)))))) then
        match needVs e rets ((st.wr c.nfp).wr c.entry) with
        | some st1 => bif atCells e st1 rets c.rets then some (.fall st1 ps1) else none
        | none => none
      else none
    | _ => none
  | .ret vs, st, ps =>
    match ps with
    | .ret _ one :: _ =>
      bif !Nat.beq e.id 1 && (isOne st one && atRun e st vs (2 + e.nargs)) then some .ret else none
    | .halt _ one dest :: _ =>
      bif Nat.beq e.id 1 && (isOne st one && (fr e st dest && allKnown st vs)) then some .ret else none
    | _ => none
  | .callIf c f args, st, ps => callIfC c f args e st ps
  | .dispatch x fs args rets, st, ps => ckDisp x fs args rets e st ps

/-- A block. -/
def ckL (e : Env) : List Stmt → CSt → List PStmt → Option Res
  | [], st, ps => some (.fall (drain e st ps).1 (drain e st ps).2)
  | s :: ss, st, ps =>
    match closeS e s ss (drain e st ps).1 (drain e st ps).2 with
    | some r => some r
    | none =>
      match openAt e s ss (drain e st ps).1 (drain e st ps).2 with
      | some (o, st1, ps1) =>
        stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st1) st1 (fun st2 => ckL e ss st2 ps1)
          (fun o1 st2 => ckO e ss o1 st2 ps1)
      | none =>
        match ckS e s (joinVs e ss (defsOf s) (drain e st ps).1) (drain e st ps).2 with
        | some (.fall st1 ps1) => ckL e ss st1 ps1
        | r => r

/-- A block entered by the open chain `o`: its first statements are the chain's stages, `ps` is placed after the
chain. -/
def ckO (e : Env) : List Stmt → Och → CSt → List PStmt → Option Res
  | [], _, _, _ => none
  | s :: ss, o, st, ps =>
    stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st) st (fun st2 => ckL e ss st2 ps)
      (fun o1 st2 => ckO e ss o1 st2 ps)

/-- The arms of the `match` `s`. -/
def ckM (e : Env) : Stmt → Leave → Leave → List (List PStmt) → CSt → Option Sm
  | .match_ _ arms, ex, exl, bs, st => ckRun e ex exl arms bs st
  | _, _, _, _, _ => none

/-- A run of arms of one stage, each from the state `st` at the stage's head, all but the last leaving by `ex`, the last
by `exl`. -/
def ckRun (e : Env) (ex exl : Leave) : List (List Stmt) → List (List PStmt) → CSt → Option Sm
  | [], [], _ => some .ret
  | a :: as, b :: bs, st =>
    match ckL e a st b with
    | some r =>
      match (bif isNil bs then exl else ex).out e r with
      | some m =>
        match ckRun e ex exl as bs st with
        | some m1 => some (m.join m1)
        | none => none
      | none => none
    | none => none
  | _, _, _ => none

/-- The arms of a `match`, each from the state at its head. -/
def ckArms (e : Env) : List (List Stmt) → List (List PStmt) → CSt → Nat → Nat → Nat → List PStmt → Option Res
  | [], [], _, _, _, _, _ => some .ret
  | a :: as, b :: bs, st, join, one, sfp, ps1 =>
    match ckL e a st b with
    | some r =>
      bif r.armDone (isNil bs) join one sfp then
        match ckArms e as bs st join one sfp ps1 with
        | some r1 => some (joinR st ps1 r r1)
        | none => none
      else none
    | none => none
  | _, _, _, _, _, _, _ => none
end

/-- The cells of the temporaries, each in the frame. -/
def tmpSet (e : Env) : List V → Nat → Option Nat
  | [], W => some W
  | t :: ts, W =>
    match cellV e t with
    | some c => bif Nat.ble 2 c && Nat.blt c e.size then tmpSet e ts (W ||| 1 <<< c) else none
    | none => none

/-- The parameters in the cells from `c` on. -/
def initP (e : Env) : List V → Nat → CSt → Option CSt
  | [], _, st => some st
  | v :: vs, c, st =>
    match cellV e v with
    | some n =>
      bif Nat.beq n c && (canon v && fr e st c) then initP e vs (Nat.succ c) ((st.wr c).know v) else none
    | none => none

/-- A registered loop helper's own pointer. -/
def initSelf (e : Env) (st : CSt) : Option CSt :=
  bif e.reg e.id then
    bif fr e st (2 + e.nargs) then some ((st.wr (2 + e.nargs)).df (2 + e.nargs) .fpw) else none
  else some st

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: as => p a && allB p as

/-- Every cell an instruction names is in the frame. -/
def belowB (size : Nat) (ops : List LOp) : Bool :=
  allB (fun o => allB (fun c => Nat.blt c size) (opCells o)) ops

/-! ## Frame addresses

A pass of its own over every `frameAddr`, on the path or not: the walk stops at a return. -/

/-- The values are placed in the consecutive cells from `c` on, all in the frame. -/
def runPl (e : Env) : List V → Nat → Bool
  | [], _ => true
  | v :: vs, c =>
    match cellV e v with
    | some n => Nat.beq n c && (Nat.blt c e.size && runPl e vs (Nat.succ c))
    | none => false

/-- `frameAddr p run`: the run is in consecutive cells of the frame past the header; the pointer has a cell, or is a
cell of the frame shifted by the run's first. -/
def addrB (e : Env) (p : V) : List V → Bool
  | [] => false
  | r :: rs =>
    match cellV e r with
    | some b =>
      Nat.ble 2 b && (runPl e (r :: rs) b &&
        match e.P p with
        | some (.cell _) => true
        | some (.shifted n s) => Nat.beq s b && (Nat.ble 2 n && Nat.blt n e.size)
        | none => false)
    | none => false

mutual
def addrS (e : Env) : Stmt → Bool
  | .atom a =>
    match a with
    | .frameAddr p run => addrB e p run
    | _ => true
  | .ite _ z n => addrL e z && addrL e n
  | .match_ _ arms => addrA e arms
  | _ => true

/-- Every frame address of a block. -/
def addrL (e : Env) : List Stmt → Bool
  | [] => true
  | s :: ss => addrS e s && addrL e ss

def addrA (e : Env) : List (List Stmt) → Bool
  | [] => true
  | a :: as => addrL e a && addrA e as
end

/-- What the check is given beside the function: the places, the registered loop helpers, the jump tables of callees,
each with its first slot, and constant parameters of the function, by position, as limbs. -/
structure Given where
  P : V → Option Loc
  reg : FnId → Bool := fun _ => false
  shared : List (List FnId × Nat) := []
  kcs : List (Nat × Nat × Nat × Nat) := []

def envOf (G : Given) (fn : Core.Fn) (pf : PFn) : Env :=
  ⟨G.P, pf.frameSize, fn.id, fn.params.length, G.reg, G.shared, G.kcs⟩

/-- **The check of a placed function.** -/
def checkC (G : Given) (fn : Core.Fn) (pf : PFn) : Bool :=
  let e := envOf G fn pf
  Nat.ble 2 e.size && (belowB e.size (blockOps pf.body 0) && (addrL e fn.body &&
    match tmpSet e (Stmt.tmpsList fn.body) 3 with
    | some W =>
      match initP e fn.params 2 ⟨W, 0, 0, {}, {}⟩ with
      | some st =>
        match initSelf e st with
        | some st1 =>
          match ckL e fn.body st1 pf.body with
          | some .ret => true
          | _ => false
        | none => false
      | none => false
    | none => false))

end
end LeanVM.Compiler.CheckC
