/-
  LeanVM.Compiler.Check.Complete.Check

  The check that a placed function writes each cell once, before it reads it.
-/

module

public import LeanVM.Compiler.Check.Complete.State
public import LeanVM.Compiler.Keys

/-!
# The walk of the completeness check

`ckL` walks the core body and the placed body together, along every path at once, on the state of `State.lean`. A cell
is defined only when it is in no path's `W`; an instruction on cells already written must be the assertion its core
statement makes. The kernel evaluates the walk (`Kernel/Prim.lean`), and the generator runs it.

An atom is taken by the instructions at the head of the placed code (`atomI`), or by what the instructions met before
left in its cells (`atomD`). Every value that gets its word gets it by `put`.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

local infixr:35 " &. " => band
local infixr:30 " |. " => bor

def isNil {α : Type} : List α → Bool
  | [] => true
  | _ => false

/-! ## Atoms -/

/-- `x`, `y`, `z` are the limbs of `c`. -/
def limbsB (c : Parameters.E) (x y z : Nat) : Bool :=
  match limbsOf c with
  | (a, b, d) => Nat.beq a x &. (Nat.beq b y &. Nat.beq d z)

/-- `{x, y} = {a, b}`. -/
def same2 (x y a b : Nat) : Bool := (Nat.beq x a &. Nat.beq y b) |. (Nat.beq x b &. Nat.beq y a)

/-- `x · y` is a product of `s` by `1`. -/
def timesOne (e : Env) (st : CSt) (s : V) (x y : Nat) : Bool :=
  (atCell e st s x &. isOne e st y) |. (atCell e st s y &. isOne e st x)

/-- The state and the placed statements left, for a state found. -/
def andThen (ps : List PStmt) : Option CSt → Option (CSt × List PStmt)
  | some st => some (st, ps)
  | none => none

/-- `d` is put in the cell `c`, computed there as `r`. -/
def putD (e : Env) (ss : List Stmt) (st : CSt) (d : V) (c : Nat) (r : Def) (ps : List PStmt) :
    Option (CSt × List PStmt) :=
  match put e ss st d c with
  | some st1 => some (st1.df e c r (bnot (bit st.W c) |. e.tb.lists c), ps)
  | none => none

/-- `d` is known if `p`, of its place's code, says that its place holds its word. -/
def knowIf (e : Env) (st : CSt) (d : V) (p : Nat → Bool) : Option CSt :=
  pl e.P d none fun i y => ife (p y) (some (st.know i)) none

/-- The cell `C` is `SET` to `1`. -/
def setsOne (C : Nat) : LOp → Bool
  | .set o (.const x y z) => Nat.beq o C &. (Nat.beq x 1 &. (Nat.beq y 0 &. Nat.beq z 0))
  | _ => false

/-- **An atom by the instructions at the head**, `ss` the statements after it. -/
def atomI (e : Env) (ss : List Stmt) (st : CSt) (a : Atom) (ps : List PStmt) : Option (CSt × List PStmt) :=
  match ps with
  | .op _ o :: ps =>
    match a with
    | .const d c =>
      match o with
      | .set n (.const x y z) => ife (limbsB c x y z) (putD e ss st d n (.const x y z) ps) none
      | _ => none
    | .add d a b =>
      match o with
      | .xor x y z => ife (pair e st a b x y) (putD e ss st d z (.xor x y) ps) none
      | _ => none
    | .mul d a b =>
      match o with
      | .mul x y z =>
        ife (st.known a &. st.known b) (ife (pair e st a b x y) (putD e ss st d z (.mul x y) ps) none)
          (ife (atCell e st d z &. (st.known a |. st.known b)) (andThen ps (put2 e ss st a b x y)) none)
      | _ => none
    | .copy d s =>
      match o with
      | .mul x y z => ife (timesOne e st s x y) (putD e ss st d z (.mul x y) ps) none
      | _ => none
    | .assertEq a b =>
      match o with
      | .mul x y z => ife (isOne e st y &. pair e st a b x z) (some (st, ps)) none
      | _ => none
    | .load d p off =>
      match o with
      | .deref x o1 z =>
        match ptr e st p off with
        | some (A, o) => ife (Nat.beq x A &. Nat.beq o1 o) (putD e ss st d z (.load x o1) ps) none
        | none => none
      | _ => none
    | .rangeCheck x y t1 t2 k =>
      match o, ps with
      | .deref x1 0 d1, .op _ (.mul x2 y2 z2) :: .op _ (.deref x3 0 d3) :: ps =>
        match cellV e y, cellV e t1, cellV e t2 with
        | some Y, some T1, some T2 =>
          ife (atCell e st x x1 &. (atCell e st k z2 &. (Nat.beq d1 T1 &. (same2 x2 y2 x1 Y &. (Nat.beq x3 Y &.
              Nat.beq d3 T2))))) (andThen ps (put e ss st y Y)) none
        | _, _, _ => none
      | _, _ => none
    | .touch t p =>
      match o with
      | .deref x 0 d =>
        match cellV e t with
        | some T => ife (atCell e st p x &. Nat.beq d T) (some (st, ps)) none
        | none => none
      | _ => none
    | .assertInK a b =>
      match o with
      | .jump z x y =>
        ife (isDef e st z (.const 0 0 0) &. (atCell e st a x &. atCell e st b y)) (some (st, ps)) none
      | _ => none
    | .assertNe x inv p =>
      match cellV e p with
      | some C =>
        ife (st.known x &. st.known inv)
          (ife (setsOne C o &. hit e st C fun d => match d with
              | .mul a b => pair e st x inv a b
              | _ => false) (andThen ps (knowIf e st p isCell))
            (match o, ps with
             | .mul a b c, .op _ o :: ps =>
               ife (Nat.beq c C &. (pair e st x inv a b &. setsOne C o)) (andThen ps (put e ss st p C)) none
             | _, _ => none)) none
      | none => none
    | .keccak ins outs f =>
      match o with
      | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 g =>
        ife (sameFlags g f &. atCells e st ins [m0, m1, m2, m3, t, Nat.add t 1, Nat.add t 2, Nat.add t 3, b8,
            cap, Nat.add cap 1, Nat.add cap 2, Nat.add cap 3, x0, Nat.add x0 1, x1, Nat.add x1 1])
          (andThen ps (putRun e ss outs out st)) none
      | _ => none
    | _ => none
  | _ => none

/-- `a` and `b` are in one cell. -/
def sameCell (e : Env) (st : CSt) (a b : V) : Bool :=
  match cellV e b with
  | some B => st.known b &. atCell e st a B
  | none =>
    match cellV e a with
    | some A => st.known a &. atCell e st b A
    | none => false

/-- The place of `p` is the address of the frame's cell `c`: the frame's own pointer shifted by it, or that made a
product. -/
def isAddr (e : Env) (st : CSt) (p : V) (c : Nat) : Bool :=
  pl e.P p false fun _ y => ife (isCell y) (mat e st (isSelfFp e st) c matFuel y 1)
    (isSelfFp e st (base y) &. Nat.beq (shift y) c)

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

/-- **An atom without an instruction of its own**: its cells hold what it computes, or a hint fills them. -/
def atomD (e : Env) (ss : List Stmt) (st : CSt) : Atom → Option CSt
  | .const d c => match limbsOf c with
    | (x, y, z) => knowIf e st d fun n => isCell n &. isDef e st n (.const x y z)
  | .add d a b => knowIf e st d fun n => isCell n &. hit e st n fun x => match x with
    | .xor x y => pair e st a b x y
    | _ => false
  | .mul d a b => knowIf e st d fun n => hit e st (base n) fun x => match x with
    | .mul x y => prodIs e st a b x y (shift n)
    | _ => false
  | .copy d s => knowIf e st d fun n => isCell n &. (atCell e st s n |. hit e st n fun x => match x with
    | .mul x y => timesOne e st s x y
    | _ => false)
  | .assertEq a b => ife (sameCell e st a b) (some st) none
  | .load d p off => match ptr e st p off with
    | some (A, o) => knowIf e st d fun n => isCell n &. isDef e st n (.load A o)
    | none => none
  | .hint h => ife (allKnown st (hintIn h)) (putOwn e ss (hintOut h) st) none
  | .frameAddr p run =>
    match run with
    | r :: _ =>
      match cellV e r, putOwn e ss run st with
      | some c, some st => ife (isAddr e st p c) (knowIf e st p fun _ => true) none
      | _, _ => none
    | [] => none
  | _ => none

/-! ## The instructions that define a cell from cells already written -/

/-- The new cell `c` is written, computed as `d`. -/
def defC (e : Env) (st : CSt) (c : Nat) (d : Def) : Option CSt := ife (fr e st c) (some ((st.wr c).df e c d true)) none

/-- The state after an instruction that needs no core statement. -/
def drainOp (e : Env) (st : CSt) : LOp → Option CSt
  | .set c (.const x y z) => defC e st c (.const x y z)
  | .xor a b c => ife (bit st.L a &. bit st.L b) (defC e st c (.xor a b)) none
  | .mul a b c => ife (bit st.L a &. bit st.L b) (defC e st c (.mul a b)) none
  | _ => none

def drain (e : Env) : List PStmt → CSt → CSt × List PStmt
  | [], st => (st, [])
  | s :: ps, st =>
    match s with
    | .op _ o =>
      match drainOp e st o with
      | some st => drain e ps st
      | none => (st, s :: ps)
    | _ => (st, s :: ps)

/-- The placed statements write jump table slots past the frame, from some slot on. -/
def tabRun (e : Env) (ps : List PStmt) : Bool :=
  match ps with
  | .op _ (.set c _) :: _ => Nat.ble e.size c &. setsB c ps ((e.tabs.drop (Nat.sub c e.size)).take ps.length)
  | _ => false

/-! ## Calls -/

/-- The new cells `cs` are written. -/
def news (e : Env) : List Nat → CSt → Option CSt
  | [], st => some st
  | c :: cs, st => ife (fr e st c) (news e cs (st.wr c)) none

/-- The new cells of a call site: the callee's frame pointer and entry and, of a call that returns here, the return
address, with the frame's own pointer in the cell `sfp`. A tail call's return target is the frame's own: its header's
cells. -/
def siteN (e : Env) (st : CSt) (s : CallSite) : Option CSt :=
  ife s.tail (ife (Nat.beq s.sfp 1 &. Nat.beq s.back 0) (news e [s.nfp, s.entry] st) none)
    (ife (isSelfFp e st s.sfp) (news e [s.nfp, s.entry, s.back] st) none)

/-- `callIf c f args` at a call site: its new cells, the condition's and the arguments' cells, no return cell. -/
def siteC (e : Env) (st : CSt) (c : V) (f : FnId) (args : List V) (s : CallSite) : Option CSt :=
  ife (Nat.beq s.callee f &. (isNil s.rets &. (atCell e st c s.oc &. atCells e st args s.args))) (siteN e st s) none

/-- The `return []` after a closing call. -/
def endC (e : Env) (st : CSt) (ps : List PStmt) : Option Res :=
  match drain e ps st with
  | (st, .ret _ one :: _) => ife (bnot (Nat.beq e.id 1) &. isOne e st one) (some .ret) none
  | _ => none

/-- `x` is one of the constant parameters. -/
def constIn (x : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | y :: ys => (Nat.beq x.1 y.1 &. (Nat.beq x.2.1 y.2.1 &. (Nat.beq x.2.2.1 y.2.2.1 &. Nat.beq x.2.2.2 y.2.2.2))) |.
      constIn x ys

/-- The limbs a closing call writes are of constant parameters. -/
def constsIn (kcs : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | x :: xs => constIn x kcs &. constsIn kcs xs

/-- The call into the next frame, whose pointer is in the cell `n`. -/
def nextC (c : V) (f : FnId) (args : List V) (e : Env) (st : CSt) (n : Nat) : List PStmt → Option Res
  | .loopNext _ g nfp entry oc one las cs :: ps =>
    ife (Nat.beq g f &. (Nat.beq nfp n &. (fr e st entry &. (isOne e st one &. (atCell e st c oc &.
      (atCells e st args las &. constsIn e.kcs cs)))))) (endC e (st.wr entry) ps) none
  | _ => none

/-- The block `[callIf c f args, return []]`: a tail call, or the frame's size, the next frame's pointer and the call
into it. -/
def closingC (c : V) (f : FnId) (args : List V) (e : Env) (st : CSt) : List PStmt → Option Res
  | .call _ s :: ps =>
    ife s.tail (match siteC e st c f args s with
      | some st => endC e st ps
      | none => none) none
  | .op _ (.set k .frameSize) :: .op _ (.mul a b n) :: ps =>
    ife (Nat.beq f e.id &. (e.reg &. (fr e st k &. (fr e (st.wr k) n &.
        ((isSelfFp e st a &. Nat.beq b k) |. (isSelfFp e st b &. Nat.beq a k))))))
      (match drain e ps ((st.wr k).wr n) with
       | (st, ps) => nextC c f args e st n ps) none
  | _ => none

/-- `closingC` where the block ends by one. -/
def closeS (e : Env) (s : Stmt) (ss : List Stmt) (st : CSt) (ps : List PStmt) : Option Res :=
  match s, ss with
  | .callIf c f args, [.ret []] => closingC c f args e st ps
  | _, _ => none

/-- The core callees are the placed ones and the shared table's, none the function itself. -/
def calleesOk (id : Nat) : List FnId → List FnId → List FnId → Bool
  | [], [], [] => true
  | f :: fs, c :: cs, t :: ts => Nat.beq c f &. (Nat.beq t f &. (bnot (Nat.beq f id) &. calleesOk id fs cs ts))
  | _, _, _ => false

/-- The shared jump table whose first slot is `first`. -/
def tableAt (first : Nat) : List (List FnId × Nat) → Option (List FnId)
  | [] => none
  | (ts, n) :: l => ife (Nat.beq n first) (some ts) (tableAt first l)

/-- The state of a fall. -/
def fallAt (ps : List PStmt) : Option CSt → Option Res
  | some st => some (.fall st ps)
  | none => none

/-- A fused `match` of calls: the selector and the arguments known, the frame's own pointer in the cell `sfp`, the shared
frame's pointer, the return address and the entry new, the table one of `e.shared`. -/
def ckDisp (x : V) (fs : List FnId) (args rets : List V) (e : Env) (ss : List Stmt) (st : CSt) (ps : List PStmt) :
    Option Res :=
  match ps with
  | .dispatch _ cs nfp back lx entry one sfp first las lrs :: ps =>
    match tableAt first e.shared with
    | some ts =>
      ife (calleesOk e.id fs cs ts &. (atCell e st x lx &. (isOne e st one &. (isSelfFp e st sfp &.
          atCells e st args las))))
        (match news e [nfp, back, entry] st with
         | some st => fallAt ps (puts e ss rets lrs st)
         | none => none) none
    | none => none
  | _ => none

/-! ## Runs of arms -/

/-- How an arm or a branch leaves: falling into the join, by the jump to it, by the jump through the table `nf` of the
next stage, at the selector `x`, or by the entry `ed` of the branch's end. -/
inductive Leave where
  | fall
  | join (join one sfp : Nat)
  | next (x : V) (nf one sfp : Nat)
  | exit (ed : Nat)

/-- What a run of arms leaves: a return on every path, or the cells written on some path (`W`), those written on every
path that falls through (`L`), and the values known on every such path (`K`). -/
inductive Sm where
  | ret
  | fall (W L K : Nat)

/-- Two runs of arms of one stage. -/
def Sm.join : Sm → Sm → Sm
  | .ret, b => b
  | .fall W L K, .ret => .fall W L K
  | .fall W L K, .fall W1 L1 K1 => natSeqK (un W W1) fun W => natSeqK (it L L1) fun L =>
      natSeqK (it K K1) fun K => .fall W L K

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
    | .exit ed => match ps with
      | [] => ife (fr e st ed) (some (st.wr ed).sm) none
      | _ => none
    | .join jn one sfp => match ps with
      | [.op [] (.jump o d s)] => ife (Nat.beq o one &. (Nat.beq d jn &. Nat.beq s sfp)) (some st.sm) none
      | _ => none
    | .next x nf one sfp => match ps with
      | [.op [] (.slot lx n c), .op [] (.jump o d s)] =>
        ife (Nat.beq n nf &. (Nat.beq o one &. (Nat.beq d c &. (Nat.beq s sfp &. (atCell e st x lx &. fr e st c)))))
          (some (st.wr c).sm) none
      | _ => none

/-- The walk goes on after a run of arms, its facts on cells those of the state `s` before it. -/
def Sm.go (s : CSt) (k : CSt → Option Res) : Option Sm → Option Res
  | some (.fall W L K) => natSeqK W fun W => natSeqK L fun L => natSeqK K fun K => k ⟨W, L, K, s.F, s.D⟩
  | some .ret => some .ret
  | none => none

/-- An open chain, one that spans several core `match_`es, one stage each, between two of its stages: its cells, the
tables and the arms of the stages left, entered by the jump through the table of the first. -/
structure Och where
  join : Nat
  one : Nat
  sfp : Nat
  firsts : List Nat
  stages : List (List (List PStmt))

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

/-- The state in the arms of a chain's first stage, at the selector `x`. -/
def headC (e : Env) (x : V) (st : CSt) (join lx entry one sfp : Nat) : Option CSt :=
  ife (atCell e st x lx &. (isOne e st one &. isSelfFp e st sfp)) (news e [join, entry] st) none

/-- `as` is no longer than `bs`. -/
def leLen {α β : Type} : List α → List β → Bool
  | [], _ => true
  | _ :: as, bs => match bs with
    | [] => false
    | _ :: bs => leLen as bs

/-- The head of a chain, `ss` after its statement: the chain it opens, the state in its first stage's arms, the placed
statements after it. -/
def openAt (e : Env) (s : Stmt) (ss : List Stmt) (st : CSt) (ps : List PStmt) : Option (Och × CSt × List PStmt) :=
  match s with
  | .match_ x _ =>
    match ps with
    | .chain _ join lx entry one sfp firsts (b :: Sg) :: ps =>
      match ife (leLen Sg ss) (headC e x st join lx entry one sfp) none with
      | some st => some (⟨join, one, sfp, firsts, b :: Sg⟩, st, ps)
      | none => none
    | _ => none
  | _ => none

/-! ## The walk -/

mutual
/-- A block. -/
def ckL (e : Env) : List Stmt → CSt → List PStmt → Option Res
  | [], st, ps =>
    ife (tabRun e ps) (some (.fall st []))
      (match drain e ps st with
       | (st, ps) => some (.fall st ps))
  | .atom a :: ss, st, ps =>
    match atomI e ss st a ps with
    | some (st, ps) => ckL e ss st ps
    | none =>
      match drain e ps st with
      | (st, ps) =>
        match atomD e ss st a with
        | some st => ckL e ss st ps
        | none =>
          match atomI e ss st a ps with
          | some (st, ps) => ckL e ss st ps
          | none => none
  | s :: ss, st, ps =>
    match drain e ps st with
    | (st, ps) =>
      match closeS e s ss st ps with
      | some r => some r
      | none =>
        match openAt e s ss st ps with
        | some (o, st, ps) =>
          stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st) st (fun st => ckL e ss st ps)
            (fun o st => ckO e ss o st ps)
        | none =>
          match ckS e s ss st ps with
          | some (.fall st ps) => ckL e ss st ps
          | r => r

/-- A statement that is no atom nor `match_`, `ss` those after it, the definable instructions before it drained. -/
def ckS (e : Env) : Stmt → List Stmt → CSt → List PStmt → Option Res
  | .ite c z n, _, st, ps =>
    match ps with
    | .ite _ lc bd sfp zb he ed one nb :: ps =>
      ife (atCell e st c lc &. (fr e st bd &. (isSelfFp e st sfp &. ife he (isOne e st one) (isNil n))))
        (Sm.go st (fun st => some (.fall st ps))
          (match ckL e z (st.wr bd) zb with
           | some r =>
             match (ife he (.exit ed) .fall : Leave).out e r with
             | some m =>
               match ckL e n (st.wr bd) (ife he nb []) with
               | some r =>
                 match Leave.fall.out e r with
                 | some m1 => some (m.join m1)
                 | none => none
               | none => none
             | none => none
           | none => none)) none
    | _ => none
  | .call f args rets, ss, st, ps =>
    match ps with
    | .call _ c :: ps =>
      ife (Nat.beq c.callee f &. (bnot (Nat.beq f e.id) &. (bnot c.tail &.
          (isOne e st c.oc &. atCells e st args c.args))))
        (match siteN e st c with
         | some st => fallAt ps (puts e ss rets c.rets st)
         | none => none) none
    | _ => none
  | .ret vs, _, st, ps =>
    match ps with
    | .ret _ one :: _ =>
      ife (bnot (Nat.beq e.id 1) &. (isOne e st one &. atRun e st vs (Nat.add 3 e.nargs))) (some .ret) none
    | .halt _ one dest :: _ =>
      ife (Nat.beq e.id 1 &. (isOne e st one &. (fr e st dest &. allKnown st vs))) (some .ret) none
    | _ => none
  | .callIf c f args, _, st, ps =>
    match ps with
    | .call _ s :: ps => ife (bnot s.tail &. bnot (Nat.beq f e.id)) (fallAt ps (siteC e st c f args s)) none
    | _ => none
  | .dispatch x fs args rets, ss, st, ps => ckDisp x fs args rets e ss st ps
  | _, _, _, _ => none

/-- A block entered by the open chain `o`: its first statements are the chain's stages, `ps` is placed after the
chain. -/
def ckO (e : Env) : List Stmt → Och → CSt → List PStmt → Option Res
  | [], _, _, _ => none
  | s :: ss, o, st, ps =>
    stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st) st (fun st => ckL e ss st ps)
      (fun o st => ckO e ss o st ps)

/-- The arms of the `match_` `s`. -/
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
      match (ife (isNil bs) exl ex).out e r with
      | some m =>
        match ckRun e ex exl as bs st with
        | some m1 => some (m.join m1)
        | none => none
      | none => none
    | none => none
  | _, _, _ => none
end

/-! ## The start of the walk -/

/-- The cells of the temporaries, each in the frame. -/
def tmpSet (e : Env) : List V → Nat → Option Nat
  | [], W => some W
  | t :: ts, W =>
    match cellV e t with
    | some c => ife (Nat.ble 2 c &. Nat.blt c e.size) (natSeqK (ins W c) fun W => tmpSet e ts W) none
    | none => none

/-- The parameters in their cells; the frame's own pointer in cell `2`, but in `main`. -/
def initC (e : Env) (params : List V) (W : Nat) : Option CSt :=
  match putRun e [] params 3 ⟨W, 0, 0, 0, []⟩ with
  | some st => ife (Nat.beq e.id 1) (some st) (defC e st 2 .selfFp)
  | none => none

/-! ## Frame addresses

A pass of its own over every `frameAddr`, on the path or not: the walk stops at a return. -/

/-- The values are placed in the consecutive cells from `c` on, all in the frame. -/
def runPl (e : Env) : List V → Nat → Bool
  | [], _ => true
  | v :: vs, c =>
    match cellV e v with
    | some n => Nat.beq n c &. (Nat.blt c e.size &. runPl e vs (Nat.succ c))
    | none => false

/-- `frameAddr p run`: the run is in consecutive cells of the frame past the header; the pointer has a cell, or is a
cell of the frame shifted by the run's first. -/
def addrB (e : Env) (p : V) : List V → Bool
  | [] => false
  | r :: rs =>
    match cellV e r with
    | some b => Nat.ble 2 b &. (runPl e (r :: rs) b &. pl e.P p false fun _ y =>
        isCell y |. (Nat.beq (shift y) b &. (Nat.ble 2 (base y) &. Nat.blt (base y) e.size)))
    | none => false

mutual
def addrS (e : Env) : Stmt → Bool
  | .atom a =>
    match a with
    | .frameAddr p run => addrB e p run
    | _ => true
  | .ite _ z n => addrL e z &. addrL e n
  | .match_ _ arms => addrA e arms
  | _ => true

/-- Every frame address of a block. -/
def addrL (e : Env) : List Stmt → Bool
  | [] => true
  | s :: ss => addrS e s &. addrL e ss

def addrA (e : Env) : List (List Stmt) → Bool
  | [] => true
  | a :: as => addrL e a &. addrA e as
end

/-! ## The cells of the instructions -/

def allLt (size : Nat) : List Nat → Bool
  | [] => true
  | a :: l => Nat.blt a size &. allLt size l

def lt3 (size a b c : Nat) : Bool := Nat.blt a size &. (Nat.blt b size &. Nat.blt c size)

/-- The cells of an instruction but a `SET` are below `size`. -/
def opB (size : Nat) : LOp → Bool
  | .mulNextFrame a b _ => lt3 size a b b
  | .setNextFrame _ _ _ _ => true
  | .set _ _ => true
  | .xor a b c => lt3 size a b c
  | .mul a b c => lt3 size a b c
  | .deref a _ c => lt3 size a c c
  | .jump a b c => lt3 size a b c
  | .slot x _ d => lt3 size x d d
  | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 f =>
    lt3 size m0 m1 m2 &. (lt3 size m3 (Nat.add t 3) b8 &. (lt3 size (Nat.add cap 3) (Nat.add x0 1) (Nat.add x1 1) &.
      Nat.ble (Nat.add out (keccakOutCount f)) size))

mutual
/-- The cells of a statement's instructions but `SET`s are below `size`. -/
def stB (size : Nat) : PStmt → Bool
  | .op _ o => opB size o
  | .ite _ c bd sfp z h ed one n =>
    lt3 size c bd sfp &. (blB size z &. ife h (lt3 size ed one one &. blB size n) true)
  | .chain _ join x entry one sfp _ sg => lt3 size join x entry &. (lt3 size one sfp sfp &. sgB size sg)
  | .call _ c => lt3 size c.entry c.nfp c.oc &. (lt3 size c.sfp c.back c.back &.
      (allLt size c.args &. allLt size c.rets))
  | .loopNext _ _ nfp entry oc one args _ => lt3 size nfp entry oc &. (lt3 size one 1 1 &. allLt size args)
  | .dispatch _ _ nfp back x entry one sfp _ args rets =>
    lt3 size nfp back x &. (lt3 size entry one sfp &. (allLt size args &. allLt size rets))
  | .ret _ one => lt3 size one 1 1
  | .halt _ one dest => lt3 size one dest dest
def blB (size : Nat) : List PStmt → Bool
  | [] => true
  | s :: ss => stB size s &. blB size ss
def arB (size : Nat) : List (List PStmt) → Bool
  | [] => true
  | a :: as => blB size a &. arB size as
def sgB (size : Nat) : List (List (List PStmt)) → Bool
  | [] => true
  | s :: ss => arB size s &. sgB size ss
end

/-! ## The check -/

/-- What the check is given beside the function: the places, the table of the instructions, whether it is a registered
loop helper, the jump tables of callees, each with its first slot, constant parameters of the function, by position, as
limbs, and the jump tables' slots if it is `main`. -/
structure Given where
  P : PlaceTable
  tb : Tabs
  reg : Bool := false
  shared : List (List FnId × Nat) := []
  kcs : List (Nat × Nat × Nat × Nat) := []
  tabs : List KVal := []

def envOf (G : Given) (fn : Core.Fn) (pf : PFn) : Env :=
  ⟨G.P, G.tb, pf.frameSize, fn.id, fn.params.length, G.reg, G.shared, G.kcs, G.tabs⟩

/-- The set of the header's two cells. -/
def header : Nat := 55340232221128654848

/-- The walk returns on every path. -/
def retB : Option Res → Bool
  | some .ret => true
  | _ => false

/-- **The check of a placed function.** -/
def checkC (G : Given) (fn : Core.Fn) (pf : PFn) : Bool :=
  let e := envOf G fn pf
  Nat.ble 2 e.size &. (blB e.size pf.body &. (addrL e fn.body &.
    match tmpSet e (Stmt.tmpsList fn.body) header with
    | some W =>
      match initC e fn.params W with
      | some st => retB (ckL e fn.body st pf.body)
      | none => false
    | none => false))

end
end LeanVM.Compiler.CheckC
