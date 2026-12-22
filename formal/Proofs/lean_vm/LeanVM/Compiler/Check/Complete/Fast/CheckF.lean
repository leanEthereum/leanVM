/-
  LeanVM.Compiler.Check.Complete.Fast.CheckF

  `checkC` in a form the kernel evaluates fast.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.Prim

/-!
# `checkC` for the kernel

`checkF` walks as `checkC` does, on the state of `Prim.lean`. Before the text of `checkC`, two passes of short cuts take
the common atoms: `stepN` one that starts with its own instruction, `stepD` one whose instruction was met before.
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

local infixr:35 " &. " => band
local infixr:30 " |. " => bor
local notation:max "!. " b:40 => bnot b
local syntax:lead (name := fif) "fif " term " then " term " else " term : term
local macro_rules | `(term| fif $c then $t else $e) => `(ife $c $t $e)

/-! ## The walk of `Complete/Check.lean`, on the fast state -/

/-- The cells `x`, `y` hold `a`, `b`, in some order. -/
noncomputable def pair (e : FEnv) (st : FSt) (a b : V) (x y : Nat) : Bool :=
  (atCell e st a x &. atCell e st b y) |. (atCell e st a y &. atCell e st b x)

/-- `a · b` is the product of the cells `x`, `y` times `g^s`. -/
noncomputable def prodIs (e : FEnv) (st : FSt) (a b : V) (x y s : Nat) : Bool :=
  sumIs (offs e st a x) (offs e st b y) s |. sumIs (offs e st a y) (offs e st b x) s


/-- A pointer known, as the cell and the offset an instruction loads through. -/
noncomputable def ptr (e : FEnv) (st : FSt) (p : V) (off : Nat) : Option (Nat × Nat) :=
  fif st.known p then
    match e.P.places p with
    | some (.cell n) => some (n, off)
    | some (.shifted n s) => some (n, s + off)
    | none => none
  else none

/-- `a` and `b` are in one cell. -/
noncomputable def sameCell (e : FEnv) (st : FSt) (a b : V) : Bool :=
  match cellV e b with
  | some B => st.known b &. atCell e st a B
  | none =>
    match cellV e a with
    | some A => st.known a &. atCell e st b A
    | none => false

/-- The cell of `d` holds the load of the cell `p` past `off`. -/
noncomputable def loadedAt (e : FEnv) (st : FSt) (d : V) (p off : Nat) : Bool :=
  match cellV e d with
  | some C => loaded st C p off
  | none => false

/-- The place of `p` is the address of the frame's cell `base`: the frame's own pointer shifted by it, or that made a
product. -/
noncomputable def isAddr (e : FEnv) (st : FSt) (p : V) (base : Nat) : Bool :=
  match e.P.places p with
  | some (.shifted n s) => isFp e st n &. Nat.beq s base
  | some (.cell x) => mat st (isFp e st) base matFuel x 1
  | none => false


/-- `v` gets its cell, no path having written it. -/
noncomputable def defV (e : FEnv) (st : FSt) (v : V) : Option FSt :=
  match cellV e v with
  | some c => fif canon v &. fr e st c then some ((st.wr c).know v) else none
  | none => none

/-- `v` is known or gets its cell. -/
noncomputable def needV (e : FEnv) (st : FSt) (v : V) : Option FSt :=
  fif (kc e st v).isSome then some st else defV e st v

noncomputable def needVs (e : FEnv) : List V → FSt → Option FSt
  | [], st => some st
  | v :: vs, st =>
    match needV e st v with
    | some st1 => needVs e vs st1
    | none => none

noncomputable def allKnown (st : FSt) : List V → Bool
  | [] => true
  | v :: vs => st.known v &. allKnown st vs

/-- The value `d` in the cell `c`, whose definition is a relation the core statement gives: known from then on. If not
known by its definition it must already be known, and the head instruction (`hd`) assert the relation. -/
noncomputable def byDef (e : FEnv) (st : FSt) (ps : List PStmt) (d : V) (hit : Nat → Def → Bool)
    (hd : Nat → LOp → Bool) : Option (FSt × List PStmt) :=
  match cellV e d with
  | none => none
  | some c =>
    fif canon d &. hitAt st c (hit c) then some (st.know d, ps)
    else fif st.known d then
      match ps with
      | .op _ o :: ps1 => fif hd c o then some (st, ps1) else none
      | _ => none
    else none

/-- `d = a · b` with the factor `b` not known: the instruction gives it its word. -/
noncomputable def divA (e : FEnv) (st : FSt) (ps : List PStmt) (d a b : V) : Option (FSt × List PStmt) :=
  match cellV e b, ps with
  | some B, .op _ (.mul x y z) :: ps1 =>
    fif atCell e st d z &. (((atCell e st a x &. Nat.beq y B) |. (atCell e st a y &. Nat.beq x B)) &.
        (canon b &. fr e st B)) then some ((st.wr B).know b, ps1) else none
  | _, _ => none


/-- The values are known at these cells. -/
noncomputable def atCells (e : FEnv) (st : FSt) : List V → List Nat → Bool
  | [], [] => true
  | v :: vs, c :: cs =>
    atCell e st v c &. atCells e st vs cs
  | _, _ => false

/-- `assert_in_k`: a `JUMP` on a cell holding `0`, its operands the two values' cells. -/
noncomputable def ckAssertInK (a b : V) (e : FEnv) (st : FSt) (ps : List PStmt) : Option (FSt × List PStmt) :=
  match ps with
  | .op _ (.jump z x y) :: ps1 =>
    fif isConst st z 0 0 0 &. (atCell e st a x &. atCell e st b y) then some (st, ps1) else none
  | _ => none


/-- `assert a != b`: `p = x · inv`, drained if it is what defines the cell of `p`, then `p = 1`. The cell of `p` holds
its word if `p` is known, or by its definition, the product or the constant `1`. -/
noncomputable def ckAssertNe (x inv p : V) (e : FEnv) (st : FSt) (ps : List PStmt) : Option (FSt × List PStmt) :=
  match cellV e p with
  | some C =>
    fif canon p &. (st.known x &. (st.known inv &. (st.known p |. hitAt st C (fun d => match d with
        | .mul a b => pair e st x inv a b
        | .const a b c => Nat.beq a 1 &. (Nat.beq b 0 &. Nat.beq c 0)
        | _ => false)))) then
      match ps with
      | .op _ (.mul a b c) :: .op _ o :: ps1 =>
        fif Nat.beq c C &. (pair e st x inv a b &. setsOne C o) then some (st.know p, ps1) else none
      | .op _ o :: ps1 => fif setsOne C o then some (st.know p, ps1) else none
      | _ => none
    else none
  | none => none


/-- The values have the consecutive cells from `c` on, all in the frame: the cells of those not in the set `K`, and
those values, as sets. -/
noncomputable def outRun (e : FEnv) (K : Nat) : List V → Nat → Option (Nat × Nat)
  | [], c => fif Nat.ble c e.size then some (0, 0) else none
  | v :: vs, c =>
    match cellV e v with
    | some n =>
      fif Nat.beq n c &. canon v then
        match outRun e K vs (Nat.succ c) with
        | some (M, N) =>
          fif bit K v.idx then some (M, N) else some (ins M c, ins N v.idx)
        | none => none
      else none
    | none => none

/-- The cells `M` are written, the values `N` known. -/
noncomputable def FSt.run (st : FSt) (M N : Nat) : FSt := st.runs M N

/-- `KECCAK`: it reads the cells of the seventeen known values `ins` and writes the run of the values `outs`, each
new, its cell written by no path, or known. -/
noncomputable def ckKeccak (ins outs : List V) (f : KeccakFlags) (e : FEnv) (st : FSt) (ps : List PStmt) :
    Option (FSt × List PStmt) :=
  match ps with
  | .op _ (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 g) :: ps1 =>
    fif sameFlags g f &. atCells e st ins [m0, m1, m2, m3, t, Nat.add t 1, Nat.add t 2, Nat.add t 3, b8,
        cap, Nat.add cap 1, Nat.add cap 2, Nat.add cap 3, x0, Nat.add x0 1, x1, Nat.add x1 1] then
      match outRun e st.K outs out with
      | some (M, N) =>
        fif dj st.W M then some (st.run M N, ps1) else none
      | none => none
    else none
  | _ => none

/-- An atom. -/
noncomputable def atomC (e : FEnv) (st : FSt) (ps : List PStmt) : Atom → Option (FSt × List PStmt)
  | .const d c =>
    byDef e st ps d (fun _ x => match x with
      | .const x y z => decide ((x, y, z) = limbsOf c)
      | _ => false)
      (fun n o => match o with
        | .set z (.const x y w) => Nat.beq z n &. decide ((x, y, w) = limbsOf c)
        | _ => false)
  | .add d a b =>
    fif st.known a &. st.known b then
      byDef e st ps d (fun _ x => match x with | .xor x y => pair e st a b x y | _ => false)
        (fun c o => match o with | .xor x y z => Nat.beq z c &. pair e st a b x y | _ => false)
    else none
  | .mul d a b =>
    fif st.known a then
      fif st.known b then
        match e.P.places d with
        | some (.shifted o s) =>
          fif canon d &. hitAt st o (fun x => match x with | .mul x y => prodIs e st a b x y s | _ => false) then
            some (st.know d, ps)
          else none
        | _ =>
          byDef e st ps d (fun _ x => match x with | .mul x y => prodIs e st a b x y 0 | _ => false)
            (fun c o => match o with | .mul x y z => Nat.beq z c &. pair e st a b x y | _ => false)
      else divA e st ps d a b
    else divA e st ps d b a
  | .copy d s =>
    match cellV e d with
    | some C =>
      fif canon d &. atCell e st s C then some (st.know d, ps)
      else fif st.known s then
        byDef e st ps d
          (fun _ x => match x with
            | .mul x y => (atCell e st s x &. isOne st y) |. (atCell e st s y &. isOne st x)
            | _ => false)
          (fun c o => match o with
            | .mul x y z => Nat.beq z c &. ((atCell e st s x &. isOne st y) |. (atCell e st s y &. isOne st x))
            | _ => false)
      else none
    | none => none
  | .assertEq a b =>
    fif sameCell e st a b then some (st, ps)
    else match ps with
      | .op _ (.mul x y z) :: ps1 => fif isOne st y &. pair e st a b x z then some (st, ps1) else none
      | _ => none
  | .load d p off =>
    match ptr e st p off with
    | some (A, o) =>
      fif canon d &. loadedAt e st d A o then some (st.know d, ps)
      else match ps with
        | .op _ (.deref x o1 z .cell) :: ps1 =>
          fif Nat.beq x A &. Nat.beq o1 o then
            fif atCell e st d z then some (st.ld z A o, ps1)
            else match cellV e d with
              | some C =>
                fif Nat.beq C z &. (canon d &. fr e st C) then some (((st.wr C).know d).ld C A o, ps1) else none
              | none => none
          else none
        | _ => none
    | none => none
  | .rangeCheck x y t1 t2 k =>
    match cellV e y, cellV e t1, cellV e t2, ps with
    | some Y, some T1, some T2,
        .op _ (.deref x1 0 d1 .cell) :: .op _ (.mul x2 y2 z2) :: .op _ (.deref x3 0 d3 .cell) :: ps1 =>
      fif atCell e st x x1 &. (atCell e st k z2 &. (Nat.beq d1 T1 &. (same2 x2 y2 x1 Y &.
          (Nat.beq x3 Y &. Nat.beq d3 T2)))) then
        match needV e st y with
        | some st1 => some (st1, ps1)
        | none => none
      else none
    | _, _, _, _ => none
  | .touch t p =>
    match cellV e t, ps with
    | some T, .op _ (.deref x 0 d .cell) :: ps1 =>
      fif atCell e st p x &. Nat.beq d T then some (st, ps1) else none
    | _, _ => none
  | .hint h =>
    fif allKnown st (hintIn h) then
      match needVs e (hintOut h) st with
      | some st1 => some (st1, ps)
      | none => none
    else none
  | .frameAddr p run =>
    match run with
    | r :: _ =>
      match cellV e r, needVs e run st with
      | some base, some st1 =>
        fif canon p &. isAddr e st p base then some (st1.know p, ps) else none
      | _, _ => none
    | [] => none
  | .assertInK a b => ckAssertInK a b e st ps
  | .assertNe x inv p => ckAssertNe x inv p e st ps
  | .keccak ins outs f => ckKeccak ins outs f e st ps


/-- **A joined value**: placed in a cell written already, whose value the block `ss` equates with it later on. It is
known before its own definition, which then asserts a relation. -/
noncomputable def joinV (e : FEnv) (st : FSt) (ss : List Stmt) (d : V) : FSt :=
  fif canon d &. !. bit st.K d.idx then
    match cellV e d with
    | some c =>
      fif bit st.L c then
        match eqP d (fun y => atCell e st y c) ss with
        | some _ => st.know d
        | none => st
      else st
    | none => st
  else st

noncomputable def joinVs (e : FEnv) (ss : List Stmt) : List V → FSt → FSt
  | [], st => st
  | d :: ds, st => joinVs e ss ds (joinV e st ss d)

noncomputable def FRes.isRet : FRes → Bool
  | .ret => true
  | .fall _ _ => false

/-- `a` with the facts on cells of `s`. -/
noncomputable def FSt.back {β : Type} (a s : FSt) (k : FSt → β) : β := k ⟨a.W, a.L, a.K, s.F, s.D, s.R, s.tb⟩

/-- After two branches from the state `s`, whose facts on cells stay: written on some path, written on every path that
falls through. A branch that returns leaves nothing. -/
noncomputable def joinR (s : FSt) (ps : List PStmt) : FRes → FRes → FRes
  | .ret, .ret => .ret
  | .ret, .fall b _ => (b.back s fun b => .fall b ps)
  | .fall a _, .ret => (a.back s fun a => .fall a ps)
  | .fall a _, .fall b _ => natSeqK (un a.W b.W) fun W => natSeqK (it a.L b.L) fun L =>
    natSeqK (it a.K b.K) fun K => .fall ⟨W, L, K, s.F, s.D, s.R, s.tb⟩ ps

/-- A branch ends its placed statements. -/
noncomputable def FRes.done : FRes → Bool
  | .ret => true
  | .fall _ [] => true
  | .fall _ _ => false

/-- An arm ends by the jump to the join, the last by falling into it. -/
noncomputable def FRes.armDone (last : Bool) (join one sfp : Nat) : FRes → Bool
  | .ret => true
  | .fall _ [] => last
  | .fall _ [.op [] (.jump o j s)] => !. last &. (Nat.beq o one &. (Nat.beq j join &. Nat.beq s sfp))
  | .fall _ _ => false

/-- A state with the cell `n` written, by a branch that falls through. -/
noncomputable def FRes.wrF (e : FEnv) (n : Nat) : FRes → Option FRes
  | .ret => some .ret
  | .fall st ps => fif fr e st n then some (.fall (st.wr n) ps) else none

/-- The values are known at the cells from `c` on. -/
noncomputable def atRun (e : FEnv) (st : FSt) : List V → Nat → Bool
  | [], _ => true
  | v :: vs, c =>
    inCell e st v c &. atRun e st vs (Nat.succ c)


/-- What every conditional call site must satisfy: its two new cells, the condition's and the arguments' cells, no
return cell; the callee's own pointer is written only for a registered loop helper. -/
noncomputable def siteC (e : FEnv) (st : FSt) (c : V) (f : FnId) (args : List V) (s : CallSite) : Bool :=
  Nat.beq s.callee f &. ((!. s.loop.isSome |. e.reg f) &. (isNil s.rets &. (fr e st s.nfp &.
    (fr e (st.wr s.nfp) s.entry &. (atCell e st c s.oc &. atCells e st args s.args)))))

/-- `callIf c f args` placed as a call that comes back, `f` another function. -/
noncomputable def callIfC (c : V) (f : FnId) (args : List V) (e : FEnv) (st : FSt) : List PStmt → Option FRes
  | .call _ s :: ps =>
    fif !. s.tail &. (!. Nat.beq f e.id &. siteC e st c f args s) then
      some (.fall ((st.wr s.nfp).wr s.entry) ps) else none
  | _ => none

/-- The `return []` after a closing call. -/
noncomputable def endC (e : FEnv) (st : FSt) (ps : List PStmt) : Option FRes :=
  match (drain e st ps).2 with
  | .ret _ one :: _ => fif !. Nat.beq e.id 1 &. isOne (drain e st ps).1 one then some .ret else none
  | _ => none


/-- The call into the next frame, whose pointer is in the cell `n`. -/
noncomputable def nextC (c : V) (f : FnId) (args : List V) (e : FEnv) (st : FSt) (n : Nat) :
    List PStmt → Option FRes
  | .loopNext _ g nfp entry oc one las cs :: ps =>
    fif Nat.beq g f &. (Nat.beq nfp n &. (fr e st entry &. (isOne st one &. (atCell e st c oc &.
        (atCells e st args las &. constsIn e.kcs cs))))) then endC e (st.wr entry) ps else none
  | _ => none

/-- The block `[callIf c f args, return []]`, its definable instructions drained: a tail call, or the frame's size, the
next frame's pointer and the call into it. -/
noncomputable def closingC (c : V) (f : FnId) (args : List V) (e : FEnv) (st : FSt) :
    List PStmt → Option FRes
  | .call _ s :: ps =>
    fif s.tail &. siteC e st c f args s then endC e ((st.wr s.nfp).wr s.entry) ps else none
  | .op _ (.set k .frameSize) :: .op _ (.mul a b n) :: ps =>
    fif Nat.beq f e.id &. (e.reg f &. (fr e st k &. (fr e (st.wr k) n &.
        ((isFp e st a &. Nat.beq b k) |. (isFp e st b &. Nat.beq a k))))) then
      nextC c f args e (drain e ((st.wr k).wr n) ps).1 n (drain e ((st.wr k).wr n) ps).2
    else none
  | _ => none

/-- `closingC` where the block ends by one. -/
noncomputable def closeS (e : FEnv) (s : Stmt) (ss : List Stmt) (st : FSt) (ps : List PStmt) : Option FRes :=
  match s, ss with
  | .callIf c f args, [.ret []] => closingC c f args e st ps
  | _, _ => none


/-- A fused `match` of calls: the selector and the arguments known, the shared frame's pointer, the join and the entry
fresh, the table one of `e.shared`. -/
noncomputable def ckDisp (x : V) (fs : List FnId) (args rets : List V) (e : FEnv) (st : FSt) (ps : List PStmt) :
    Option FRes :=
  match ps with
  | .dispatch _ cs nfp join lx entry one first las lrs :: ps1 =>
    match tableAt first e.shared with
    | some ts =>
      fif calleesOk e.id fs cs ts &. (fr e st nfp &. (fr e (st.wr nfp) join &.
          (fr e ((st.wr nfp).wr join) entry &. (atCell e st x lx &. (isOne st one &. atCells e st args las))))) then
        match needVs e rets (((st.wr nfp).wr join).wr entry) with
        | some st1 => fif atCells e st1 rets lrs then some (.fall st1 ps1) else none
        | none => none
      else none
    | none => none
  | _ => none


noncomputable def FSt.sm (st : FSt) : Sm := .fall st.W st.L st.K

/-- The end of an arm: what is left of its placed statements is how it leaves. The arm reads the next stage's selector,
so it must know it, and writes the entry's cell. -/
noncomputable def leaveOut (e : FEnv) (X : Leave) : FRes → Option Sm
  | .ret => some .ret
  | .fall st ps =>
    match X with
    | .fall => match ps with
      | [] => some st.sm
      | _ => none
    | .join jn one sfp => match ps with
      | [.op [] (.jump o d s)] =>
        fif Nat.beq o one &. (Nat.beq d jn &. Nat.beq s sfp) then some st.sm else none
      | _ => none
    | .next x nf one sfp => match ps with
      | [.op [] (.slot lx n c), .op [] (.jump o d s)] =>
        fif Nat.beq n nf &. (Nat.beq o one &. (Nat.beq d c &. (Nat.beq s sfp &. (atCell e st x lx &. fr e st c))))
        then some (st.wr c).sm else none
      | _ => none


/-- `Sm.join`. -/
noncomputable def smJoin : Sm → Sm → Sm
  | .ret, b => b
  | .fall W L K, .ret => .fall W L K
  | .fall W L K, .fall W1 L1 K1 => natSeqK (un W W1) fun W => natSeqK (it L L1) fun L =>
      natSeqK (it K K1) fun K => .fall W L K

/-- The walk goes on after a stage, its facts on cells those of the state `s` before it. -/
noncomputable def smGo (s : FSt) (k : FSt → Option FRes) : Option Sm → Option FRes
  | some (.fall W L K) => natSeqK W fun W => natSeqK L fun L => natSeqK K fun K => k ⟨W, L, K, s.F, s.D, s.R, s.tb⟩
  | some .ret => some .ret
  | none => none

/-- A stage of the open chain `o`, `run ex exLast blocks` the check of its arms, the next selector `nx`: then the block
after the chain (`kL`) or the chain left (`kO`). -/
noncomputable def stageC (o : Och) (nx : Option V) (run : Leave → Leave → List (List PStmt) → Option Sm) (s : FSt)
    (kL : FSt → Option FRes) (kO : Och → FSt → Option FRes) : Option FRes :=
  match o with
  | ⟨join, one, sfp, firsts, stages⟩ =>
    match stages with
    | [] => none
    | [blocks] => smGo s kL (run (.join join one sfp) .fall blocks)
    | blocks :: b :: Sg =>
      match firsts, nx with
      | _ :: nf :: fs, some x =>
        smGo s (kO ⟨join, one, sfp, nf :: fs, b :: Sg⟩) (run (.next x nf one sfp) (.next x nf one sfp) blocks)
      | _, _ => none

/-- The head of a chain of two stages or more, at the statement `s` with `ss` after it: the chain it opens, the state in
its first stage's arms, the placed statements after it. -/
noncomputable def openAt (e : FEnv) (s : Stmt) (ss : List Stmt) (st : FSt) (ps : List PStmt) :
    Option (Och × FSt × List PStmt) :=
  match s with
  | .match_ x _ =>
    match ps with
    | .chain _ join lx entry one sfp firsts (b :: b1 :: Sg) :: ps1 =>
      fif atCell e st x lx &. (isOne st one &. (isFp e st sfp &.
          (fr e st join &. (fr e (st.wr join) entry &. leLen (b1 :: Sg) ss)))) then
        some (⟨join, one, sfp, firsts, b :: b1 :: Sg⟩, (st.wr join).wr entry, ps1)
      else none
    | _ => none
  | _ => none


/-! ## Short cuts

What an atom does in the common cases, decided from the codes: `k` takes the state and the placed statements after it,
`z` is for the other cases. -/

section Quick
variable {β : Type} (e : FEnv) (k : FSt → List PStmt → β) (z : β)

/-- `{x, y} = {a, b}`. -/
noncomputable def eq2 (x y a b : Nat) : Bool :=
  ife (Nat.beq x a) (Nat.beq y b) (ife (Nat.beq x b) (Nat.beq y a) false)

/-- A sum or a product by its own instruction, on `x` and `y` into the new cell `c`. -/
noncomputable def binN (o : Def) (st : FSt) (d a b : V) (x y c : Nat) (ps : List PStmt) : β :=
  FSt.rec (motive := fun _ => β) (fun W L K _ _ _ _ =>
    pl e.P a z fun ia ya => pl e.P b z fun ib yb => pl e.P d z fun _ yd =>
    ife (Nat.beq yd c) (ife (eq2 ya yb x y) (ife (bit K ia) (ife (bit K ib) (ife (bit W c) z
      (ife (Nat.blt c e.size) (ife (bit L x) (ife (bit L y) (ife (Nat.blt (Nat.lor x (Nat.lor y c)) 1048576)
        (k (((st.wr c).df c o).know d) ps) z) z) z) z)) z) z) z) z) st

/-- The limbs are `x`, `y`, `w`. -/
noncomputable def eqL (l : Nat × Nat × Nat) (x y w : Nat) : Bool :=
  Prod.rec (motive := fun _ => Bool) (fun x1 l => Prod.rec (motive := fun _ => Bool) (fun y1 w1 =>
    Nat.beq x1 x &. (Nat.beq y1 y &. Nat.beq w1 w)) l) l

/-- A constant by its own instruction, into the new cell `c`, or known there already. -/
noncomputable def constN (st : FSt) (d : V) (l : Nat × Nat × Nat) (x y w c : Nat) (ps : List PStmt) : β :=
  FSt.rec (motive := fun _ => β) (fun W _ K _ _ _ _ => pl e.P d z fun i yd =>
    ife (Nat.beq yd c) (ife (Nat.blt c 1048576) (ife (bit W c) (ife (bit K i) (ife (eqL l x y w)
      (ife (isConst st c x y w) z (k st ps)) z) z) (ife (Nat.blt c e.size)
      (ife (eqL l x y w) (k (((st.wr c).df c (.const x y w)).know d) ps) z) z)) z) z) st

/-- A load by its own instruction, through the cell `x` past `o1` into the new cell `c`, or known there already. -/
noncomputable def loadN (st : FSt) (d p : V) (off x o1 c : Nat) (ps : List PStmt) : β :=
  FSt.rec (motive := fun _ => β) (fun W L K _ _ _ _ => pl e.P p z fun ip yp => pl e.P d z fun i yd =>
    ife (Nat.beq yd c) (ife (Nat.beq (base yp) x) (ife (Nat.blt c 1048576)
      (ife (bit K ip) (ife (Nat.beq o1 (ife (Nat.blt yp 1048576) off (Nat.add (shift yp) off)))
        (ife (bit K i) (ife (loaded st c x o1) z (k (st.ld c x o1) ps))
          (ife (bit W c) z (ife (bit L c) z (ife (loaded st c x o1) z
            (ife (Nat.blt c e.size) (k (((st.wr c).know d).ld c x o1) ps) z))))) z) z) z) z) z) st

/-- The values have the consecutive cells from the cell `c` on: `k` takes the cell after, `M` and `N` with the new cells
and values. -/
noncomputable def outQ (P : PlaceTable) (K : Nat) (k : Nat → Nat → Nat → β) (vs : List V) : Nat → Nat → Nat → β :=
  List.rec (motive := fun _ => Nat → Nat → Nat → β) (fun c M N => k c M N)
    (fun v _ r c M N => pl P v z fun i y => ife (Nat.beq y c) (natSeqK (Nat.succ c) fun c1 =>
      ife (bit K i) (r c1 M N)
        (natSeqK (ins M c) fun M => natSeqK (ins N i) fun N => r c1 M N)) z) vs

/-- The new values of the run `vs` from the cell `c` on get their cells. -/
noncomputable def runQ (st : FSt) (vs : List V) (c : Nat) (ps : List PStmt) : β :=
  FSt.rec (motive := fun _ => β) (fun W L K F D R tb => (outQ z e.P K (fun c1 M N =>
      ife (dj W M &. dj L M) (ife (Nat.ble c1 e.size) (ife (Nat.ble c1 1048576)
        (natSeqK (un W M) fun W => natSeqK (un L M) fun L => natSeqK (un K N) fun K =>
          k ⟨W, L, K, F, D, R, tb⟩ ps) z) z) z) vs c 0 0)) st

/-- `atCells`. -/
noncomputable def atQ (st : FSt) (vs : List V) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun cs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) cs)
    (fun v _ r cs => List.rec (motive := fun _ => Bool) false (fun c cs _ => pl e.P v false fun i y =>
      ife (bit st.K i) (ife (Nat.beq y c) (ife (Nat.blt c 1048576) (r cs) false)
        (ife (atCell e st v c) (r cs) false)) false) cs) vs

/-- The definition is the sum of the cells `x`, `y`. -/
noncomputable def isXor (x y : Nat) (d : Def) : Bool :=
  match d with
  | .xor a b => eq2 a b x y
  | _ => false

/-- It is their product. -/
noncomputable def isMul (x y : Nat) (d : Def) : Bool :=
  match d with
  | .mul a b => eq2 a b x y
  | _ => false

/-- A sum or a product, as `hit` tells, that the cell of `d` holds. -/
noncomputable def binQ (hit : Nat → Nat → Def → Bool) (st : FSt) (ps : List PStmt) (d a b : V) : β :=
  pl e.P a z fun ia ya => pl e.P b z fun ib yb => pl e.P d z fun _ y =>
    ife (bit st.K ia) (ife (bit st.K ib) (ife (Nat.blt (Nat.lor y (Nat.lor ya yb)) 1048576)
      (ife (hitAt st y (hit ya yb)) (k (st.know d) ps) z) z) z) z

noncomputable def constQ (st : FSt) (ps : List PStmt) (d : V) (l : Nat × Nat × Nat) : β :=
  pl e.P d z fun _ y => match l with
    | (u, v, w) => ife (Nat.blt y 1048576) (ife (isConst st y u v w) (k (st.know d) ps) z) z

/-- A load the cell of `d` holds. -/
noncomputable def loadQ (st : FSt) (ps : List PStmt) (d p : V) (off : Nat) : β :=
  pl e.P p z fun ip yp => pl e.P d z fun _ y =>
    ife (bit st.K ip) (ife (Nat.blt y 1048576)
      (ife (loaded st y (base yp) (ife (Nat.blt yp 1048576) off (Nat.add (shift yp) off))) (k (st.know d) ps) z) z) z

/-- A copy of a value in its own cell, or by a product with `1`. -/
noncomputable def copyQ (st : FSt) (ps : List PStmt) (d s : V) : β :=
  pl e.P s z fun is ys => pl e.P d z fun _ y =>
    ife (bit st.K is &. (Nat.blt (Nat.lor y ys) 1048576 &.
        (Nat.beq y ys |. (bit st.F y &. natSeqK (st.at y) fun x =>
          (Nat.beq (Nat.land x 7) 0 &. natSeqK (Nat.shiftRight x 3) fun x =>
            natSeqK (Nat.land x 1048575) fun a => natSeqK (Nat.shiftRight x 20) fun b =>
            (Nat.beq a ys &. isOne st b) |. (Nat.beq b ys &. isOne st a))))))
      (natSeqK (ins st.K d.idx) fun K => k ⟨st.W, st.L, K, st.F, st.D, st.R, st.tb⟩ ps) z

/-- A statement that starts with its own instruction. -/
noncomputable def stepN (s : Stmt) (st : FSt) (ps : List PStmt) : β :=
  match s with
  | .atom a =>
    match ps with
    | .op _ o :: ps1 =>
      match a with
      | .const d c => (match o with
        | .set n v => (match v with
          | .const x y w => constN e k z st d (limbsOf c) x y w n ps1
          | _ => z)
        | _ => z)
      | .add d a b => (match o with | .xor x y c => binN e k z (.xor x y) st d a b x y c ps1 | _ => z)
      | .mul d a b => (match o with | .mul x y c => binN e k z (.mul x y) st d a b x y c ps1 | _ => z)
      | .load d p off => (match o with
        | .deref x o1 c m => (match m with | .cell => loadN e k z st d p off x o1 c ps1 | _ => z)
        | _ => z)
      | .keccak is os f => (match o with
        | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 g =>
          ife (sameFlags g f) (ife (atQ e st is [m0, m1, m2, m3, t, Nat.add t 1, Nat.add t 2, Nat.add t 3, b8,
              cap, Nat.add cap 1, Nat.add cap 2, Nat.add cap 3, x0, Nat.add x0 1, x1, Nat.add x1 1])
            (runQ e k z st os out ps1) z) z
        | _ => z)
      | _ => z
    | _ => z
  | _ => z

/-- An atom, the definable instructions before it drained. -/
noncomputable def stepD (s : Stmt) (st : FSt) (ps : List PStmt) : β :=
  match s with
  | .atom a =>
    match a with
    | .const d c => constQ e k z st ps d (limbsOf c)
    | .add d a b => binQ e k z isXor st ps d a b
    | .mul d a b => binQ e k z isMul st ps d a b
    | .copy d s => copyQ e k z st ps d s
    | .load d p off => loadQ e k z st ps d p off
    | .hint h => ife (allKnown st (hintIn h))
        (match hintOut h with
         | [] => k st ps
         | v :: vs => pl e.P v z fun _ y => runQ e k z st (v :: vs) y ps) z
    | .keccak _ _ _ => z
    | .frameAddr _ _ => z
    | a => match atomC e st ps a with
      | some (st1, ps1) => k st1 ps1
      | none => z
  | _ => z

end Quick

mutual
/-- A statement, the definable instructions before it drained. -/
noncomputable def ckS (e : FEnv) : Stmt → FSt → List PStmt → Option FRes
  | .atom a, st, ps =>
    match atomC e st ps a with
    | some (st1, ps1) => some (.fall st1 ps1)
    | none => none
  | .ite c z n, st, ps =>
    match ps with
    | .ite _ lc bd sfp zb he ed one nb :: ps1 =>
      fif atCell e st c lc &. (fr e st bd &. isFp e st sfp) then
        match ckL e z (st.wr bd) zb with
        | some rz =>
          fif rz.done then
            match he with
            | true =>
              fif isOne st one then
                match rz.wrF e ed, ckL e n (st.wr bd) nb with
                | some rz1, some rn => fif rn.done then some (joinR st ps1 rz1 rn) else none
                | _, _ => none
              else none
            | false => fif isNil n then some (joinR st ps1 rz (.fall (st.wr bd) [])) else none
          else none
        | none => none
      else none
    | _ => none
  | .match_ x arms, st, ps =>
    match ps with
    | .chain _ join lx entry one sfp [_] [blocks] :: ps1 =>
      fif atCell e st x lx &. (isOne st one &. (isFp e st sfp &.
          (fr e st join &. fr e (st.wr join) entry))) then
        ckArms e arms blocks ((st.wr join).wr entry) join one sfp ps1
      else none
    | _ => none
  | .call f args rets, st, ps =>
    match ps with
    | .call _ c :: ps1 =>
      fif Nat.beq c.callee f &. (!. Nat.beq f e.id &. (!. c.tail &. ((!. c.loop.isSome |. e.reg f) &.
          (fr e st c.nfp &. (fr e (st.wr c.nfp) c.entry &. (isOne st c.oc &. atCells e st args c.args)))))) then
        match needVs e rets ((st.wr c.nfp).wr c.entry) with
        | some st1 => fif atCells e st1 rets c.rets then some (.fall st1 ps1) else none
        | none => none
      else none
    | _ => none
  | .ret vs, st, ps =>
    match ps with
    | .ret _ one :: _ =>
      fif !. Nat.beq e.id 1 &. (isOne st one &. atRun e st vs (2 + e.nargs)) then some .ret else none
    | .halt _ one dest :: _ =>
      fif Nat.beq e.id 1 &. (isOne st one &. (fr e st dest &. allKnown st vs)) then some .ret else none
    | _ => none
  | .callIf c f args, st, ps => callIfC c f args e st ps
  | .dispatch x fs args rets, st, ps => ckDisp x fs args rets e st ps

/-- A block. -/
noncomputable def ckL (e : FEnv) : List Stmt → FSt → List PStmt → Option FRes
  | [], st, ps => drainK e (fun st ps => some (.fall st ps)) ps false st
  | s :: ss, st, ps =>
    stepN e (fun st ps => ckL e ss st ps) (drainK e (fun st ps =>
      stepD e (fun st ps => ckL e ss st ps) (
        match closeS e s ss st ps with
        | some r => some r
        | none =>
          match openAt e s ss st ps with
          | some (o, st1, ps1) =>
            stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st1) st1 (fun st2 => ckL e ss st2 ps1)
              (fun o1 st2 => ckO e ss o1 st2 ps1)
          | none =>
            match ckS e s (joinVs e ss (defsOf s) st) ps with
            | some (.fall st1 ps1) => ckL e ss st1 ps1
            | r => r) s st ps) ps false st) s st ps

/-- A block entered by the open chain `o`: its first statements are the chain's stages, `ps` is placed after the
chain. -/
noncomputable def ckO (e : FEnv) : List Stmt → Och → FSt → List PStmt → Option FRes
  | [], _, _, _ => none
  | s :: ss, o, st, ps =>
    stageC o (nextSel ss) (fun ex exl bs => ckM e s ex exl bs st) st (fun st2 => ckL e ss st2 ps)
      (fun o1 st2 => ckO e ss o1 st2 ps)

/-- The arms of the `match` `s`. -/
noncomputable def ckM (e : FEnv) : Stmt → Leave → Leave → List (List PStmt) → FSt → Option Sm
  | .match_ _ arms, ex, exl, bs, st => ckRun e ex exl arms bs st
  | _, _, _, _, _ => none

/-- A run of arms of one stage, each from the state `st` at the stage's head, all but the last leaving by `ex`, the last
by `exl`. -/
noncomputable def ckRun (e : FEnv) (ex exl : Leave) : List (List Stmt) → List (List PStmt) → FSt → Option Sm
  | [], [], _ => some .ret
  | a :: as, b :: bs, st =>
    match ckL e a st b with
    | some r =>
      match leaveOut e (fif isNil bs then exl else ex) r with
      | some m =>
        match ckRun e ex exl as bs st with
        | some m1 => some (smJoin m m1)
        | none => none
      | none => none
    | none => none
  | _, _, _ => none

/-- The arms of a `match`, each from the state at its head. -/
noncomputable def ckArms (e : FEnv) : List (List Stmt) → List (List PStmt) → FSt → Nat → Nat → Nat → List PStmt →
    Option FRes
  | [], [], _, _, _, _, _ => some .ret
  | a :: as, b :: bs, st, join, one, sfp, ps1 =>
    match ckL e a st b with
    | some r =>
      fif r.armDone (isNil bs) join one sfp then
        match ckArms e as bs st join one sfp ps1 with
        | some r1 => some (joinR st ps1 r r1)
        | none => none
      else none
    | none => none
  | _, _, _, _, _, _, _ => none
end

/-- The cells of the temporaries, each in the frame. -/
noncomputable def tmpSet (e : FEnv) : List V → Nat → Option Nat
  | [], W => some W
  | t :: ts, W =>
    match cellV e t with
    | some c => fif Nat.ble 2 c &. Nat.blt c e.size then tmpSet e ts (ins W c) else none
    | none => none

/-- The parameters in the cells from `c` on. -/
noncomputable def initP (e : FEnv) : List V → Nat → FSt → Option FSt
  | [], _, st => some st
  | v :: vs, c, st =>
    match cellV e v with
    | some n =>
      fif Nat.beq n c &. (canon v &. fr e st c) then initP e vs (Nat.succ c) ((st.wr c).know v) else none
    | none => none

/-- A registered loop helper's own pointer. -/
noncomputable def initSelf (e : FEnv) (st : FSt) : Option FSt :=
  fif e.reg e.id then
    fif fr e st (2 + e.nargs) then some ((st.wr (2 + e.nargs)).df (2 + e.nargs) .fpw) else none
  else some st


/-- The values are placed in the consecutive cells from `c` on, all in the frame. -/
noncomputable def runPl (e : FEnv) : List V → Nat → Bool
  | [], _ => true
  | v :: vs, c =>
    match cellV e v with
    | some n => Nat.beq n c &. (Nat.blt c e.size &. runPl e vs (Nat.succ c))
    | none => false

/-- `frameAddr p run`: the run is in consecutive cells of the frame past the header; the pointer has a cell, or is a
cell of the frame shifted by the run's first. -/
noncomputable def addrB (e : FEnv) (p : V) : List V → Bool
  | [] => false
  | r :: rs =>
    match cellV e r with
    | some b =>
      Nat.ble 2 b &. (runPl e (r :: rs) b &.
        match e.P.places p with
        | some (.cell _) => true
        | some (.shifted n s) => Nat.beq s b &. (Nat.ble 2 n &. Nat.blt n e.size)
        | none => false)
    | none => false

mutual
noncomputable def addrS (e : FEnv) : Stmt → Bool
  | .atom a =>
    match a with
    | .frameAddr p run => addrB e p run
    | _ => true
  | .ite _ z n => addrL e z &. addrL e n
  | .match_ _ arms => addrA e arms
  | _ => true

/-- Every frame address of a block. -/
noncomputable def addrL (e : FEnv) : List Stmt → Bool
  | [] => true
  | s :: ss => addrS e s &. addrL e ss

noncomputable def addrA (e : FEnv) : List (List Stmt) → Bool
  | [] => true
  | a :: as => addrL e a &. addrA e as
end

/-! ## The cells of the instructions -/

noncomputable def allLt (size : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => ife (Nat.blt a size) r false) l

noncomputable def lt3 (size a b c : Nat) : Bool :=
  ife (Nat.blt a size) (ife (Nat.blt b size) (Nat.blt c size) false) false

/-- The cells of an instruction are below `size`. -/
noncomputable def opB (size : Nat) : LOp → Bool
  | .mulNextFrame a b _ => lt3 size a b b
  | .setNextFrame _ _ _ _ => true
  | .set o _ => Nat.blt o size
  | .xor a b c => lt3 size a b c
  | .mul a b c => lt3 size a b c
  | .deref a _ c _ => lt3 size a c c
  | .jump a b c => lt3 size a b c
  | .slot x _ d => lt3 size x d d
  | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 f =>
    lt3 size m0 m1 m2 &. (lt3 size m3 (Nat.add t 3) b8 &. (lt3 size (Nat.add cap 3) (Nat.add x0 1) (Nat.add x1 1) &.
      Nat.ble (Nat.add out (keccakOutCount f)) size))

mutual
/-- The cells of a statement's instructions are below `size`. -/
noncomputable def stB (size : Nat) : PStmt → Bool
  | .op _ o => opB size o
  | .ite _ c bd sfp z h ed one n =>
    lt3 size c bd sfp &. (blB size z &. ife h (lt3 size ed one one &. blB size n) true)
  | .chain _ join x entry one sfp _ sg => lt3 size join x entry &. (lt3 size one sfp sfp &. sgB size sg)
  | .call _ c => lt3 size c.entry c.nfp c.oc &. (Nat.blt 1 size &. (allLt size c.args &. allLt size c.rets))
  | .loopNext _ _ nfp entry oc one args _ => lt3 size nfp entry oc &. (lt3 size one 1 1 &. allLt size args)
  | .dispatch _ _ nfp join x entry one _ args rets =>
    lt3 size nfp join x &. (lt3 size entry one 1 &. (allLt size args &. allLt size rets))
  | .ret _ one => lt3 size one 1 1
  | .halt _ one dest => lt3 size one dest dest
noncomputable def blB (size : Nat) : List PStmt → Bool
  | [] => true
  | s :: ss => ife (stB size s) (blB size ss) false
noncomputable def arB (size : Nat) : List (List PStmt) → Bool
  | [] => true
  | a :: as => ife (blB size a) (arB size as) false
noncomputable def sgB (size : Nat) : List (List (List PStmt)) → Bool
  | [] => true
  | s :: ss => ife (arB size s) (sgB size ss) false
end


/-- What the check is given beside the function: `Given` with the places a table, and the table of the instructions. -/
structure FGiven where
  P : PlaceTable
  tb : Tabs
  reg : FnId → Bool := fun _ => false
  shared : List (List FnId × Nat) := []
  kcs : List (Nat × Nat × Nat × Nat) := []

noncomputable def FGiven.slow (G : FGiven) : Given := ⟨G.P.places, G.reg, G.shared, G.kcs⟩

noncomputable def envOf (G : FGiven) (fn : Core.Fn) (pf : PFn) : FEnv :=
  ⟨G.P, pf.frameSize, fn.id, fn.params.length, G.reg, G.shared, G.kcs⟩

/-- **`checkC` on the tables' places, for the kernel.** -/
noncomputable def checkF (G : FGiven) (fn : Core.Fn) (pf : PFn) : Bool :=
  let e := envOf G fn pf
  Nat.ble 2 e.size &. (blB e.size pf.body &. (addrL e fn.body &.
    match tmpSet e (Stmt.tmpsList fn.body) 55340232221128654848 with
    | some W =>
      match initP e fn.params 2 ⟨W, 0, 0, 0, {}, {}, G.tb⟩ with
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
end LeanVM.Compiler.CheckC.Fast
