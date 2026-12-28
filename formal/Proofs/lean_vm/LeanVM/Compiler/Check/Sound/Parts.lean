/-
  LeanVM.Compiler.Check.Sound.Parts

  What the soundness check of a placed function reads and learns, one instruction and one block exit at a time.
-/

module

public import LeanVM.Compiler.Kernel.Prim
public import LeanVM.Compiler.Place
public import LeanVM.Parameters.MulN

/-!
# The soundness check of a placed function: its parts

The check (`Sound/Check.lean`) walks a core function and its placed function together and keeps what the instructions
passed so far on the path say of the frame's cells (`Facts`). This module has what it is made of: what an instruction
teaches (`learn`), where a value is by the places and the facts (`cellIs`, `offs`), the relations an atom asks for
(`atomMi`), whether an instruction (`miOp`) or the facts (`miPool`) give one, the end of a block (`exitOk`), a stage
of a chain (`stageOk`) and what a call asks of its cells (`callOk`).

Memory is write-once and the facts are of one fixed image, so a fact never expires on its path, and two values may
share a cell.
-/

namespace LeanVM.Compiler.CheckS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler

@[expose] public section

/-- Whether an instruction always goes on to the next one. -/
def plain (o : LOp) : Bool :=
  match o with
  | .jump .. => false
  | _ => true

def sameB (a b : Bool) : Bool := bif a then b else !b

theorem sameB_eq {a b : Bool} (h : sameB a b = true) : a = b := by cases a <;> cases b <;> first | rfl | cases h

/-- Two `KECCAK`s have the same flags. -/
def sameFlags (f g : KeccakFlags) : Bool :=
  sameB f.odd g.odd && (sameB f.outOdd g.outOdd && (sameB f.val g.val && (sameB f.state g.state &&
    (sameB f.two g.two && match f.place with
      | none => match g.place with
          | none => true
          | _ => false
      | some a => match g.place with
          | some b => Nat.beq a.val b.val
          | none => false))))

theorem sameFlags_eq {f g : KeccakFlags} (h : sameFlags f g = true) : f = g := by
  obtain ⟨⟨a, b, c, d, i, p⟩, hf⟩ := f
  obtain ⟨⟨a1, b1, c1, d1, i1, p1⟩, hg⟩ := g
  simp only [sameFlags, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hp : p = p1 := by
    cases p <;> cases p1 <;> first | rfl | cases h6 | exact congrArg some (Fin.ext (Nat.eq_of_beq_eq_true h6))
  cases sameB_eq h1; cases sameB_eq h2; cases sameB_eq h3; cases sameB_eq h4; cases sameB_eq h5; cases hp
  rfl

/-- What the first instruction that defines a cell says of it. -/
inductive Fact where
  | const (c0 c1 c2 : Nat)
  | xor (a b : Cell)
  | mul (a b : Cell)
  /-- The frame's own pointer. -/
  | self
  /-- A pointer at which memory holds the frame's own pointer. -/
  | atSelf
  /-- `g^S`, `S` the frame's size. -/
  | frame

/-- The facts of a path: by cell, and the loads by pointer cell, then offset. -/
structure Facts where
  defs : Trie Fact := .nil
  loads : Trie (Trie Cell) := .nil

/-! ## Learning -/

/-- The first fact of a cell stays. -/
def learnDef (f : Facts) (o : Cell) (x : Fact) (k : Facts → Bool) : Bool :=
  match f.defs.get o with
  | some _ => k f
  | none => (f.defs.set o x).seq fun d => k ⟨d, f.loads⟩

def learnLoad (f : Facts) (p off o : Nat) (k : Facts → Bool) : Bool :=
  match f.loads.get p with
  | none => (Trie.nil.set off o).seq fun t => (f.loads.set p t).seq fun l => k ⟨f.defs, l⟩
  | some t =>
      match t.get off with
      | some _ => k f
      | none => (t.set off o).seq fun t => (f.loads.set p t).seq fun l => k ⟨f.defs, l⟩

def isAtSelf (f : Facts) (p : Cell) : Bool :=
  match f.defs.get p with
  | some .atSelf => true
  | _ => false

/-- What an instruction teaches. -/
def learn (f : Facts) (o : LOp) (k : Facts → Bool) : Bool :=
  match o with
  | .set o v =>
      match v with
      | .const a b c => learnDef f o (.const a b c) k
      | .frameSize => learnDef f o .frame k
      | _ => k f
  | .xor a b c => learnDef f c (.xor a b) k
  | .mul a b c => learnDef f c (.mul a b) k
  | .deref p off o mode =>
      match mode with
      | .cell => bif Nat.beq off 0 && isAtSelf f p then learnDef f o .self k else learnLoad f p off o k
      | .fp => bif Nat.beq off 0 then learnDef f p .atSelf k else k f
      | .pc => k f
  | _ => k f

/-! ## Reading the facts -/

def isConst (f : Facts) (x : Cell) (c0 : Nat) : Bool :=
  match f.defs.get x with
  | some (.const a b c) => Nat.beq a c0 && (Nat.beq b 0 && Nat.beq c 0)
  | _ => false

def isOne (f : Facts) (x : Cell) : Bool := isConst f x 1

/-- The cell holds the frame's own pointer; in `main`, at frame `1`, the constant `1` is it. -/
def isSelf (f : Facts) (main : Bool) (x : Cell) : Bool :=
  match f.defs.get x with
  | some .self => true
  | some (.const a b c) => main && (Nat.beq a 1 && (Nat.beq b 0 && Nat.beq c 0))
  | _ => false

/-- The products a shifted pointer may be made through. -/
def matFuel : Nat := 64

/-- Cell `x` is a product of a cell `stop` accepts by constants which, times `acc`, multiply to `g^e`. -/
def mat (f : Facts) (stop : Cell → Bool) (e : Nat) : Nat → Cell → Nat → Bool
  | 0, _, _ => false
  | n + 1, x, acc =>
      bif stop x then Nat.blt e 1048576 && Nat.beq acc (gpowBits e)
      else match f.defs.get x with
        | some (.mul a c) =>
            match f.defs.get c with
            | some (.const c0 c1 c2) =>
                Nat.beq c1 0 && (Nat.beq c2 0 && natSeqK (mulN acc c0) fun acc => mat f stop e n a acc)
            | _ => false
        | _ => false

/-- Where the values are. -/
abbrev Places := V → Option Loc

section
variable (F : Places)

/-- The shift `e` with `v` the word of cell `x` times `g^e`, if the places and the facts give one. -/
def offs (f : Facts) (v : V) (x : Cell) : Option Nat :=
  match F v with
  | some (.cell n) => bif Nat.beq n x then some 0 else none
  | some (.shifted n e) =>
      bif Nat.beq n x then some e
      else bif mat f (Nat.beq n) e matFuel x 1 then some 0 else none
  | none => none

/-- Cell `x` holds the value `v`. -/
def cellIs (f : Facts) (v : V) (x : Cell) : Bool :=
  match offs F f v x with
  | some e => Nat.beq e 0
  | none => false

def cellsAre (f : Facts) : List V → List Cell → Bool
  | [], [] => true
  | v :: vs, c :: cs => cellIs F f v c && cellsAre f vs cs
  | _, _ => false

/-- The place of `v` is cell `x` itself. -/
def isAt (v : V) (x : Cell) : Bool :=
  match F v with
  | some (.cell n) => Nat.beq n x
  | _ => false

def areAt : List V → List Cell → Bool
  | [], [] => true
  | v :: vs, c :: cs => isAt F v c && areAt vs cs
  | _, _ => false

/-- The values are in the consecutive cells from `base`. -/
def runAt : List V → Nat → Bool
  | [], _ => true
  | v :: vs, base => isAt F v base && natSeqK (Nat.succ base) fun b => runAt vs b

end

/-! ## Atoms -/

/-- What one instruction can check of values. -/
inductive Mi where
  | set (d : V) (k : Nat × Nat × Nat)
  | add (d a b : V)
  | mul (d a b : V)
  | load (d p : V) (off : Nat)
  /-- `a = b`, by a product with a cell holding `1`. -/
  | eq (a b : V)
  | inK (a b : V)
  | frame (p : V) (run : List V)
  | kec (ins outs : List V) (flags : KeccakFlags)

/-- An atom is the conjunction of these, in the order its instructions are. -/
def atomMi : Atom → List Mi
  | .const d c => [.set d (limbsOf c)]
  | .add d a b => [.add d a b]
  | .mul d a b => [.mul d a b]
  | .copy d s => [.eq s d]
  | .load d p off => [.load d p off]
  | .assertEq a b => [.eq a b]
  | .assertNe x inv p => [.mul p x inv, .set p (1, 0, 0)]
  | .rangeCheck x y t1 t2 k => [.load t1 x 0, .mul k x y, .load t2 y 0]
  | .assertInK a b => [.inK a b]
  | .keccak ins outs flags => [.kec ins outs flags]
  | .frameAddr p run => [.frame p run]
  | .hint _ => []
  | .touch t p => [.load t p 0]

/-- `a + b = e` for shifts found. -/
def sumIs (a b : Option Nat) (e : Nat) : Bool :=
  match a with
  | some a => match b with
      | some b => Nat.beq (Nat.add a b) e
      | none => false
  | none => false

/-- The instruction a fact is of. -/
def Fact.toOp (o : Cell) : Fact → Option LOp
  | .const a b c => some (.set o (.const a b c))
  | .xor a b => some (.xor a b o)
  | .mul a b => some (.mul a b o)
  | _ => none

section
variable (F : Places)

/-- The instruction, with the facts before it, gives the relation. -/
def miOp (f : Facts) (m : Mi) (o : LOp) : Bool :=
  match m with
  | .set d k => match o with
      | .set o (.const a b c) =>
          cellIs F f d o && (Nat.beq a k.1 && (Nat.beq b k.2.1 && Nat.beq c k.2.2))
      | _ => false
  | .add d a b => match o with
      | .xor x y z => cellIs F f d z &&
          ((cellIs F f a x && cellIs F f b y) || (cellIs F f a y && cellIs F f b x))
      | _ => false
  | .mul d a b => match o with
      | .mul x y z =>
          match offs F f d z with
          | some e => sumIs (offs F f a x) (offs F f b y) e || sumIs (offs F f a y) (offs F f b x) e
          | none => false
      | _ => false
  | .load d p off => match o with
      | .deref x off' y .cell => cellIs F f d y && sumIs (offs F f p x) (some off) off'
      | _ => false
  | .eq a b => match o with
      | .mul x y z => isOne f y && (cellIs F f a x && cellIs F f b z)
      | _ => false
  | .inK a b => match o with
      | .jump z x y => isConst f z 0 && (cellIs F f a x && cellIs F f b y)
      | _ => false
  | .frame _ _ => false
  | .kec ins outs fl => match o with
      | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 fl' =>
          decide (fl' = fl) &&
          (cellsAre F f ins [m0, m1, m2, m3, t, t + 1, t + 2, t + 3, b8, cap, cap + 1, cap + 2, cap + 3,
            x0, x0 + 1, x1, x1 + 1] &&
          (Nat.beq outs.length (keccakOutCount fl) && runAt F outs out))
      | _ => false

/-- The instruction of the fact of `d`'s cell. -/
def defOp (f : Facts) (d : V) : Option LOp :=
  match F d with
  | some (.cell o) => (f.defs.get o).bind (Fact.toOp o)
  | some (.shifted o _) => (f.defs.get o).bind (Fact.toOp o)
  | none => none

/-- An instruction before this one that may give the relation. -/
def cand (f : Facts) (m : Mi) : Option LOp :=
  match m with
  | .set d _ => defOp F f d
  | .add d _ _ => defOp F f d
  | .mul d _ _ => defOp F f d
  | .load _ p off =>
      match F p with
      | some (.cell n) =>
          (f.loads.get n).bind fun t => (t.get off).bind fun o => some (.deref n off o .cell)
      | some (.shifted n e) =>
          (f.loads.get n).bind fun t => (t.get (Nat.add e off)).bind fun o =>
            some (.deref n (Nat.add e off) o .cell)
      | none => none
  | _ => none

/-- Two values of one place. -/
def sameLoc (a b : V) : Bool :=
  match F a with
  | some (.cell n) => isAt F b n
  | some (.shifted n e) => match F b with
      | some (.shifted n' e') => Nat.beq n n' && Nat.beq e e'
      | _ => false
  | none => false

variable (main : Bool)

/-- `p` is the address of the frame's cell `base`. -/
def isAddr (f : Facts) (p : V) (base : Nat) : Bool :=
  match F p with
  | some (.shifted s e) => isSelf f main s && Nat.beq e base
  | some (.cell x) => mat f (isSelf f main) base matFuel x 1
  | none => false

/-- The facts give the relation, with no instruction. -/
def miPool (f : Facts) (m : Mi) : Bool :=
  match m with
  | .eq a b => sameLoc F a b
  | .frame p run => match run with
      | [] => false
      | r :: _ => match F r with
          | some (.cell base) => runAt F run base && isAddr F main f p base
          | _ => false
  | m => match cand F f m with
      | some o => miOp F f m o
      | none => false

/-- What the walk goes on with: the placed statements left and the facts. -/
abbrev Cont := List PStmt → Facts → Bool

end

/-! ## Statements -/

/-- How a placed block ends. -/
inductive Exit where
  /-- It falls through. -/
  | last
  /-- It jumps to the join of its `match`. -/
  | join (join one sfp : Cell)
  /-- It jumps through the table `nf` of the chain's next `match`, its selector in cell `lx`. -/
  | next (lx nf one sfp : Cell)

/-- The jump of an exit, the last of the block. -/
def isExit (ex : Exit) (h : List LHint) (o : LOp) (ps : List PStmt) : Bool :=
  match h with
  | _ :: _ => false
  | [] => match ex with
    | .last => false
    | .join j one sfp => match o, ps with
        | .jump a b c, [] => Nat.beq a one && (Nat.beq b j && Nat.beq c sfp)
        | _, _ => false
    | .next lx nf one sfp => match o, ps with
        | .slot x n e, [.op [] (.jump a b c)] =>
            Nat.beq x lx && (Nat.beq n nf && (Nat.beq a one && (Nat.beq b e && Nat.beq c sfp)))
        | _, _ => false

/-- What is left of a block whose statements are all taken: instructions, then its exit. -/
def exitOk (ex : Exit) : List PStmt → Bool
  | [] => match ex with
      | .last => true
      | _ => false
  | s :: ps => match s with
      | .op h o => isExit ex h o ps || (plain o && exitOk ex ps)
      | _ => false

/-- The stages of a chain not yet taken. -/
structure Open where
  join : Cell
  one : Cell
  sfp : Cell
  firsts : List Nat
  stages : List (List (List PStmt))

/-- The next statement is a `match`: its selector. -/
def nextSel : List Stmt → Option V
  | .match_ x _ :: _ => some x
  | _ => none

/-- Nothing but `return` is left. -/
def bareRet : List Stmt → Bool
  | [.ret []] => true
  | _ => false

section
variable (ctx : Ctx) (shared : List (List FnId × Nat)) (F : Places)

def registered (g : FnId) : Bool := (ctx.loops[g]?).any (·.registered)

/-- What a call to `g` on `n` arguments for `r` words asks of its cells. -/
def callOk (g : FnId) (n r : Nat) (c : CallSite) : Bool :=
  Nat.beq c.callee g && (isCallee ctx.sigs n r g && (c.loop.isSome || !registered ctx g))

/-- The next frame's pointer: the frame's own times `g^S`. -/
def isNext (f : Facts) (x : Cell) : Bool :=
  match f.defs.get x with
  | some (.mul a b) => isSelf f ctx.isMain a && (match f.defs.get b with
      | some .frame => true
      | _ => false)
  | _ => false

/-- A stage of a chain: `ca ex exLast blocks` checks its arms, all but the last leaving by `ex`. -/
def stageOk (nx : Option V) (ca : Exit → Exit → List (List PStmt) → Bool) (k : Option Open → Bool)
    (o : Open) : Bool :=
  match o with
  | ⟨join, one, sfp, firsts, stages⟩ => match firsts, stages with
    | [_], [blocks] => ca (.join join one sfp) .last blocks && k none
    | _ :: nf :: fs, blocks :: b' :: stages => match nx with
        | some x' => match F x' with
            | some (.cell lx) => ca (.next lx nf one sfp) (.next lx nf one sfp) blocks &&
                k (some ⟨join, one, sfp, nf :: fs, b' :: stages⟩)
            | _ => false
        | none => false
    | _, _ => false

end

/-- What a function starts with: a registered loop's frame holds its own pointer past the arguments. -/
def initFacts (ctx : Ctx) : Facts :=
  bif registered ctx ctx.id then ⟨Trie.nil.set (2 + ctx.argCells) .self, .nil⟩ else {}

/-- What else the program's proof takes of a function's placement. -/
def checkHead (tf : TracedFn) (pf : Placed) : Bool :=
  Nat.beq pf.fn.id tf.core.id && (Nat.blt pf.fn.frameSize (2 ^ 64) &&
    match tf.core.body.getLast? with
    | some (.ret _) => true
    | _ => false)

end
end LeanVM.Compiler.CheckS
