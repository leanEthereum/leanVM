/-
  LeanVM.Compiler.Hoist

  A function's `HeapBuf` reservations in the order of the core memory model: every `HeapBuf` some
  run allocates after a call has its hint moved to just before the function's first call, as the
  Rust lowering's `hoist_heap_bufs` does (`crates/zkdsl_compiler/src/lower/hoist.rs` at leanVM
  `a60d88cadb`). Only hints move.
-/

module

public import LeanVM.Compiler.Emit
public import LeanVM.Compiler.Place

/-!
# Hoisting `HeapBuf` reservations

The memory model of an honest run (`Core.Memory.Alloc`, `kidPos`) places each call instance's
frame, then its `HeapBuf`s in the order it allocates them, then its callees' subtrees. The
executors reserve with a bump pointer in execution order, so a `HeapBuf` some run allocates after
a call would land past that callee's subtree. `hoistFn` moves its hint to just before the
function's first call: before the first call's frame reservation when the call is at depth `0`,
else right after the hints queued before the statement at depth `0` that holds it (a branch, or
a chain of `match`es). No instruction changes, since a `HeapBuf` pointer is a fresh cell only its
hint writes (`hoistFn_ops`).

A `HeapBuf` that cannot move fails the function, as in the Rust lowering:

* one some run allocates after a call, in a branch, or past a `return` from the place it would
  move to: moved, it would be reserved on runs that never allocate it;
* one sized by a cell not written on every run by then (`writtenIn`), unless a `SET` at depth `0`
  before it makes the size a constant `g^k`, whose `k` then sizes it;
* one that would pass, moved, a `HeapBuf` that stays and that some run allocates before it.

**Where each instruction lies** (`CodeShape`, `shapeOf`), from the placed function, as `Emit` lays
it out: its path, the arms holding it, outermost first, each a branch (numbered in order) and an
arm; the first instruction of the statement at depth `0` holding it; the number of arms of each
branch; the `return` jumps. An arm's exit is the arm's: only the runs that took it run it. Control
flow inside a function only runs forward (a loop is a function of its own), so code order is
execution order, and two instructions in different arms of one branch never run together
(`CodeShape.runsOnTo`).

`hoistFn_late`: after the pass no `HeapBuf` reservation follows a frame reservation that some run
executes before it (`lateSites` is empty).
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- The arms holding an instruction, outermost first, each `(branch, arm)`. -/
abbrev CodePath := List (Nat × Nat)

/-- Where each instruction of a function lies. -/
structure CodeShape where
  /-- Each instruction's path. -/
  paths : Array CodePath := #[]
  /-- The first instruction of the statement at depth `0` holding each instruction. -/
  starts : Array Nat := #[]
  /-- The arms of each branch (an `if`'s two, one possibly empty). -/
  arms : Array Nat := #[]
  /-- The `return` jumps. -/
  rets : Array Nat := #[]
  /-- The first instruction of the statement at depth `0` being walked. -/
  top : Nat := 0
  deriving Inhabited

namespace CodeShape

/-- `n` more instructions on the path `p`. -/
def push (s : CodeShape) (p : CodePath) (n : Nat) : CodeShape :=
  { s with paths := s.paths ++ Array.replicate n p, starts := s.starts ++ Array.replicate n s.top }

/-- A new branch of `n` arms, and its number. -/
def branch (s : CodeShape) (n : Nat) : Nat × CodeShape := (s.arms.size, { s with arms := s.arms.push n })

/-- The path of instruction `i`. -/
def path (s : CodeShape) (i : Nat) : CodePath := s.paths.getD i []

end CodeShape

mutual
/-- The shape of a placed statement's instructions on the path `p`. -/
def shapeStmt (p : CodePath) : PStmt → CodeShape → CodeShape
  | .ite _ _ _ _ zero hasElse _ _ nonzero, s =>
      let (b, s) := (s.push p 2).branch 2
      let s := shapeBlock (p ++ [(b, 0)]) zero s
      -- The jump over the `else` block is the first block's.
      if hasElse then shapeBlock (p ++ [(b, 1)]) nonzero (s.push (p ++ [(b, 0)]) 2) else s
  | .chain _ _ _ _ _ _ _ stages, s => shapeStages p stages (s.push p 3)
  | .ret _ _, s => ({ s with rets := s.rets.push s.paths.size }).push p 1
  | .halt _ _ _, s => ({ s with rets := s.rets.push (s.paths.size + 1) }).push p 2
  | st, s => s.push p (stmtSize st)

def shapeBlock (p : CodePath) : List PStmt → CodeShape → CodeShape
  | [], s => s
  | st :: sts, s => shapeBlock p sts (shapeStmt p st s)

def shapeArms (p : CodePath) (b : Nat) : List (List PStmt) → Nat → CodeShape → CodeShape
  | [], _, s => s
  | a :: as, j, s => shapeArms p b as (j + 1) (shapeBlock (p ++ [(b, j)]) a s)

def shapeStages (p : CodePath) : List (List (List PStmt)) → CodeShape → CodeShape
  | [], s => s
  | st :: sts, s =>
      let (b, s) := s.branch st.length
      shapeStages p sts (shapeArms p b st 0 s)
end

/-- The statements at depth `0`, each recording where it starts. -/
def shapeTop : List PStmt → CodeShape → CodeShape
  | [], s => s
  | st :: sts, s => shapeTop sts (shapeStmt [] st { s with top := s.paths.size })

/-- Where each instruction of a placed function lies. -/
def shapeOf (pf : PFn) : CodeShape := shapeTop pf.body {}

/-- Whether two paths lie in two arms of one branch. -/
def pathsApart : CodePath → CodePath → Bool
  | x :: xs, y :: ys => if x == y then pathsApart xs ys else x.1 == y.1
  | _, _ => false

/-- Whether some run executes instruction `a`, then goes on to instruction `b`, from `a` on: they
are in no two arms of one branch, and no `return` that every run through `a` takes lies between
them. -/
def CodeShape.runsOnTo (s : CodeShape) (a b : Nat) : Bool :=
  !pathsApart (s.path a) (s.path b) &&
    !s.rets.any fun r => a ≤ r && r < b && (s.path r).isPrefixOf (s.path a)

/-- A reservation hint's pointer cell, and whether it reserves a callee's frame rather than a
`HeapBuf`. -/
def reservation : LHint → Option (Cell × Bool)
  | .allocFrame ptr _ | .allocLoopFrames ptr _ _ _ | .allocFrameSel ptr _ _ => some (ptr, true)
  | .resolved (.alloc ptr _) | .resolved (.allocDyn ptr _) => some (ptr, false)
  | _ => none

/-- A reservation: hint `j` of instruction `i`, its pointer cell, whether a callee's frame. -/
structure ResSite where
  i : Nat
  j : Nat
  ptr : Cell
  frame : Bool
  deriving Inhabited

/-- Whether `(i, j)` comes before `(i', j')` in code order. -/
def codeBefore (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Every reservation of hints `hs` (by instruction), in code order. -/
def sitesOf (hs : Array (List LHint)) : List ResSite :=
  hs.toList.zipIdx.flatMap fun (l, i) =>
    l.zipIdx.filterMap fun (h, j) => (reservation h).map fun (ptr, frame) => ⟨i, j, ptr, frame⟩

/-- The `HeapBuf` reservations some run reaches after a frame reservation. -/
def lateSites (s : CodeShape) (sites : List ResSite) : List ResSite :=
  let frames := sites.filter (·.frame)
  sites.filter fun x => !x.frame && frames.any fun f => codeBefore (f.i, f.j) (x.i, x.j) && s.runsOnTo f.i x.i

/-- The cells `base ..< base + n`. -/
def cellRun (base n : Nat) : List Cell := (List.range n).map (base + ·)

/-- The frame cells written once an instruction has run (the Rust lowering's `touched`): those it
writes on every run, and those it reads, which the executors require written. A `MUL` back-solves
at most one operand, so its three cells are written. A `DEREF` writes its frame cell only if its
other side is written, so only its pointer counts; a slot's destination likewise; a copy into the
next loop frame writes no cell of this one. A `JUMP`'s cells are not counted, conservatively. -/
def touched : LOp → List Cell
  | .set o _ => [o]
  | .xor a b c | .mul a b c => [a, b, c]
  | .deref o1 _ _ _ => [o1]
  | .slot x _ _ => [x]
  | .mulNextFrame a b _ => [a, b]
  | _ => []

/-- The frame cells a hint writes, of those a `HeapBuf` size may be (`hint_writes`). -/
def hintWrites : LHint → List Cell
  | .resolved (.witnessStack _ base len) | .resolved (.fieldLimbs _ base len) => cellRun base len
  | .resolved (.log2Ceil _ dst _ _) | .resolved (.inverse _ dst) => [dst]
  | .resolved (.bitDecompose _ (.stack base) n) | .resolved (.bitDecomposeExp _ (.stack base) n) =>
      cellRun base n
  | .resolved (.digitDecomposeExp _ (.stack base) _ nd _ _ _) => cellRun base nd
  | .resolved (.windowsExp _ (.stack base) skip _ _ count) => cellRun (base + skip) count
  | _ => []

/-- The arms of the branches met so far at one level: by branch, the cells each arm writes. -/
abbrev ArmWrites := List (Nat × List (Nat × List Cell))

/-- Record what arm `a` of branch `b` writes. -/
def ArmWrites.add (m : ArmWrites) (b a : Nat) (w : List Cell) : ArmWrites :=
  match m.find? (·.1 == b) with
  | some (_, as) => (b, (a, w) :: as) :: m.filter (·.1 != b)
  | none => (b, [(a, w)]) :: m

/-- The cells every arm of a branch writes, where all of its `n` arms are met. -/
def ArmWrites.every (n : Nat) (as : List (Nat × List Cell)) : List Cell :=
  if (List.range n).all fun a => as.any (·.1 == a) then
    match as with
    | [] => []
    | (_, w) :: rest => w.filter fun c => rest.all fun (_, w') => w'.contains c
  else []

/-- The end of the run of instructions from `k` below `hi` whose path holds `x` at `level`. -/
def runEnd (s : CodeShape) (level : Nat) (x : Nat × Nat) (k hi : Nat) : Nat :=
  ((List.range' k (hi - k)).find? fun e => (s.path e)[level]? != some x).getD hi

/-- The cells written on every run through the instructions `lo ..< hi`, which all lie in the arms
of the path of length `level` they share (`written_in`): what the instructions at that level
write or read (`touched`, `hintWrites`), and what every arm of a branch there does. A run that
returns inside the range never leaves it, so the writes of an arm that returns count. `fuel`
bounds the depth. -/
def writtenIn (s : CodeShape) (code : Array LInstr) : Nat → Nat → Nat → Nat → List Cell
  | 0, _, _, _ => []
  | fuel + 1, lo, hi, level => Id.run do
      let mut out : List Cell := []
      let mut arms : ArmWrites := []
      let mut k := lo
      for _ in [lo:hi] do
        if hi ≤ k then break
        match (s.path k)[level]? with
        | none =>
            let ins := code.getD k default
            out := out ++ ins.hints.flatMap hintWrites ++ touched ins.op
            k := k + 1
        | some x =>
            let e := runEnd s level x k hi
            arms := arms.add x.1 x.2 (writtenIn s code fuel k e (level + 1))
            k := e
      return arms.foldl (fun acc (b, as) => acc ++ ArmWrites.every (s.arms.getD b 0) as) out

/-- The `k` with `g^k` in `cell` by a `SET` at depth `0` before instruction `i`. -/
def constantExponent (s : CodeShape) (code : Array LInstr) (cell i : Nat) : Option Nat :=
  let set := (List.range i).findSome? fun k =>
    match (code.getD k default).op with
    | .set o (.const c0 c1) => if o == cell && (s.path k).isEmpty then some (c0, c1) else none
    | _ => none
  set.bind (smallLog loopLogLimit)

/-- The reservation `x`, sized where the cells `written` are: a runtime size must be one of them,
or a constant `g^k`, which takes its place (`sized_by`). -/
def sizedBy (s : CodeShape) (code : Array LInstr) (written : List Cell) (h : LHint) (i : Nat) :
    Option LHint :=
  match h with
  | .resolved (.allocDyn ptr size) =>
      if written.contains size then some h
      else (constantExponent s code size i).map fun k => .resolved (.alloc ptr k)
  | _ => some h

/-- Hint `j` of instruction `i`. -/
def hintAt (hs : Array (List LHint)) (i j : Nat) : LHint := (hs.getD i [])[j]?.getD default

/-- The hints `hs` with the late reservations `late` (in code order) moved to `at`, in order, as
`moved` gives them (`move_hints`). -/
def moveHints (hs : Array (List LHint)) (late : List ResSite) (moved : List LHint) (at_ : Nat × Nat) :
    Array (List LHint) :=
  let kept := hs.mapIdx fun i l =>
    (l.zipIdx.filter fun (_, j) => !late.any fun x => x.i == i && x.j == j).map (·.1)
  let l := kept.getD at_.1 []
  kept.set! at_.1 (l.take at_.2 ++ moved ++ l.drop at_.2)

/-- Move the `HeapBuf` reservations some run reaches after a call to just before the function's
first call (`hoist_heap_bufs`), `argCells` its argument cells; an error names a reservation that
cannot move. -/
def moveLate (s : CodeShape) (argCells : Nat) (code : Array LInstr) (hs : Array (List LHint)) :
    Except String (Array (List LHint)) := do
  let sites := sitesOf hs
  let late := lateSites s sites
  if late.isEmpty then return hs
  let some first := sites.find? (·.frame) | throw "a HeapBuf follows no call"
  -- The first call's reservation, or the start of the statement at depth `0` holding it, past the
  -- hints queued before it.
  let at_ : Nat × Nat :=
    if (s.path first.i).isEmpty then (first.i, first.j)
    else
      let st := s.starts.getD first.i 0
      (st, (hs.getD st []).length)
  -- A `HeapBuf` that stays between `at_` and one that moves would follow it on a run reaching both.
  for x in late do
    let stays := sites.find? fun y => !y.frame && !codeBefore (y.i, y.j) at_ && codeBefore (y.i, y.j) (x.i, x.j) &&
      !late.any (fun m => m.i == y.i && m.j == y.j) && s.runsOnTo y.i x.i
    if let some y := stays then
      throw s!"the HeapBuf in cell {x.ptr} follows the function's first call (instruction {first.i}), \
        so it is allocated before the statement holding that call, which would put it ahead of the \
        HeapBuf in cell {y.ptr}: allocate it before that statement, or move the code from it on into \
        a function of its own"
  -- The cells every run reaching `at_` has written: the arguments, then what the code before it
  -- surely writes, and the hints before it there.
  let written := writtenIn s code (s.paths.foldl (fun n p => max n p.length) 0 + 1) 0 at_.1 0 ++
    cellRun 2 argCells ++ ((hs.getD at_.1 []).take at_.2).flatMap hintWrites
  let mut moved : List LHint := []
  for x in late do
    let reached := (s.path x.i).isEmpty && !s.rets.any fun r => at_.1 ≤ r && r < x.i
    let sized := if reached then sizedBy s code written (hintAt hs x.i x.j) x.i else none
    match sized with
    | some h => moved := moved ++ [h]
    | none =>
        throw s!"the HeapBuf in cell {x.ptr} follows the function's first call (instruction \
          {first.i}): it must be allocated on every path, its size computed before that call"
  return moveHints hs late moved at_

/-- `moveLate`, then the check that the hints are one list per instruction and no `HeapBuf`
reservation is left late. -/
def hoistHints (s : CodeShape) (argCells : Nat) (code : Array LInstr) :
    Except String (Array (List LHint)) :=
  match moveLate s argCells code (code.map (·.hints)) with
  | .error e => .error e
  | .ok hs =>
      if hs.size == code.size && (lateSites s (sitesOf hs)).isEmpty then .ok hs
      else .error "a HeapBuf still follows a call"

/-- The code `code` with the hints `hs`, instruction by instruction. -/
def withHints (code : Array LInstr) (hs : Array (List LHint)) : Array LInstr :=
  code.mapIdx fun i ins => { ins with hints := hs[i]?.getD [] }

theorem withHints_hints {code : Array LInstr} {hs : Array (List LHint)} (h : hs.size = code.size) :
    (withHints code hs).map (·.hints) = hs := by
  apply Array.ext
  · simp [withHints, h]
  · intro i h1 h2
    simp [withHints, Array.getElem?_eq_getElem h2]

theorem withHints_ops (code : Array LInstr) (hs : Array (List LHint)) :
    (withHints code hs).map (·.op) = code.map (·.op) := by
  apply Array.ext
  · simp [withHints]
  · intro i h1 h2
    simp [withHints]

/-- **The pass on one function**: its code, `emitFn`'s, with the hints `hoistHints` gives; an error
names the function. -/
def hoistFn (argCells : Nat) (pf : PFn) : Except String Lowered :=
  match hoistHints (shapeOf pf) argCells (emitFn pf).1.code with
  | .error e => .error s!"in {pf.name}: {e}"
  | .ok hs => .ok { (emitFn pf).1 with code := withHints (emitFn pf).1.code hs }

/-- The pass on a program's placed functions, `sigs` their argument and return cells. -/
def hoistFns (sigs : FMap (Nat × Nat)) : List PFn → Except String (List Lowered)
  | [] => .ok []
  | pf :: pfs =>
      match hoistFn ((sigs[pf.id]?).map (·.1) |>.getD 0) pf with
      | .error e => .error e
      | .ok l =>
          match hoistFns sigs pfs with
          | .error e => .error e
          | .ok ls => .ok (l :: ls)

/-- A function's code with its hints dropped: its index and name, its operations, its frame size. -/
def opsKey (l : Lowered) : FnId × String × Array LOp × Nat := (l.id, l.name, l.code.map (·.op), l.frameSize)

/-- **Only hints move**: the code with its hints dropped is `emitFn`'s. -/
theorem hoistFn_ops {n : Nat} {pf : PFn} {l : Lowered} (h : hoistFn n pf = .ok l) :
    opsKey l = opsKey (emitFn pf).1 := by
  unfold hoistFn at h
  split at h
  · cases h
  · cases h
    simp only [opsKey, withHints_ops]

theorem hoistFns_ops {sigs : FMap (Nat × Nat)} :
    ∀ {pfs : List PFn} {fns : List Lowered}, hoistFns sigs pfs = .ok fns →
      fns.map opsKey = pfs.map fun pf => opsKey (emitFn pf).1
  | [], fns, h => by cases h; rfl
  | pf :: pfs, fns, h => by
      unfold hoistFns at h
      split at h
      · cases h
      · next l hl =>
        split at h
        · cases h
        · next ls hls =>
          cases h
          simp only [List.map_cons, hoistFn_ops hl, hoistFns_ops hls]

/-- **No `HeapBuf` is late after the pass**: no `HeapBuf` reservation follows a frame reservation
that some run executes before it. -/
theorem hoistFn_late {n : Nat} {pf : PFn} {l : Lowered} (h : hoistFn n pf = .ok l) :
    lateSites (shapeOf pf) (sitesOf (l.code.map (·.hints))) = [] := by
  unfold hoistFn at h
  split at h
  · cases h
  · next hs hh =>
    cases h
    unfold hoistHints at hh
    split at hh
    · cases hh
    · split at hh
      · next hl =>
        cases hh
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hl
        rw [withHints_hints hl.1]
        exact hl.2
      · cases hh

/-- The witness streams a hint pops. -/
def streamsOf : LHint → List String
  | .resolved (.witnessStack s _ _) | .resolved (.witnessHeap s _ _ _) => [s]
  | _ => []

/-- A witness stream's name is one word of the hints' text form (`H pc wstack NAME …`): not empty,
with no whitespace (the Rust parser's `stream_name`). -/
def streamNameOk (s : String) : Bool := !s.isEmpty && !s.any Char.isWhitespace

/-- Every witness stream a function pops has a name `streamNameOk` accepts; an error names the first
that does not. -/
def checkStreams (fns : List Lowered) : Except String Unit :=
  let bad := fns.findSome? fun f =>
    (f.code.toList.flatMap fun ins => ins.hints.flatMap streamsOf).find? (!streamNameOk ·)
      |>.map (f.name, ·)
  match bad with
  | some (f, s) => .error s!"in {f}: the witness stream name {s.quote} must be non-empty, with no whitespace"
  | none => .ok ()

end
end LeanVM.Compiler
