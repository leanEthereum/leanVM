/-
  LeanVM.Compiler.Moded

  The back end's modedness check (`modedB`): a placed function's instructions read only frame
  cells the executor has written by then, by the executor's own rules, its loads of values not
  yet known tied to their core load events.
-/

module

public import LeanVM.Compiler.Place
public import LeanVM.Compiler.HintFor
public import LeanVM.Compiler.Hoist
public import LeanVM.Core.Memory.Moded

/-!
# The modedness check

The executor (`Prover/Execute.lean`) writes a cell once and fails on reading an unwritten one;
`ExecuteTrack.lean` reduces its completeness to a track of surely written cells along the
reference run (`TRun`). For a function's own frame the track is static: `modedB` walks the placed
body and the core body together and keeps, at each instruction, the cells it has surely written
(`MSt.S`), the heap slots `(ptr cell, offset)` it has surely written through a pointer cell
(`MSt.H`), and the cells holding `1` (`MSt.ones`), by the executor's rules:

* `SET` writes its cell; `XOR` needs both inputs and writes its output; `MUL` needs two of its
  three cells, a solve for a factor only by a nonzero other factor: the cell of `1` (a copy, an
  `assert ==`), a range check's pointer (in `K`), or a core `mul`'s own factor, which hypothesis
  (a) (`Core.Memory.Tree.Moded`) makes nonzero whenever the solved factor is not known;
* a `DEREF` needs its pointer cell; through a written slot it writes its destination, of a
  written destination it writes the slot; a `DEREF` of the core load `load d p off` it comes from
  (by the source map), its destination `d`'s cell and its pointer and offset those of `p`, `off`,
  writes its destination: either `d` is known, so its cell is written, or (a) makes the slot
  written; any other `DEREF` links two cells and writes neither (range checks, touches);
* `KECCAK` needs its seventeen read cells and writes its output run; a placed write (which merges
  its value into the output cells as the executor finds them) into a run not all written is of
  its core `keccak` atom, its output values in the run's cells (`keccakTie`), so that the values
  not known then are those the hypothesis on placed writes makes zero past the value;
* hints by `HintAt`'s inputs and outputs, a `log2Ceil` over heap bits through written slots or by
  (a) on its core hint; a call's arguments written before it, its returns after it; a `return`
  has its return cells written; at a join, the cells written on every way in.

After each core atom's instructions (a hint's: once it fires) every value it names (`atomNames`)
held in a cell has that cell written. So a value known at the core level (`Step.Named`) is in a
written cell at every instruction after it, which is what lets the soundness proof use (a).

**Alignment.** The walk goes through the core block alongside: an instruction only a core atom
justifies (a `DEREF` writing an unwritten destination, a `MUL` solving for a factor) is of the
first atom from the walk's on that matches its cells (`seek`), every atom before it done (its
values' cells written, which holds only once its instructions ran); a hint firing passes the
atoms up to the core hint it is (`fill`); a control statement or a block's end passes the rest
(`drain`). No source map is needed: the alignment is checked, not trusted, since what the
soundness proof uses of an atom (its values' cells written once it is done, its cells those of
the instruction) is what the walk checks of it.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics

@[expose] public section

/-! ## State -/

/-- **The check's state.** -/
structure MSt where
  /-- Frame cells surely written. -/
  S : NMap Unit := {}
  /-- Heap slots `(ptr cell, offset)` surely written. -/
  H : PMap Unit := {}
  /-- Frame cells holding `1`. -/
  ones : NMap Unit := {}
  /-- What `S`, `H`, `ones` gained since the branch being walked began (joins intersect them). -/
  aS : List Cell := []
  aH : List (Cell × Nat) := []
  aO : List Cell := []
  /-- The core hints placed and not fired yet, in order. -/
  hq : List Core.Hint := []
  /-- The core atom the walk is at, its names not checked yet. -/
  cur : Option Atom := none
  /-- The `HeapBuf` hints fired and not yet paired with their core atom, in order. -/
  bq : List RHint := []
  /-- A callee's frame reserved on some way so far (no `HeapBuf` hint may fire after it). -/
  res : Bool := false
  /-- The core `HeapBuf` atoms passed and not yet paired with their hint, in order. -/
  cq : List Core.Hint := []

namespace MSt

def has (st : MSt) (c : Cell) : Bool := st.S.contains c

def hasH (st : MSt) (o k : Nat) : Bool := st.H.contains (o, k)

def add (st : MSt) (c : Cell) : MSt := { st with S := st.S.insert c (), aS := c :: st.aS }

def addH (st : MSt) (o k : Nat) : MSt := { st with H := st.H.insert (o, k) (), aH := (o, k) :: st.aH }

def addOne (st : MSt) (c : Cell) : MSt := { st with ones := st.ones.insert c (), aO := c :: st.aO }

def addRun (st : MSt) (b len : Nat) : MSt := (List.range len).foldl (fun st k => st.add (b + k)) st

def addHRun (st : MSt) (o lo len : Nat) : MSt :=
  (List.range len).foldl (fun st k => st.addH o (lo + k)) st

def hasRun (st : MSt) (b len : Nat) : Bool := (List.range len).all fun k => st.has (b + k)

/-- The state for a branch: nothing gained yet. -/
def fresh (st : MSt) : MSt := { st with aS := [], aH := [], aO := [] }

end MSt

/-- `some st` when `b` holds. -/
def need (b : Bool) (st : MSt) : Option MSt := if b then some st else none

/-! ## Joins -/

/-- The state at a join of the ways `ws` (each walked from `base.fresh`): `base` with what every
way gained. -/
def joinAll (base : MSt) (ws : List MSt) : MSt :=
  match ws with
  | [] => base
  | w :: _ =>
      let sA := w.aS.filter fun c => ws.all (·.has c)
      let hA := w.aH.filter fun x => ws.all (·.hasH x.1 x.2)
      let oA := w.aO.filter fun c => ws.all (·.ones.contains c)
      { base with
        S := sA.foldl (fun m c => m.insert c ()) base.S,
        H := hA.foldl (fun m x => m.insert x ()) base.H,
        ones := oA.foldl (fun m c => m.insert c ()) base.ones,
        res := base.res || ws.any (·.res),
        aS := sA ++ base.aS, aH := hA ++ base.aH, aO := oA ++ base.aO }

/-! ## Context -/

/-- The cell of a value held in one. -/
def vcell (locs : VMap Loc) (v : V) : Option Cell :=
  match locs[v]? with
  | some (.cell n) => some n
  | _ => none

/-- What the walk reads of the function: its values' places; the cells of its loads'
destinations and of its products (`mul`, a range check's `k`), where an instruction may be one
of a core atom's (a filter before looking for the atom). -/
structure MCx where
  locs : VMap Loc
  loadCells : NMap Unit
  mulCells : NMap Unit
  /-- The hints at each instruction of the function, by position. -/
  hints : Nat → List LHint
  /-- The folded sizes: `pk s k` when the core body makes `s` the word `g^k` (`constPow`). -/
  pk : V → Nat → Bool

/-- The cells of the core atoms' load destinations and products, added to `acc`. -/
def atomCells (locs : VMap Loc) (acc : NMap Unit × NMap Unit) : Atom → NMap Unit × NMap Unit
  | .load d _ _ => match vcell locs d with
      | some c => (acc.1.insert c (), acc.2)
      | none => acc
  | .mul d _ _ => match vcell locs d with
      | some c => (acc.1, acc.2.insert c ())
      | none => acc
  | .rangeCheck _ _ _ _ k => match vcell locs k with
      | some c => (acc.1, acc.2.insert c ())
      | none => acc
  | _ => acc

mutual
/-- `atomCells` over a block. -/
def blockCells (locs : VMap Loc) : NMap Unit × NMap Unit → List Stmt → NMap Unit × NMap Unit
  | acc, [] => acc
  | acc, s :: ss => blockCells locs (stmtCells locs acc s) ss

/-- `atomCells` over a statement. -/
def stmtCells (locs : VMap Loc) (acc : NMap Unit × NMap Unit) : Stmt → NMap Unit × NMap Unit
  | .atom a => atomCells locs acc a
  | .ite _ z n => blockCells locs (blockCells locs acc z) n
  | .match_ _ arms => armsCells locs acc arms
  | _ => acc

/-- `atomCells` over arms. -/
def armsCells (locs : VMap Loc) : NMap Unit × NMap Unit → List (List Stmt) → NMap Unit × NMap Unit
  | acc, [] => acc
  | acc, a :: as => armsCells locs (blockCells locs acc a) as
end

/-- Value `v` is held in cell `c`. -/
def isCell (cx : MCx) (v : V) (c : Cell) : Bool := vcell cx.locs v == some c

/-- Every value of `vs` held in a cell has it written. -/
def namesIn (cx : MCx) (st : MSt) (vs : List V) : Bool :=
  vs.all fun v => match vcell cx.locs v with
    | some c => st.has c
    | none => true

/-! ## Hints -/

/-- A hint's run of `len` cells from position `pos` of its destination, written. -/
def destIn (st : MSt) (d : BitsDest) (pos len : Nat) : Option MSt :=
  match d with
  | .stack base => some (st.addRun (base + pos) len)
  | .heap ptr => if st.has ptr then some (st.addHRun ptr pos len) else none

/-- The first core hint firing (`fired`) is a `log2Ceil` reading the `nbits` heap bits through
`ptr` (so the steps before it are all on the executor's track when it fires). -/
def bitsFired (cx : MCx) (fired : List Core.Hint) (ptr nbits : Nat) : Bool :=
  match fired with
  | .log2Ceil (.heap p off _) nb _ _ :: _ => off == 0 && nb == nbits && isCell cx p ptr
  | _ => false

/-- The `nbits` heap bits a `log2Ceil` reads through `ptr`: written slots, or (a) on the core
hint `fired` holds of the same pointer, every `HeapBuf` atom passed having its hint fired (so
every value named before is in a written cell). -/
def bitsOk (cx : MCx) (st : MSt) (fired : List Core.Hint) (ptr nbits : Nat) : Bool :=
  (List.range nbits).all (fun j => st.hasH ptr j) ||
    (decide (st.cq.length ≤ st.bq.length) && bitsFired cx fired ptr nbits)

/-- **What a resolved hint needs and writes**, the core hints firing with it `fired`. -/
def rhintIn (cx : MCx) (fired : List Core.Hint) (st : MSt) : RHint → Option MSt
  | .frameAddress _ => some st
  | .allocFrames ptr _ bound _ _ => need (st.has bound) (st.add ptr)
  | .alloc ptr _ => some (st.add ptr)
  | .allocDyn ptr size => need (st.has size) (st.add ptr)
  | .allocSel ptr sel _ => need (st.has sel) (st.add ptr)
  | .witnessStack _ base len => some (st.addRun base len)
  | .witnessHeap _ ptr lo len => need (st.has ptr) (st.addHRun ptr lo len)
  | .log2Ceil bits dst nbits _ =>
      need (match bits with
        | .stack base => st.hasRun base nbits
        | .heap ptr => st.has ptr && bitsOk cx st fired ptr nbits) (st.add dst)
  | .bitDecompose value bits nbits => if st.has value then destIn st bits 0 nbits else none
  | .bitDecomposeExp value bits nbits => if st.has value then destIn st bits 0 nbits else none
  | .digitDecomposeExp value dst _ ndigits _ _ startCell =>
      if st.has value && startCell.all st.has then destIn st dst 0 ndigits else none
  | .windowsExp value dest skip _ _ count => if st.has value then destIn st dest skip count else none
  | .fieldLimbs value base len => need (st.has value) (st.addRun base len)
  | .inverse value dst => need (st.has value) (st.add dst)
  | .cellAddress ptr _ => some (st.add ptr)

/-- What a hint before layout needs and writes. -/
def lhintIn (cx : MCx) (fired : List Core.Hint) (st : MSt) : LHint → Option MSt
  | .nextFrameAddress => some st
  | .allocLoopFrames ptr _ count _ =>
      match count with
      | .constant _ => some ({ st with res := true }.add ptr)
      | .bound cell _ => need (st.has cell) ({ st with res := true }.add ptr)
  | .allocFrame ptr _ => some ({ st with res := true }.add ptr)
  | .allocFrameSel ptr sel _ => need (st.has sel) ({ st with res := true }.add ptr)
  | .resolved h => rhintIn cx fired st h

/-- A hint a core hint atom placed (`placeHint`) but a `HeapBuf`'s: resolved, no frame
pointer's cell, no reservation. -/
def isCoreHint : LHint → Bool
  | .resolved (.cellAddress ..) => false
  | .resolved (.alloc ..) => false
  | .resolved (.allocDyn ..) => false
  | .resolved _ => true
  | _ => false

/-- A `HeapBuf`'s hint: a resolved `alloc` or `allocDyn`. -/
def bufHint? : LHint → Option RHint
  | .resolved h@(.alloc ..) => some h
  | .resolved h@(.allocDyn ..) => some h
  | _ => none

/-- **The core block makes `v` the word `g^k` before anything names it**: a top-level
`const v (g^k)` comes before every statement naming `v`. Every path naming `v` then has `v` hold
`g^k`, so a dynamic `HeapBuf` size `v` the hoisting pass folded into the constant `k` is that size
(`MCx.pk`). -/
def constPow : List Stmt → V → Nat → Bool
  | [], _, _ => false
  | s :: ss, v, k =>
      (match s with
        | .atom (.const d e) => d == v && e == gpowE k
        | _ => false) ||
      (!(Stmt.uses s).contains v && constPow ss v k)

/-- Pair the `HeapBuf` hints fired with the core `HeapBuf` atoms passed, first with first, each
pair placed as its core hint (`bufForB`, a folded constant size as `pk` says); what is left of
either. -/
def pairQ (locs : VMap Loc) (pk : V → Nat → Bool) :
    List RHint → List Core.Hint → Option (List RHint × List Core.Hint)
  | rh :: bq, ch :: cq => if bufForB locs pk ch rh then pairQ locs pk bq cq else none
  | bq, cq => some (bq, cq)

/-- The state with its `HeapBuf` queues paired. -/
def pairBufs (cx : MCx) (st : MSt) : Option MSt :=
  (pairQ cx.locs cx.pk st.bq st.cq).map fun q => { st with bq := q.1, cq := q.2 }

/-- The core hints firing with the hints `hs` are those they place: each core hint among `hs`,
in order, is the next of `fired` placed (`hintForB`). -/
def firedOk (cx : MCx) (hs : List LHint) (fired : List Core.Hint) : Bool :=
  ((hs.filter isCoreHint).zip fired).all fun q => match q.1 with
    | .resolved rh => hintForB cx.locs q.2 rh
    | _ => false

/-- The state after the hints `hs` fired from `st` and ran to `st1`: the core hints they fire off
the queue, their `HeapBuf` hints queued. -/
def firedSt (st st1 : MSt) (hs : List LHint) : MSt :=
  { st1 with hq := st.hq.drop (hs.countP isCoreHint), bq := st1.bq ++ hs.filterMap bufHint? }

/-- **Hints fire**: the core hints firing are the first of the queue, as many as the core
hints among `hs`; after them, every value those name held in a cell has it written. No
`HeapBuf` hint fires once a callee's frame is reserved. -/
def fire (cx : MCx) (st : MSt) (hs : List LHint) : Option MSt :=
  if st.res && !(hs.filterMap bufHint?).isEmpty then none else
  let k := hs.countP isCoreHint
  let fired := st.hq.take k
  match hs.foldlM (lhintIn cx fired) st with
  | some st1 =>
      if fired.length == k && fired.all (fun h => namesIn cx st1 (hintUses h)) &&
          firedOk cx hs fired then
        pairBufs cx (firedSt st st1 hs)
      else none
  | none => none

/-- A hint an instruction outside a call may carry: no callee frame's reservation. -/
def opHint : LHint → Bool
  | .allocLoopFrames .. => false
  | .allocFrame .. => false
  | .allocFrameSel .. => false
  | _ => true

/-- Where a `cellAddress` hint may sit: only on the frame pointer's `DEREF` that `selfFp` emits
through its pointer cell, the hint's cell the next one; none at a control statement's head
(`none`). -/
def caOn : Option LOp → LHint → Bool
  | some (.deref p off d .fp), .resolved (.cellAddress q c) =>
      p == q && off == 0 && d == 0 && c == q + 1
  | _, .resolved (.cellAddress ..) => false
  | _, _ => true

/-- Hints fire at a control statement's head, none a callee frame's reservation: every core hint
queued fires there. -/
def fireH (cx : MCx) (st : MSt) (hs : List LHint) : Option MSt :=
  if !hs.all opHint then none else
  if !hs.all (caOn none) then none else
  match fire cx st hs with
  | some st' => need st'.hq.isEmpty st'
  | none => none

/-- Hints fire at a fused dispatch's head: all but the last as at a control statement's head
(`fireH`), the last the callee frame's reservation into `ptr` by the selector in `sel`. -/
def fireHD (cx : MCx) (st : MSt) (hs : List LHint) (ptr sel : Cell) : Option MSt :=
  match fireH cx st hs.dropLast with
  | some st' => need (st'.has sel) ({ st' with res := true }.add ptr)
  | none => none

/-! ## Instructions -/

/-- A `DEREF` of `ptr` at `off` into `dst` is the core load `cur`, with its cells. -/
def loadOk (cx : MCx) (cur : Option Atom) (ptr off dst : Cell) : Bool :=
  match cur with
  | some (.load d p o) => isCell cx d dst && (match cx.locs[p]? with
      | some (.cell n) => n == ptr && off == o
      | some (.shifted n ex) => n == ptr && off == ex + o
      | none => false)
  | _ => false

/-- A `MUL x · y = z` solving for `x` (`left`) or `y` is the core atom `a` on these cells: a
`mul` (then (a) makes the other factor nonzero), or a range check's `k = x · y` solved for `y`
(`x` a pointer). -/
def solveAtom (cx : MCx) (left : Bool) (x y z : Cell) : Atom → Bool
  | .mul d a b => isCell cx d z && isCell cx a x && isCell cx b y
  | .rangeCheck xv yv _ _ k => !left && isCell cx xv x && isCell cx yv y && isCell cx k z
  | _ => false

/-- A `MUL x · y = z` may solve for `x` (`left`) or `y` with the other factor: it holds `1`, or
the product is the core atom `cur`'s (`solveAtom`). -/
def solveOk (cx : MCx) (st : MSt) (cur : Option Atom) (left : Bool) (x y z : Cell) : Bool :=
  st.ones.contains (if left then y else x) || cur.any (solveAtom cx left x y z)

/-- A placed `KECCAK` writing its output run from `out` with the flags `f` is the core atom `a`: a
`keccak` of these flags whose output values are, in order, in the run's cells. -/
def keccakTie (cx : MCx) (out : Cell) (f : KeccakFlags) : Atom → Bool
  | .keccak _ outs f' => decide (f' = f) && outs.length == keccakOutCount f &&
      outs.zipIdx.all fun (v, j) => isCell cx v (out + j)
  | _ => false

/-- **What an instruction needs and writes**, of the core atom `cur`. A placed `KECCAK` merges its
value into its output cells as the executor finds them: its output run all written, or it is the
core atom `cur` (`keccakTie`), whose output values not yet known the hypothesis on placed writes
(`Tree.PlacedZero`) makes zero past the value. -/
def opIn (cx : MCx) (cur : Option Atom) (st : MSt) : LOp → Option MSt
  | .mulNextFrame a b _ => need (st.has a && st.has b) st
  | .setNextFrame .. => some st
  | .set o k =>
      let st := st.add o
      match k with
      | .const 1 0 0 => some (st.addOne o)
      | _ => some st
  | .xor a b c => need (st.has a && st.has b) (st.add c)
  | .mul x y z =>
      need ((st.has x && st.has y) || (st.has z && st.has y && solveOk cx st cur true x y z) ||
          (st.has z && st.has x && solveOk cx st cur false x y z))
        (((st.add x).add y).add z)
  | .deref o1 o2 o3 mode =>
      if !st.has o1 then none
      else match mode with
        | .cell =>
            if st.has o3 then some (st.addH o1 o2)
            else if st.hasH o1 o2 then some (st.add o3)
            else if loadOk cx cur o1 o2 o3 then some ((st.add o3).addH o1 o2)
            else some st
        | _ => some (st.addH o1 o2)
  | .jump c d f => need (st.has c && st.has d && st.has f) st
  | .slot x _ dst => need (st.has x) (st.add dst)
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
      need (st.has m0 && st.has m1 && st.has m2 && st.has m3 && st.hasRun tail 4 && st.has b8 &&
        st.hasRun cap 4 && st.hasRun x0 2 && st.hasRun x1 2 &&
        (f.place.isNone || st.hasRun out (keccakOutCount f) || cur.any (keccakTie cx out f)))
        (st.addRun out (keccakOutCount f))

/-! ## The core walk -/

/-- The heap slot a `DEREF` of the core load through `p` at `off` names: the pointer cell and the
offset (a frame address's shift folded in). -/
def slotOf (cx : MCx) (p : V) (off : Nat) : Option (Cell × Nat) :=
  match cx.locs[p]? with
  | some (.cell n) => some (n, off)
  | some (.shifted n ex) => some (n, ex + off)
  | none => none

/-- The atom the walk is at is done: a hint was queued (`enter`); any other has the cells of
its values written, and a load (a store, or a read now known) its heap slot written. -/
def finish (cx : MCx) (st : MSt) : Option MSt :=
  match st.cur with
  | some (.hint _) => some { st with cur := none }
  | some (.load d p off) =>
      need (namesIn cx st (atomNames (.load d p off)) && (slotOf cx p off).any fun x => st.hasH x.1 x.2)
        { st with cur := none }
  | some a => need (namesIn cx st (atomNames a)) { st with cur := none }
  | none => some st

/-- The core hints queued once the walk is at atom `a`: a hint but a `HeapBuf`'s. -/
def queued (hq : List Core.Hint) : Atom → List Core.Hint
  | .hint h => if isHeapBufB h then hq else hq ++ [h]
  | _ => hq

/-- The core `HeapBuf` atoms waiting for their hint once the walk is at atom `a`. -/
def queuedBuf (cq : List Core.Hint) : Atom → List Core.Hint
  | .hint h => if isHeapBufB h then cq ++ [h] else cq
  | _ => cq

/-- The walk is at atom `a`: a hint is queued, a `HeapBuf` waits for its hint. -/
def enter (st : MSt) (a : Atom) : MSt :=
  { st with cur := some a, hq := queued st.hq a, cq := queuedBuf st.cq a }

/-- Pass every atom up to the next control statement or the block's end. -/
def drain (cx : MCx) : MSt → List Stmt → Option (MSt × List Stmt)
  | st, .atom a :: cs =>
      match finish cx st with
      | some st => drain cx (enter st a) cs
      | none => none
  | st, cs => (finish cx st).map (·, cs)

/-- Pass atoms until `k` core hints are queued. -/
def fill (cx : MCx) (k : Nat) : MSt → List Stmt → Option (MSt × List Stmt)
  | st, cs =>
      if k ≤ st.hq.length then some (st, cs)
      else match cs with
        | .atom a :: cs =>
            match finish cx st with
            | some st => fill cx k (enter st a) cs
            | none => none
        | _ => none

/-- Pass atoms of `cs` up to the first one `p` holds of. -/
def seekNext (cx : MCx) (p : Atom → Bool) : MSt → List Stmt → Option (MSt × List Stmt)
  | st, .atom a :: cs =>
      match finish cx st with
      | some st => if p a then some (enter st a, cs) else seekNext cx p (enter st a) cs
      | none => none
  | _, _ => none

/-- **The core atom an instruction is of**: the walk's, or the first of the next ones `p` holds
of, every atom before it done. -/
def seek (cx : MCx) (p : Atom → Bool) (st : MSt) (cs : List Stmt) : Option (MSt × List Stmt) :=
  if st.cur.any p then some (st, cs) else seekNext cx p st cs

/-- An instruction, run: one that only a core atom justifies (a `DEREF` writing an unwritten
destination, a `MUL` solving for a factor, a placed `KECCAK` into cells not all written) is of
the atom `seek` finds, the others of none. The
atom's tie holds only when every core hint passed has fired and every `HeapBuf` atom passed has
its hint fired (so the steps before the atom are all on the executor's track). A jump table read
runs only at an arm's exit, where its selector is the next `match`'s. -/
def opAt (cx : MCx) (st : MSt) (o : LOp) (cs : List Stmt) : Option (MSt × List Stmt) :=
  let plain := (opIn cx none st o).map (·, cs)
  let atom (p : Atom → Bool) := match seek cx p st cs with
    | some (st', cs') =>
        if st'.hq.isEmpty && decide (st'.cq.length ≤ st'.bq.length) then
          (opIn cx st'.cur st' o).map (·, cs')
        else plain
    | none => plain
  match o with
  | .deref o1 o2 o3 .cell =>
      if st.has o1 && !st.has o3 && !st.hasH o1 o2 && cx.loadCells.contains o3 then
        atom fun a => loadOk cx (some a) o1 o2 o3
      else plain
  | .mul x y z =>
      if !(st.has x && st.has y) && st.has z && cx.mulCells.contains z &&
          !(st.has y && st.ones.contains y) && !(st.has x && st.ones.contains x) then
        atom fun a => (st.has y && solveAtom cx true x y z a) || (st.has x && solveAtom cx false x y z a)
      else plain
  | .slot .. => none
  | .keccak _ _ _ _ _ _ _ out _ _ f =>
      if f.place.isSome && !st.hasRun out (keccakOutCount f) then atom (keccakTie cx out f)
      else plain
  | _ => plain

/-- **An instruction placement emitted**: the atoms whose hints fire with it passed, its hints
fire, it runs. -/
def stepOp (cx : MCx) (st : MSt) (hs : List LHint) (o : LOp) (cs : List Stmt) :
    Option (MSt × List Stmt) :=
  if !hs.all opHint then none else
  if !hs.all (caOn (some o)) then none else
  match fill cx (hs.countP isCoreHint) st cs with
  | some (st, cs) =>
      match fire cx st hs with
      | some st => opAt cx st o cs
      | none => none
  | none => none

/-- The arguments' stores into a callee frame through `nfp`, from slot `2`. -/
def storeArgs (st : MSt) (nfp : Cell) (args : List Cell) : Option MSt :=
  need (args.all st.has) ((List.range args.length).foldl (fun st k => st.addH nfp (2 + k)) st)

/-- The returned words read back through `nfp`, from slot `2 + nargs`. -/
def readRets (st : MSt) (nfp nargs : Nat) (rets : List Cell) : MSt :=
  rets.zipIdx.foldl (fun st (r, i) => (st.add r).addH nfp (2 + nargs + i)) st

/-- The value list `vs` held in cells, those cells written. -/
def cellsIn (cx : MCx) (st : MSt) (vs : List V) : Bool := namesIn cx st vs

/-- Whether a list has fewer than `n` elements. -/
def shorter {α : Type} : List α → Nat → Bool
  | _, 0 => false
  | [], _ + 1 => true
  | _ :: l, n + 1 => shorter l n

/-- The reservation of a callee's frame a call emits (`emitCall`). -/
def callRes (cs : CallSite) : LHint :=
  match cs.loop with
  | some count => .allocLoopFrames cs.nfp cs.callee count (argBase + cs.args.length + 1)
  | none => .allocFrame cs.nfp cs.callee

/-- The hints at instruction `i` of the code `l`, none past its end. -/
def Lowered.hintsAt (l : Lowered) (i : Nat) : List LHint := (l.code[i]?.map (·.hints)).getD []

/-- The hints at instruction `pos` of the function. -/
def hintsAt (cx : MCx) (pos : Nat) : List LHint := cx.hints pos

/-- No hint at the `n` instructions from `pos`. -/
def noHints (cx : MCx) (pos n : Nat) : Bool := (List.range n).all fun i => (hintsAt cx (pos + i)).isEmpty

/-- Every `HeapBuf` hint fired is paired with its core atom and every core `HeapBuf` atom passed
with its hint: what a function's exit needs. -/
def bufsDone (cx : MCx) (st : MSt) : Bool :=
  match pairBufs cx st with
  | some st' => st'.bq.isEmpty && st'.cq.isEmpty
  | none => false

/-- A way of a branch leaves the `HeapBuf` queues as they were before it, both paired. -/
def sameBufs (cx : MCx) (base w : MSt) : Bool :=
  match pairBufs cx base, pairBufs cx w with
  | some b, some w => w.bq == b.bq && w.cq == b.cq
  | _, _ => false

/-- The core statements after a call that leaves the frame (a loop's closing call, a tail call)
begin with the `return` of no value: nothing the core path names after the call is skipped. -/
def retNext : List Stmt → Bool
  | .ret [] :: _ => true
  | _ => false

/-- The hints at a call's first store: `HeapBuf` hints moved there, then its frame's reservation. -/
def callStoreHints (hs : List LHint) (c : CallSite) : Option (List LHint) :=
  match hs.getLast? with
  | some r => if r == callRes c && (hs.dropLast.all fun h => (bufHint? h).isSome) then
      some hs.dropLast else none
  | none => none

/-- An arm leaving through the next stage's table: its exit reads slot `x` of the table at
`first`, `x` the cell of the next `match`'s selector `xv`, and jumps. -/
def exitTied (cx : MCx) (xv : V) (first : Nat) (pa : List PStmt) : Bool :=
  match pa.reverse with
  | .op _ (.jump ..) :: .op _ (.slot x f _) :: _ => isCell cx xv x && f == first
  | _ => false

/-- An arm of a chain's last stage leaves to the join or falls through: no table read is its last
instruction (it would be an exit read tied to no `match`). -/
def exitLast (pa : List PStmt) : Bool :=
  match pa.reverse with
  | .op _ (.slot ..) :: _ => false
  | _ => true

/-- The stages of a chain, from the core statements from its first `match` on, each tied to the
next: every arm of a stage but the last leaves through the next `match`'s table (`exitTied`), no
arm of the last ends with a table read (`exitLast`). -/
def chainTied (cx : MCx) : List Nat → List (List (List PStmt)) → List Stmt → Bool
  | _ :: f :: fs, pas :: sts@(_ :: _), _ :: cs@(.match_ xv _ :: _) =>
      pas.all (exitTied cx xv f) && chainTied cx (f :: fs) sts cs
  | [_], [pas], _ => pas.all exitLast
  | _, _, _ => false

mutual
/-- The jump tables a placed block reads, each its first slot and its entries: a fused dispatch's
(each callee's entry), a chain's stages' (one arm each, an arm's first instruction). -/
def tablesOf : List PStmt → List (Nat × List (Option FnId))
  | [] => []
  | .dispatch _ callees _ _ _ _ _ first _ _ :: ss => (first, callees.map some) :: tablesOf ss
  | .ite _ _ _ _ zero _ _ _ nonzero :: ss => tablesOf zero ++ tablesOf nonzero ++ tablesOf ss
  | .chain _ _ _ _ _ _ firsts stages :: ss => tablesStages firsts stages ++ tablesOf ss
  | _ :: ss => tablesOf ss

/-- The tables of a chain's stages, the first slots `fs`. -/
def tablesStages : List Nat → List (List (List PStmt)) → List (Nat × List (Option FnId))
  | _, [] => []
  | fs, st :: sts =>
      (fs.headD 0, List.replicate st.length none) :: (tablesArms st ++ tablesStages fs.tail sts)

/-- The tables of a stage's arms. -/
def tablesArms : List (List PStmt) → List (Nat × List (Option FnId))
  | [] => []
  | a :: as => tablesOf a ++ tablesArms as
end

/-- **Every jump table a placed body reads is within the slots**, a dispatch's slots its callees'
entries. -/
def tablesB (slots : Array KVal) (body : List PStmt) : Bool :=
  (tablesOf body).all fun t => decide (t.1 + t.2.length ≤ slots.size) &&
    t.2.zipIdx.all fun q => match q.1 with
      | some f => slots[t.1 + q.2]? == some (.entry f)
      | none => true

mutual
/-- **A placed statement** at instruction `pos`, the core statements from here `cs`; `exit`: an
arm's exit instruction (no source entry). The hints are the function's at each instruction
(`MCx.hints`), the statement's own fields aside. The state after it and the core statements
after it. -/
def chkS (cx : MCx) : PStmt → Nat → Bool → List Stmt → MSt → Option (MSt × List Stmt)
  | .op _ o, pos, exit, cs, st =>
      if exit then
        if !(hintsAt cx pos).isEmpty then none else
        match drain cx st cs with
        | some (st, []) => (opIn cx none st o).map (·, [])
        | _ => none
      else stepOp cx st (hintsAt cx pos) o cs
  | .ite _ c bdest sfp zero hasElse edest one nonzero, pos, _, cs, st =>
      if !(noHints cx (pos + 1) 1 && (!hasElse || noHints cx (pos + 2 + blockSize zero) 2)) then none
      else
      match drain cx st cs with
      | some (st, .ite cv z n :: rest) =>
          match fireH cx st (hintsAt cx pos) with
          | some st =>
              if !(st.has c && st.has sfp && cellsIn cx st [cv]) then none else
              let st0 := st.add bdest
              match chkL cx zero (pos + 2) 0 z st0.fresh with
              | some stZ =>
                  if hasElse then
                    if !(stZ.has one && stZ.has sfp) then none else
                    let stZ := stZ.add edest
                    match chkL cx nonzero (pos + 2 + blockSize zero + 2) 0 n st0.fresh with
                    | some stN =>
                        if !(sameBufs cx st0 stZ && sameBufs cx st0 stN) then none else
                        some (joinAll st0 [stZ, stN], rest)
                    | none => none
                  else if !n.isEmpty then none
                  else if !(sameBufs cx st0 stZ) then none
                  else
                    some (joinAll st0 [stZ, st0.fresh], rest)
              | none => none
          | none => none
      | _ => none
  | .chain _ join x entry one sfp firsts stages, pos, _, cs, st =>
      if !noHints cx (pos + 1) 2 then none else
      match drain cx st cs with
      | some (st, cs@(.match_ xv _ :: _)) =>
          match fireH cx st (hintsAt cx pos) with
          | some st =>
              if !(st.has x && st.has one && st.has sfp && isCell cx xv x &&
                  chainTied cx firsts stages cs) then none else
              chkStages cx stages (pos + 3) cs ((st.add join).add entry)
          | none => none
      | _ => none
  | .call _ c, pos, _, cs, st =>
      let n := c.args.length
      if !noHints cx (pos + 2) (n + (if c.loop.isSome then 1 else 0) + 3 + c.rets.length - 1) then none
      else
      match callStoreHints (hintsAt cx (pos + 1)) c with
      | none => none
      | some moved =>
      match drain cx st cs with
      | some (st, s :: rest) =>
          if c.tail then none else
          match fireH cx st (hintsAt cx pos) with
          | some st =>
              let ok := match s with
                | .call f args rets => f == c.callee && cellsIn cx st args &&
                    args.length == c.args.length && rets.length == c.rets.length &&
                    (rets.zip c.rets).all fun q => isCell cx q.1 q.2
                | .callIf cv f args => f == c.callee && cellsIn cx st (cv :: args) &&
                    args.length == c.args.length && c.rets.isEmpty && c.loop.isSome
                | _ => false
              if !ok then none else
              match fireH cx (st.add c.entry) moved with
              | none => none
              | some st =>
              let st0 := match c.loop with
                | some (.bound cell _) => need (st.has cell) ({ st with res := true }.add c.nfp)
                | _ => some ({ st with res := true }.add c.nfp)
              match st0.bind (storeArgs · c.nfp c.args) with
              | some st =>
                  let st := if c.loop.isSome then st.addH c.nfp (2 + n) else st
                  if c.tail && !(st.has 0 && st.has 1 && bufsDone cx st) then none else
                  let st := (st.addH c.nfp 1).addH c.nfp 0
                  if !st.has c.oc then none else
                  some (readRets st c.nfp n c.rets, rest)
              | none => none
          | none => none
      | _ => none
  | .loopNext _ callee nfp entry oc one args consts, pos, _, cs, st =>
      if !noHints cx (pos + 1) (args.length + 4) then none else
      match drain cx st cs with
      | some (st, .callIf cv f as :: rest) =>
          if !retNext rest then none else
          match fireH cx st (hintsAt cx pos) with
          | some st =>
              if !(f == callee && cellsIn cx st (cv :: as) && as.length == args.length) then none else
              let st := st.add entry
              let argsOk := args.zipIdx.all fun (a, k) =>
                (consts.lookup k).isSome || (st.has a && st.has one)
              if !(argsOk && st.has nfp && st.has one && st.has 0 && st.has 1 && st.has oc &&
                  bufsDone cx st) then none
              else some (st, rest)
          | none => none
      | _ => none
  | .dispatch _ callees nfp joinCell x entry one _ args rets, pos, _, cs, st =>
      if !(noHints cx (pos + 1) (args.length + 4 + rets.length) &&
          (hintsAt cx pos).getLast? == some (.allocFrameSel nfp x callees)) then none else
      match drain cx st cs with
      | some (st, .dispatch xv fs as rs :: rest) =>
          match fireHD cx st (hintsAt cx pos) nfp x with
          | some st =>
              if !(fs == callees && isCell cx xv x && cellsIn cx st as && as.length == args.length &&
                  rs.length == rets.length && (rs.zip rets).all fun q => isCell cx q.1 q.2) then none else
              match storeArgs st nfp args with
              | some st =>
                  let st := ((st.addH nfp 1).add joinCell).addH nfp 0
                  if !(st.has x && st.has one) then none else
                  let st := st.add entry
                  some (readRets st nfp args.length rets, rest)
              | none => none
          | none => none
      | _ => none
  | .ret _ one, pos, _, cs, st =>
      match drain cx st cs with
      | some (st, .ret vs :: rest) =>
          match fireH cx st (hintsAt cx pos) with
          | some st =>
              if !(st.has one && st.has 0 && st.has 1 && cellsIn cx st vs && bufsDone cx st) then none
              else some (st, rest)
          | none => none
      | _ => none
  | .halt _ one dest, pos, _, cs, st =>
      if !noHints cx (pos + 1) 1 then none else
      match drain cx st cs with
      | some (st, .ret vs :: rest) =>
          match fireH cx st (hintsAt cx pos) with
          | some st =>
              if !(st.has one && cellsIn cx st vs && bufsDone cx st) then none
              else some (st.add dest, rest)
          | none => none
      | _ => none

/-- **A placed block** from instruction `pos`, the core block `cs`, its last `ex` instructions an
arm's exit: the state after it, every core statement of the block passed, no core hint unfired. -/
def chkL (cx : MCx) : List PStmt → Nat → Nat → List Stmt → MSt → Option MSt
  | [], _, _, cs, st =>
      match drain cx st cs with
      | some (st, []) => if st.hq.isEmpty then some st else none
      | _ => none
  | s :: ps, pos, ex, cs, st =>
      match chkS cx s pos (shorter ps ex) cs st with
      | some (st, cs) => chkL cx ps (pos + stmtSize s) ex cs st
      | none => none

/-- The arms of a stage from arm `j` of `n`, from instruction `pos`, each from `base`, the counters
threaded through `more`: a stage follows (each arm exits through two instructions). The states at
the arms' ends, in order. -/
def chkArms (cx : MCx) : List (List PStmt) → List (List Stmt) → Nat → Nat → Nat → Bool → MSt →
    Option (List MSt)
  | [], [], _, _, _, _, _ => some []
  | pa :: pas, a :: as, pos, j, n, more, base =>
      let ex := if more then 2 else if j + 1 != n then 1 else 0
      match chkL cx pa pos ex a base.fresh with
      | some w =>
          match chkArms cx pas as (pos + blockSize pa) (j + 1) n more base with
          | some ws => some (w :: ws)
          | none => none
      | none => none
  | _, _, _, _, _, _, _ => none

/-- The stages of a chain from instruction `pos`, the core statements from its first `match` on
`cs`: the state at the join and the core statements after the last `match`. -/
def chkStages (cx : MCx) : List (List (List PStmt)) → Nat → List Stmt → MSt →
    Option (MSt × List Stmt)
  | [], _, cs, st => some (st, cs)
  | pas :: sts, pos, .match_ _ arms :: cs, st =>
      if pas.length != arms.length then none else
      match chkArms cx pas arms pos 0 arms.length (!sts.isEmpty) st with
      | some ws =>
          if !(ws.all (sameBufs cx st)) then none else
          chkStages cx sts (pos + armsSize pas) cs (joinAll st ws)
      | none => none
  | _, _, _, _ => none
end

/-! ## The check -/

/-- A registered loop helper: its frames reserved in one run, its own pointer in the cell past
its arguments. -/
def registeredFn (tf : TracedFn) : Bool := isLoopName tf.name && tf.loop.1

/-- The cells written when a function starts: its header and, but in `main`, its arguments
(its caller's stores) and a registered loop helper's own pointer. -/
def entryS (tf : TracedFn) : MSt :=
  let st : MSt := ({} : MSt).addRun 0 2
  if tf.core.id == 1 then st
  else
    let st := st.addRun 2 tf.core.params.length
    if registeredFn tf then st.add (2 + tf.core.params.length) else st

mutual
/-- The atoms of a statement, its branches' and arms' included. -/
def atomsOfS : Stmt → List Atom
  | .atom a => [a]
  | .ite _ z n => atomsOfL z ++ atomsOfL n
  | .match_ _ arms => atomsOfA arms
  | _ => []

/-- The atoms of a block. -/
def atomsOfL : List Stmt → List Atom
  | [] => []
  | s :: ss => atomsOfS s ++ atomsOfL ss

/-- The atoms of arms. -/
def atomsOfA : List (List Stmt) → List Atom
  | [] => []
  | a :: as => atomsOfL a ++ atomsOfA as
end

/-- The pointer an atom reads or writes the heap through that its placement may keep shifted: a
load's, a heap-writing hint's. -/
def ptrOf : Atom → Option V
  | .load _ p _ => some p
  | .hint h => (Memory.Hint.heapDest h).map (·.1)
  | _ => none

/-- The statement is a `frameAddr` of pointer `p`. -/
def isFaOf (p : V) : Stmt → Bool
  | .atom (.frameAddr q _) => q == p
  | _ => false

mutual
/-- **`p`'s frame address first**: walking the block in order, no atom reads or writes the heap
through `p` before a `frameAddr p` of this block or of one around it (`seen`). -/
def faL (p : V) : Bool → List Stmt → Bool
  | _, [] => true
  | seen, s :: ss => faS p seen s && faL p (seen || isFaOf p s) ss

/-- `faL` of a statement: a branch's blocks, a `match`'s arms. -/
def faS (p : V) (seen : Bool) : Stmt → Bool
  | .atom a => seen || ptrOf a != some p
  | .ite _ z n => faL p seen z && faL p seen n
  | .match_ _ arms => faA p seen arms
  | _ => true

/-- `faL` of arms. -/
def faA (p : V) (seen : Bool) : List (List Stmt) → Bool
  | [] => true
  | a :: as => faL p seen a && faA p seen as
end

/-- **A heap pointer kept shifted is a frame address**: on every path of the body, its
`frameAddr` comes before its first use (`faL`; a pooled product kept shifted is no pointer the
executor can follow). -/
def ptrsB (tf : TracedFn) (pf : Placed) : Bool :=
  (atomsOfL tf.core.body).all fun a =>
    match ptrOf a with
    | some p =>
        match pf.locs[p]? with
        | some (.shifted _ _) => faL p false tf.core.body
        | _ => true
    | none => true

/-- **The modedness check** of function `tf` placed as `pf`, its instructions carrying the hints `h` by position, its
shifted heap pointers frame addresses (`ptrsB`). The hints are not trusted: the check refuses any the executor could
not run where they are. -/
def modedB (tf : TracedFn) (pf : Placed) (h : Nat → List LHint) : Bool :=
  let cells := blockCells pf.locs ({}, {}) tf.core.body
  ptrsB tf pf &&
    (chkL ⟨pf.locs, cells.1, cells.2, h, constPow tf.core.body⟩ pf.fn.body 0 0 tf.core.body (entryS tf)).isSome

end
end LeanVM.Compiler
