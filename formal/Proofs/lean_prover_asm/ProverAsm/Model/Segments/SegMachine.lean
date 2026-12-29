module

public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Execute.Machine

/-!
# `walk::<Segment>`: a segment's machine and the merge

The Rust-shaped model of `Segment` (`segments.rs:503`), `impl Machine for Segment`
(`segments.rs:629`), a segment's start (`dispatch`'s closure, `segments.rs:306`), `merge`
(`segments.rs:370`) and `finish` (`segments.rs:448`), as the segment executor's `SegMachine` over
`walk::<Mem>`'s state (`segMachine`).

- A segment's machine is `SegMem T`: memory, whose pages hold the segment's own cells, which it
  writes in place, and the `Segment`. It walks with the generic interpreter `walkStepM` of
  `ProverAsm.Model.Execute.Machine`.
- The shared g-power table is memory's; a segment also reads whether it covers an index, its
  index of announced exponents and its coarse discrete logarithm (`SharedGPowTable`).
- The Rust's hash maps are functions, with the overlay's cells listed in the order they entered
  it (`Segment.overlayKeys`) for the merge's loops over them, and the seeds as a list. A loop over
  a hash map whose result does not depend on its order is one in that order.
- The model records no rows (`ProverAsm.Model.Execute.Model`): `row` records a segment's fixups,
  each with the row's index in its table, which a segment counts (`Segment.rows`), and `finish`
  carries the bytecode counts and the Keccak lanes, not the rows.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState ExecError GPowTable Machine
  walkHead walkStepM interpHasHints interpMark page maxSteps)

@[expose] public section

/-- The reads of the shared g-power table `GPow` (`hints.rs:38`) a segment makes beyond
`GPowTable`'s. -/
class SharedGPowTable (T : Type) where
  /-- `GPow::covers` (`hints.rs:216`): whether `pow` holds `g^k`. -/
  covers : T → Nat → Bool
  /-- `GPow::lookup` (`hints.rs:222`): the exponent of `x` if announced. -/
  lookup : T → K → Option Nat
  /-- `GPow::find` (`hints.rs:207`): the exponent of `x` below `bound`, announcing nothing. -/
  find : T → K → Nat → Option Nat

/-- Whether `c` lies in the range `r.1..r.2` (`Range::contains`). -/
def inRange (r : Nat × Nat) (c : Nat) : Bool := Nat.ble r.1 c && Nat.blt c r.2

/-- `f` with `v` at `c`. -/
def setAt {α : Type} (f : Nat → α) (c : Nat) (v : α) : Nat → α := fun i ↦ if i = c then v else f i

/-- `Mem::cell` (`execute.rs:598`): cell `c` as a hint sees it, unwritten past `used`. -/
def memCell {T : Type} (m : Mem T) (c : Nat) : Cell := (m.covered c).getD .unwritten

/-- `Over` (`segments.rs:478`): an overlay cell, the count it started from, and what that count
was short of the serial one, which the merge sets. -/
structure Over where
  cell : Cell
  init : Nat
  delta : Nat

/-- `Event` (`segments.rs:485`): what a segment did to an overlay cell, which the merge replays. -/
inductive Event where
  /-- A store wrote it. -/
  | put (c : Nat) (v : E)
  /-- A `DEREF` equated these two cells, one an overlay cell. -/
  | link (a b : Nat)
  /-- A hint or an instruction found it unwritten. -/
  | unwritten (c : Nat)

/-- `Fixup` (`segments.rs:495`): a count a row read on an overlay cell: the table, the row, the
count's place among those the row read, and the cell. -/
structure Fixup where
  table : Nat
  row : Nat
  field : Nat
  cell : Nat

/-- `Segment` (`segments.rs:503`) but for memory's pages and table, which `SegMem` holds. -/
structure Segment where
  /-- Its frames and heap, at and above `LOW`. -/
  own : (Nat × Nat) × (Nat × Nat)
  /-- The next segment's first frame at and above `LOW`, which that segment writes. -/
  next : Nat × Nat
  /-- Where the segments' own cells begin, `u32::MAX` when they have none. -/
  parLo : Nat
  /-- Its predicted arguments below `LOW`. -/
  seeds : List (Nat × Cell)
  overlay : Nat → Option Over
  /-- The overlay's cells, in the order they entered it. -/
  overlayKeys : List Nat
  links : Nat → List Nat
  events : Array Event
  fixups : Array Fixup
  /-- The overlay counts the current row read, by their place in it. -/
  pending : Array (Nat × Nat)
  nbump : Nat
  /-- The rows recorded in each table, the index `walk` passes to `row` (`xor.len()`, ...). -/
  rows : Nat → Nat
  used : Nat
  /-- One past the highest count on an own cell. -/
  counts : Nat
  abandoned : Bool
  /-- Exponents this segment announced or resolved, which the shared table does not index. -/
  cache : K → Option Nat

/-- `walk::<Segment>`'s machine: memory, whose pages hold the segment's own cells and whose table
the segments share, and the segment. -/
structure SegMem (T : Type) where
  mem : Mem T
  seg : Segment

namespace SegMem

variable {T : Type}

/-- `Segment::own` (`segments.rs:531`). -/
def own (s : SegMem T) (c : Nat) : Bool := inRange s.seg.own.1 c || inRange s.seg.own.2 c

/-- Give up. -/
def abandon (s : SegMem T) : SegMem T := { s with seg.abandoned := true }

/-- Record an event. -/
def event (s : SegMem T) (e : Event) : SegMem T := { s with seg.events := s.seg.events.push e }

/-- Another segment's cell, or past every segment's (`segments.rs:548`). -/
def foreign (s : SegMem T) (c : Nat) : Bool :=
  !inRange s.seg.next c && Nat.ble low c && Nat.ble s.seg.parLo c

/-- The cell `over` enters (`segments.rs:555`): a seed, unwritten for the next segment's first
frame or another segment's cell, or else memory's page. -/
def fresh (s : SegMem T) (c : Nat) : Cell :=
  match (s.seg.seeds.find? (·.1 == c)).map (·.2) with
  | some seed => seed
  | none =>
    if inRange s.seg.next c || s.foreign c then .unwritten
    else if c / page < s.mem.pages then s.mem.cells c else .unwritten

/-- `Segment::over` (`segments.rs:545`): an overlay cell, entered the first time (`fresh`). -/
def over (s : SegMem T) (c : Nat) : Cell × SegMem T :=
  let s := if s.foreign c then s.abandon else s
  match s.seg.overlay c with
  | some o => (o.cell, s)
  | none =>
    let cell := s.fresh c
    (cell, { s with
      seg.overlay := setAt s.seg.overlay c (some ⟨cell, cell.count, 0⟩)
      seg.overlayKeys := s.seg.overlayKeys ++ [c] })

/-- `Segment::slot` (`segments.rs:536`): an own cell in place, any other in the overlay. -/
def slot (s : SegMem T) (c : Nat) : Cell × SegMem T :=
  if s.own c then (s.mem.cells c, s) else s.over c

/-- A write through `slot`'s reference, once `slot` has entered the cell. -/
def setSlot (s : SegMem T) (c : Nat) (x : Cell) : SegMem T :=
  if s.own c then { s with mem := s.mem.setCell c x }
  else { s with seg.overlay := setAt s.seg.overlay c ((s.seg.overlay c).map ({ · with cell := x })) }

/-- `Machine::ensure` for `Segment` (`segments.rs:631`). -/
def ensure (s : SegMem T) (idx : Nat) : SegMem T := { s with seg.used := max s.seg.used (idx + 1) }

/-- `Segment::observe` (`segments.rs:572`): a hint or an instruction decides on cell `c`'s state.
Whether the serial run would find a linked cell written depends on other iterations: an own one,
or one in the next segment's first frame, gives up; a cell not its own that it sees unwritten is
an event. -/
def observe (s : SegMem T) (c : Nat) : Cell × SegMem T :=
  let own := s.own c
  let (x, s) := s.slot c
  match x.state, own with
  | .written, _ => (x, s)
  | .unwritten, true => (x, s)
  | .linked, true => (x, s.abandon)
  | .linked, false => if inRange s.seg.next c then (x, s.abandon) else (x, s.event (.unwritten c))
  | .unwritten, false => (x, s.event (.unwritten c))

/-- `Segment::store` (`segments.rs:588`): `put` on one cell; whether it was linked. A conflict
gives up, for the serial rerun to report. -/
def store (s : SegMem T) (c : Nat) (v : E) : Bool × SegMem T :=
  let own := s.own c
  let (x, s) := s.slot c
  if x.state = .written ∧ x.word ≠ v then (false, s.abandon)
  else
    let s := s.setSlot c { x with word := v, state := .written }
    (x.state == .linked, if !own && x.state != .written then s.event (.put c v) else s)

/-- One pass of `Segment::spread`'s inner loop (`segments.rs:609`): store `v` in the cells `ps`,
pushing those that were linked. -/
def spreadTo (v : E) : List Nat → List Nat × SegMem T → List Nat × SegMem T
  | [], acc => acc
  | p :: ps, (todo, s) =>
    let (linked, s) := s.store p v
    spreadTo v ps (if linked then p :: todo else todo, s)

/-- `Segment::spread`'s loop (`segments.rs:608`), on at most `n` more cells of its stack, whose top
is the head. -/
def spreadLoop (v : E) : Nat → List Nat → SegMem T → SegMem T
  | 0, _, s => s
  | _ + 1, [], s => s
  | n + 1, c :: todo, s =>
    let (todo, s) := spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
    spreadLoop v n todo s

/-- `Segment::spread` (`segments.rs:606`): carry `v` from cell `c` to every cell linked to it.
The Rust runs until its stack is empty. Each pass pushes only cells that were linked, which it
writes. A linked cell lies below the segment's or memory's `used` in every state a walk reaches
(`SegMem.Clean`), and is a `u32` in any state, so the bound here is never reached. -/
def spread (s : SegMem T) (c : Nat) (v : E) : SegMem T :=
  spreadLoop v (max s.seg.used s.mem.used + 2 ^ 32 + 1) [c] s

/-- One direction of `Segment::link` (`segments.rs:617`). -/
def linkTo (s : SegMem T) (x y : Nat) : SegMem T :=
  let s := s.ensure x
  let (c, s) := s.slot x
  let s := if c.state = .unwritten then s.setSlot x { c with state := .linked } else s
  { s with seg.links := setAt s.seg.links x (s.seg.links x ++ [y]) }

/-- `Segment::link` (`segments.rs:617`). -/
def link (s : SegMem T) (a b : Nat) : SegMem T := (s.linkTo a b).linkTo b a

/-- `Machine::put` for `Segment` (`segments.rs:651`). -/
def put (s : SegMem T) (c : Nat) (v : E) : SegMem T :=
  let s := s.ensure c
  let (linked, s) := s.store c v
  if linked then s.spread c v else s

/-- `Machine::bump` for `Segment` (`segments.rs:659`): an own cell's count raises `counts`; any
other's goes to the current row's pending counts. -/
def bump (s : SegMem T) (c : Nat) : Nat × SegMem T :=
  let s := s.ensure c
  let own := s.own c
  let (x, s) := s.slot c
  let s := s.setSlot c { x with count := x.count + 1 }
  let s := if own then { s with seg.counts := max s.seg.counts (x.count + 1) }
    else { s with seg.pending := s.seg.pending.push (s.seg.nbump, c) }
  (x.count, { s with seg.nbump := s.seg.nbump + 1 })

/-- `Machine::read` for `Segment` (`segments.rs:643`): an unwritten cell gives up, for the
serial rerun to report the unconstrained read. -/
def read (s : SegMem T) (c : Nat) : E × Nat × SegMem T :=
  let s := s.ensure c
  let (x, s) := s.slot c
  let s := if x.state ≠ .written then s.abandon else s
  let (n, s) := s.bump c
  (x.word, n, s)

/-- `Machine::deref_cell` for `Segment` (`segments.rs:674`): an event unless both cells are its
own. -/
def derefCell (s : SegMem T) (a2 a3 : Nat) : SegMem T :=
  let s := if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s
  let (c2, s) := s.slot a2
  let (c3, s) := s.slot a3
  if c2.state = .written then s.put a3 c2.word
  else if c3.state = .written then s.put a2 c3.word
  else s.link a2 a3

/-- `Machine::row` for `Segment` (`segments.rs:689`): the pending counts become fixups of the
table's next row. -/
def row (s : SegMem T) (t : Nat) : SegMem T :=
  { s with
    seg.fixups := s.seg.fixups ++ s.seg.pending.map fun (field, cell) ↦ ⟨t, s.seg.rows t, field, cell⟩
    seg.pending := #[]
    seg.nbump := 0
    seg.rows := setAt s.seg.rows t (s.seg.rows t + 1) }

variable [GPowTable T] [SharedGPowTable T]

/-- `Machine::g_note` for `Segment` (`segments.rs:704`). -/
def gNote (s : SegMem T) (k : Nat) : SegMem T :=
  if SharedGPowTable.covers s.mem.g k then
    let x := GPowTable.pow s.mem.g k
    { s with seg.cache := fun y ↦ if y = x then some k else s.seg.cache y }
  else s.abandon

/-- `Machine::g_grow` for `Segment` (`segments.rs:712`). -/
def gGrow (s : SegMem T) (upto : Nat) : SegMem T :=
  if SharedGPowTable.covers s.mem.g upto then s else s.abandon

/-- `Machine::g_pow` for `Segment` (`segments.rs:716`): one past the table, and give up. -/
def gPow (s : SegMem T) (k : Nat) : K × SegMem T :=
  if SharedGPowTable.covers s.mem.g k then (GPowTable.pow s.mem.g k, s) else (1, s.abandon)

/-- `Machine::g_log_below` for `Segment` (`segments.rs:725`): the shared index, the segment's
cache, else the table's coarse discrete logarithm, which the cache keeps. -/
def gLogBelow (s : SegMem T) (x : K) (bound : Nat) : Option Nat × SegMem T :=
  match (SharedGPowTable.lookup s.mem.g x).or (s.seg.cache x) with
  | some k => (if k < bound then some k else none, s)
  | none =>
    match SharedGPowTable.find s.mem.g x bound with
    | none => (none, s)
    | some k =>
      (if k < bound then some k else none,
        { s with seg.cache := fun y ↦ if y = x then some k else s.seg.cache y })

end SegMem

/-- `impl Machine for Segment` (`segments.rs:629`). -/
instance {T : Type} [GPowTable T] [SharedGPowTable T] : Machine (SegMem T) where
  ensure := SegMem.ensure
  written s c := let (x, s) := s.observe c; (x.state == .written, s)
  get s c := let (x, s) := s.observe c; (x.word, s)
  read := SegMem.read
  put s c v := pure (s.put c v)
  bump := SegMem.bump
  derefCell s a2 a3 := pure (s.derefCell a2 a3)
  row := SegMem.row
  abandoned s := s.seg.abandoned
  gNote := SegMem.gNote
  gGrow := SegMem.gGrow
  gPow := SegMem.gPow
  gLogBelow := SegMem.gLogBelow

/-! ## A segment's start, the merge and the rows -/

variable {T : Type}

/-- `Out` (`segments.rs:278`): a segment's run, its segment and its Keccak steps. -/
abbrev SegOut : Type := Run × Segment × Array KeccakState

/-- `par_lo` (`segments.rs:296`): where the own cells of the segments `bs` bound begin, the least
start of the ranges they own that are not empty, `u32::MAX` if none. -/
def parLo (p : Prediction Arg) (bs : List Nat) : Nat :=
  let a := bs.headD 0
  let b := bs.getLastD 0
  let rs := [(max (p.start a).fp low, max (p.start b).fp low),
    (max (p.start a).nextFree low, max (p.start b).nextFree low)]
  ((rs.filter fun r ↦ r.1 < r.2).map (·.1)).min?.getD (2 ^ 32 - 1)

/-- Segment `c`'s start (`segments.rs:306-349`), of the segments the bounds `bs` delimit, from
the run `s` at the first's start: its predicted arguments at and above `LOW` in place, but the
first segment's, which memory holds; those below as seeds; the run from the predicted start. -/
def segInit (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    WalkState T × SegOut :=
  let a := bs.getD c 0
  let b := bs.getD (c + 1) 0
  let start := p.start a
  let stop := p.start b
  let args := predArgs p a
  let mem := if c = 0 then s.1 else
    args.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) s.1
  let seg : Segment :=
    { own := ((max start.fp low, max stop.fp low), (max start.nextFree low, max stop.nextFree low))
      next := (max stop.fp low, stop.fp + p.stride)
      parLo := parLo p bs
      seeds := args.filter (·.1 < low)
      overlay := fun _ ↦ none
      overlayKeys := []
      links := fun _ ↦ []
      events := #[]
      fixups := #[]
      pending := #[]
      nbump := 0
      rows := fun _ ↦ 0
      used := 0
      counts := 0
      abandoned := false
      cache := fun _ ↦ none }
  let run : Run :=
    { pc := p.pc
      fp := start.fp
      nextFree := start.nextFree
      steps := 0
      streams := Array.zipWith (fun st n ↦ { st with next := n }) s.2.1.streams start.cursors.toArray
      bytecodeCount := fun _ ↦ 0 }
  ((mem, s.2), (run, seg, #[]))

/-- `start_of` (`segments.rs:61`) of a run. -/
def runStart (r : Run) : Start :=
  { fp := r.fp, nextFree := r.nextFree, cursors := (r.streams.map (·.next)).toList }

/-- One of a segment's events, replayed on memory (`segments.rs:414-430`): a store through the
serial `put`, a link through the serial `deref_cell`, or the check that a cell it saw unwritten
still is; none on a failed check. A cell of the next segment's first frame (`skip`) already holds
its predicted argument: a link into it needs both ends written alike. -/
def replay (skip : Nat → Bool) (m : Mem T) : Event → Option (Mem T)
  | .put c v => if skip c then some m else (m.put c v).toOption
  | .link a2 a3 =>
    match skip a2, skip a3 with
    | false, false => (m.derefCell a2 a3).toOption
    | true, true => none
    | _, _ =>
      if m.isWritten a2 && m.isWritten a3 && (memCell m a2).word == (memCell m a3).word then some m
      else none
  | .unwritten c => if skip c || !m.isWritten c then some m else none

/-- An overlay cell's count, which an instruction's access changed, made serial in memory
(`segments.rs:431-437`). -/
def putCount (skip : Nat → Bool) (overlay : Nat → Option Over) (m : Mem T) (c : Nat) : Mem T :=
  match overlay c with
  | some o =>
    if o.cell.count ≠ o.init ∧ skip c = false then
      let m := m.ensure c
      let n := o.cell.count + o.delta
      { m.setCell c { m.cells c with count := n } with counts := max m.counts n }
    else m
  | none => m

/-- `merge` (`segments.rs:370`) of the segment `g`, which ran up to iteration `b`, the last
segment's or not, into the run `s`, but for its rows and Keccak steps (`segFinish`); `none` if
one of its checks failed. -/
def segMerge (s : WalkState T) (g : SegOut) (p : Prediction Arg) (b : Nat) (last : Bool) :
    Option (WalkState T) :=
  let (m, run, ks) := s
  let (r, seg, _) := g
  let stop := p.start b
  -- A step limit the serial run would have reached inside the segments.
  let run := { run with steps := run.steps + r.steps }
  if maxSteps < run.steps ∨ runStart r ≠ stop ∨ seg.seeds.any (fun x ↦ memCell m x.1 != x.2) then
    none
  else
  let held := if last then (0, 0) else seg.next
  let skip := inRange held
  -- What it wrote in the next segment's first frame has to be the arguments it assumed.
  let next := predArgs p b
  let cellOf (o : Option Cell) : Cell := o.getD .unwritten
  if !last && (cellRange held.1 held.2).any (fun c ↦
      cellOf ((seg.overlay c).map (·.cell)) != cellOf ((next.find? (·.1 == c)).map (·.2))) then
    none
  else if !seg.overlayKeys.all (fun c ↦ skip c ||
      (seg.overlay c).all fun o ↦ Nat.ble o.init (memCell m c).count) then none
  else
  let overlay := fun c ↦ (seg.overlay c).map fun o ↦
    if skip c then o else { o with delta := (memCell m c).count - o.init }
  -- Its own cells and their links go in before its events.
  let m := if m.used < seg.used then m.ensure (seg.used - 1) else m
  let own k := inRange seg.own.1 k || inRange seg.own.2 k
  let m := { m with links := fun k ↦ if own k then m.links k ++ seg.links k else m.links k }
  match seg.events.foldlM (replay skip) m with
  | none => none
  | some m =>
    let m := seg.overlayKeys.foldl (putCount skip overlay) m
    let m := { m with counts := max m.counts seg.counts }
    let run := { run with
      fp := stop.fp
      nextFree := stop.nextFree
      streams := run.streams.mapIdx fun i st ↦
        match stop.cursors[i]? with
        | some n => { st with next := n }
        | none => st }
    some (m, run, ks)

/-- `finish` (`segments.rs:448`) but for the rows: each pc's bytecode count is the serial one,
and the segments' Keccak steps follow the run's, in serial order. -/
def segFinish (s : WalkState T) (gs : List SegOut) : WalkState T :=
  let (m, run, ks) := s
  (m, { run with bytecodeCount := fun i ↦ run.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum },
    gs.foldl (fun ks g ↦ ks ++ g.2.2) ks)

/-- A segment's machine in the segment executor's state: memory and the segment. -/
def toSegMem (x : WalkState T × SegOut) : SegMem T := ⟨x.1.1, x.2.2.1⟩

variable [GPowTable T] [SharedGPowTable T]

/-- `walk::<Segment>` as the segment executor's interpreter, on the run's state and a segment's
out: the segment's run's head test, and a pass of `walkStepM` on memory and the segment. -/
def segInterp (plan : Plan) : Interp (WalkState T × SegOut) ExecError where
  head x := walkHead plan x.2.1
  step x := (walkStepM plan x.2.2.2 (toSegMem x) x.2.1).map
    fun y ↦ ((y.1.mem, x.1.2), (y.2.1, y.1.seg, y.2.2))
  pc x := x.2.1.pc
  cursors x := (x.2.1.streams.map (·.next)).toList
  hasHints := interpHasHints plan
  mark := interpMark plan

/-- **`walk::<Segment>` and the merge**, over `walk::<Mem>`'s state. -/
def segMachine (plan : Plan) : SegMachine (WalkState T) ExecError Arg SegOut where
  interp := segInterp plan
  init := segInit
  abandoned g := g.2.1.abandoned
  merge := segMerge
  finish := segFinish

end

end ProverAsm.Model.Segments
