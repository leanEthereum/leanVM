module

public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.GPowTable

/-!
# The lockstep relation: a segment against the serial run

A segment's walk is matched step by step by the serial walk from the state `t` at the segment's
first iteration (`Simulate.lean`, `walkStepM_sim`), under a relation `SegSim` between the serial
memory `u` and the segment's machine `y`, which says nothing about the merge. What the segment
cannot see, the cells other iterations wrote and the links among them, the merge checks: a cell
the segment saw unwritten (an `unwritten` event) and a store it made on a cell it saw unwritten (a
`put` event) are checked against the merge's memory when the merge replays the event. `MergeView`
is what the proof takes from the merge's success: a record (Reorder's `Abs`) of the merge's memory
after each prefix of the segment's events, which holds the segment's own cells as they end and
grows by each event, never gives a cell two values, and does not write a cell an `unwritten` event
saw. The serial memory's record stays below it (`Sub`), so a cell the merge saw unwritten is
unwritten serially, and a store the merge replayed succeeds serially.

The simulation gives up on a segment that gave up, whose events are no longer a prefix of the
final ones, or that holds an own cell it does not end with (`SegEsc`): the merge's success says
nothing about events it did not replay, nor about own cells but as they end.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable LawfulGPowTable MemRel maxIndex)
open Reorder

@[expose] public section

/-- The operation an event replays: a store or a link; an `unwritten` event replays none. -/
def Event.op? : Event → Option MemOp
  | .put c v => some (.put c v)
  | .link a b => some (.link a b)
  | .unwritten _ => none

/-- `t` holds at least what `s` does, as classes: every value `s` gives a cell, and every link
between touched cells, or one value at both ends (a store through a link clears it). -/
def Sub (s t : Abs) : Prop :=
  (∀ x v, s.Has x v → t.Has x v) ∧
    ∀ x y, s.Conn x y → s.Touched x → t.Conn x y ∨ ∃ v, t.Has x v ∧ t.Has y v

/-- The record a statement's memory is of itself (`Models.ofMem`): its values, and the classes of
its unwritten cells. -/
def memAbs (m : Exec.Mem) : Abs :=
  ⟨fun x y ↦ m.get x = none ∧ m.SameClass x y, fun x v ↦ m.get x = some v, m.used⟩

/-- **What the proof takes from the merge's success**, for a segment that ended with the events
`E`, the own cells `ownEnd` and the own cells' links `ownLinks`: a record of the merge's memory
after each prefix of its events (`segments.rs:401-422`), its own cells and their links installed
first. -/
structure MergeView (E : List Event) (own : Nat → Bool) (ownEnd : Nat → Cell)
    (ownLinks : Nat → List Nat) (held : Nat × Nat) where
  record : List Event → Abs
  /-- An event adds its operation. -/
  step : ∀ evs e, evs ++ [e] <+: E →
    record (evs ++ [e]) = (e.op?.map ((record evs).add ·)).getD (record evs)
  /-- No cell is given two values: every replayed store and link succeeded. -/
  ok : ∀ evs, evs <+: E → (record evs).Ok
  /-- A cell an `unwritten` event saw is unwritten where the merge replays the event, but in the
  next segment's first frame (`held`), which holds its predicted arguments and is skipped. -/
  unwritten : ∀ evs c, evs ++ [.unwritten c] <+: E → inRange held c = false →
    ∀ v, ¬ (record evs).Has c v
  /-- The own cells as the segment ends, installed before the events. -/
  ownEnd : ∀ evs k, evs <+: E → own k = true → (ownEnd k).state = .written →
    (record evs).Has k (ownEnd k).word
  /-- The links between own cells as the segment ends, installed before the events (a link to
  another cell comes with a `link` event). -/
  ownLinks : ∀ evs k j, evs <+: E → own k = true → own j = true → j ∈ ownLinks k →
    (record evs).Conn k j

/-- The context of a segment's simulation: the serial state at its first iteration and a
statement's memory it is related to, its final events and own cells, what the merge gives, and
the shared table. -/
structure SegCtx (T : Type) where
  t : Mem T
  σ : Exec.Mem
  E : List Event
  own : Nat → Bool
  ownEnd : Nat → Cell
  ownLinks : Nat → List Nat
  held : Nat × Nat
  view : MergeView E own ownEnd ownLinks held
  shared : T

/-- The segment holds an own cell it does not end with: written with another word than at its
end, or linked to another own cell it ends neither linked to nor written with one word. Own cells
are written once and unlinked only by a store on their class, so this lasts to the end. -/
def OwnOff {T : Type} (ctx : SegCtx T) (y : SegMem T) : Prop :=
  (∃ k, y.own k = true ∧ (y.mem.cells k).state = .written ∧
    ¬ ((ctx.ownEnd k).state = .written ∧ (ctx.ownEnd k).word = (y.mem.cells k).word)) ∨
  ∃ k j, y.own k = true ∧ y.own j = true ∧ j ∈ y.seg.links k ∧ j ∉ ctx.ownLinks k ∧
    ¬ ((ctx.ownEnd k).state = .written ∧ (ctx.ownEnd j).state = .written ∧
      (ctx.ownEnd k).word = (ctx.ownEnd j).word)

/-- **The simulation's escape**: the segment gave up, its events are no longer a prefix of the
final ones, or it holds an own cell it does not end with. -/
def SegEsc {T : Type} (ctx : SegCtx T) (y : SegMem T) : Prop :=
  y.seg.abandoned = true ∨ ¬ y.seg.events.toList <+: ctx.E ∨ OwnOff ctx y

/-- The highest serial count an overlay cell reached: `t`'s count plus the segment's accesses. -/
def overMax {T : Type} (t : Mem T) (y : SegMem T) : Nat :=
  (y.seg.overlayKeys.map fun k ↦ match y.seg.overlay k with
    | some o => if o.cell.count ≠ o.init then (t.cells k).count + (o.cell.count - o.init) else 0
    | none => 0).foldl max 0

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]

/-- **The lockstep relation** between the serial memory `u` and the segment's machine `y`. -/
structure SegSim (ctx : SegCtx T) (u : Mem T) (y : SegMem T) : Prop where
  /-- An own cell the segment does not hold linked is the serial one, but for its count. -/
  ownEq : ∀ k, y.own k = true → (y.mem.cells k).state ≠ .linked →
    (u.cells k).word = (y.mem.cells k).word ∧ (u.cells k).state = (y.mem.cells k).state
  /-- An own cell's count is the serial one. -/
  ownCount : ∀ k, y.own k = true → (u.cells k).count = (y.mem.cells k).count
  /-- An overlay cell the segment saw written is written serially, with its word. -/
  overWritten : ∀ k o, y.own k = false → y.seg.overlay k = some o → o.cell.state = .written →
    u.isWritten k = true ∧ u.word k = o.cell.word
  /-- An overlay cell's serial count is `t`'s plus the segment's accesses. -/
  overCount : ∀ k o, y.own k = false → y.seg.overlay k = some o →
    (u.cells k).count + o.init = (ctx.t.cells k).count + o.cell.count
  /-- A cell the segment has not touched keeps `t`'s count serially, and is written serially
  where the segment would find it written. -/
  freshCount : ∀ k, y.own k = false → y.seg.overlay k = none →
    (u.cells k).count = (ctx.t.cells k).count
  freshWritten : ∀ k, y.own k = false → y.seg.overlay k = none → (y.fresh k).state = .written →
    u.isWritten k = true ∧ u.word k = (y.fresh k).word
  /-- A cell the segment sees not written, not its own, holds the word `0`, as unwritten cells do
  serially. -/
  unwrittenZero : ∀ k, y.own k = false → (y.view k).state ≠ .written → (y.view k).word = 0
  /-- A cell of the next segment's first frame the segment sees unwritten is unwritten serially,
  and no serial link leads to it: the merge skips that frame, so this is not the merge's to say. -/
  heldUnwritten : ∀ k, inRange ctx.held k = true → y.own k = false →
    (y.view k).state = .unwritten → u.isWritten k = false
  heldLinks : ∀ k j, inRange ctx.held k = true → y.own k = false →
    (y.view k).state = .unwritten → k ∉ u.links j
  /-- An overlay cell's count only grows from its entry, and its key is listed. -/
  overMono : ∀ k o, y.seg.overlay k = some o → o.init ≤ o.cell.count
  overKeys : ∀ k o, y.seg.overlay k = some o → k ∈ y.seg.overlayKeys
  /-- No own cell has an overlay entry. -/
  overOwn : ∀ k o, y.seg.overlay k = some o → y.own k = false
  /-- An overlay cell whose count changed lies below the segment's `used`. -/
  overUsed : ∀ k o, y.seg.overlay k = some o → o.cell.count ≠ o.init → k < y.seg.used
  /-- The held frame is the segment's next frame. -/
  heldNext : ∀ k, inRange ctx.held k = true → inRange y.seg.next k = true
  /-- A cell the segment has not touched, unwritten and unlinked in `t`, is `t`'s serially. -/
  untouched : ∀ k, y.own k = false → y.seg.overlay k = none →
    (ctx.t.cells k).state = .unwritten → ctx.t.links k = [] → (∀ j, k ∉ ctx.t.links j) →
    u.cells k = ctx.t.cells k
  /-- The serial `used`: `t`'s, covering the cells the segment covered. -/
  used : u.used = max ctx.t.used y.seg.used
  /-- The serial highest count: `t`'s, the own cells', and the overlay cells'. -/
  counts : u.counts = max ctx.t.counts (max y.seg.counts (overMax ctx.t y))
  /-- No unwritten read serially: a segment's read of an unwritten cell gives up. -/
  reads : u.unwrittenReads = ctx.t.unwrittenReads
  /-- The serial memory as classes: a statement's memory, whose record is below the merge's
  after the same events, holds the segment's links, `t`'s record, its events' stores, and its
  events' links, or a value at one end (a link to a written cell is a store, after the event). -/
  spec : ∃ σ s, MemRel u σ ∧ Models σ s ∧ Sub s (ctx.view.record y.seg.events.toList) ∧
    (∀ k j, j ∈ y.seg.links k → s.Conn k j) ∧ Sub (memAbs ctx.σ) s ∧
    (∀ c v, Event.put c v ∈ y.seg.events.toList → s.Has c v) ∧
    ∀ a b, Event.link a b ∈ y.seg.events.toList →
      s.Conn a b ∨ (∃ v, s.Has a v) ∨ ∃ v, s.Has b v
  /-- The own ranges are the context's, and the segment ends with the context's own cells. -/
  own : y.own = ctx.own
  /-- Nothing past `used` on either side. -/
  cleanU : u.Clean
  cleanY : y.Clean
  /-- The tables: the serial one good, the shared one the context's and good, the segment's
  cache of discrete logarithms sound. -/
  tableU : LawfulGPowTable.Inv u.g
  shared : y.mem.g = ctx.shared
  sharedInv : LawfulGPowTable.Inv ctx.shared
  cache : ∀ x k, y.seg.cache x = some k → g ^ k = x ∧ k < maxIndex

/-- The simulation's escape is kept by every segment operation (C0). -/
def SegEscPreserves (ctx : SegCtx T) : Prop := Execute.Preserves (M := SegMem T) (SegEsc ctx)

/-- **The segment's machine is simulated by the serial memory** (C8), from the per-operation
lemmas C1-C7. -/
def SegSimulates (ctx : SegCtx T) : Prop :=
  Execute.Simulates (M := Mem T) (N := SegMem T) (SegEsc ctx) (SegSim ctx)

end

end ProverAsm.Model.Segments
