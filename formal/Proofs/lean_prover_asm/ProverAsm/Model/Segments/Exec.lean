module

public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Execute.Interp

/-!
# The segment executor over `walk::<Mem>`

The executor's model (`ProverAsm.Model.Execute`) gives `walk::<Mem>` as an interpreter
(`Execute/Interp.lean`); this module makes it the segment executor's `Interp` (`execInterp`) and
`Driver` (`execDriver`), the driver's reads of memory and the run as `segments::run` makes them.

- `walk_walk`: `Execute.walk` is the relation `Walk` on `execInterp`, stop for stop
  (`toExecStop`), so the serial run of `ProverAsm.Model.Segments.Serial` is `walk` to
  `Stop::Never`.
- `execDriver`: the run's registers and cursors, a stream's length, memory's cells, `predict`'s
  loop over a frame's offsets (`predictArgs`, `segments.rs:150`), the check of a start's predicted
  arguments (`argsHold`, `segments.rs:237`), `unseen_is_empty` (`segments.rs:261`), and
  `m.reserve(reach)` with `m.g.grow_to(reach)` (`segments.rs:246`).
- `Reaches.nextFree_le`: the serial run never lowers `next_free`, the hypothesis of
  `Prediction.owns_disjoint` that the heap starts above every reserved frame.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState interpHead interpStep interpPc interpCursors
  interpHasHints interpMark Plan Run Mem Cell CellState ExecError GPowTable LawfulGPowTable Arms)

@[expose] public section

variable {T : Type} [GPowTable T]

/-! ## The interpreter -/

/-- `walk::<Mem>` as the segment executor's interpreter. -/
def execInterp (plan : Plan) : Interp (WalkState T) ExecError where
  head := interpHead plan
  step := interpStep plan
  pc := interpPc
  cursors := interpCursors
  hasHints := interpHasHints plan
  mark := interpMark plan

/-- A stop of the segment executor as the executor's model writes it. -/
def toExecStop : Stop → Execute.Stop
  | .never => .never
  | .first => .first
  | .at pc s pops => .at pc s pops

omit [GPowTable T] in
theorem interpCursors_getElem? (x : WalkState T) (s : Nat) :
    (interpCursors x)[s]? = x.2.1.streams[s]?.map (·.next) := by
  simp only [interpCursors, Array.getElem?_toList, Array.getElem?_map]

/-- `walk`'s stop test is the segment executor's. -/
theorem reached_exec (plan : Plan) (stop : Stop) (x : WalkState T) :
    plan.reached (toExecStop stop) x.2.1 = reached (execInterp plan) stop x := by
  unfold Plan.reached reached
  rcases hl : plan.lists x.2.1.pc with _ | l
  · cases stop <;> simp only [execInterp, interpHasHints, interpPc, hl, Option.isSome_none,
      Bool.false_and]
  · cases stop with
    | never => rfl
    | first =>
      simp only [execInterp, interpHasHints, interpMark, interpPc, interpCursors_getElem?,
        toExecStop, hl, Option.isSome_some, Option.bind_some, Bool.true_and]
      cases l.mark <;> rfl
    | «at» pc s pops =>
      simp only [execInterp, interpHasHints, interpPc, interpCursors_getElem?, toExecStop, hl,
        Option.isSome_some, Bool.true_and]

/-- **`walk` is `Walk`** on `execInterp`: the result `walk` returns, as the relation relates it. -/
theorem walk_walk (plan : Plan) (stop : Stop) (n : Nat) :
    ∀ (ks : Array KeccakState) (m : Mem T) (r : Run), Execute.maxSteps - r.steps ≤ n →
      Walk (execInterp plan) stop (m, r, ks)
        ((Execute.walk plan (toExecStop stop) ks m r).map
          fun y ↦ (y.1, y.2.1, y.2.2.1, y.2.2.2)) := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro ks m r hn
    rw [Execute.walk_unfold]
    rcases hh : interpHead plan (m, r, ks) with e | b
    · exact .fault hh
    · cases b
      · dsimp only
        rw [show plan.reached (toExecStop stop) r = reached (execInterp plan) stop (m, r, ks) from
          reached_exec plan stop (m, r, ks)]
        rcases hr : reached (execInterp plan) stop (m, r, ks)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hs : interpStep plan (m, r, ks) with e | ⟨m', r', ks'⟩
          · exact .fail hh hr hs
          · dsimp only
            obtain ⟨h1, h2⟩ := Execute.walkStep_steps (T := T) (ks := ks) (m := m) (r := r) hs
            first
              | omega
              | exact .next hh hr hs (ih ks' m' r' (by omega))
        · simp only [↓reduceIte]
          exact .stopped hh hr
      · exact .halt hh

/-- The serial run is `walk` to `Stop::Never`. -/
theorem walk_never (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    Walk (execInterp plan) .never (m, r, ks)
      ((Execute.walk plan .never ks m r).map fun y ↦ (y.1, y.2.1, y.2.2.1, y.2.2.2)) :=
  walk_walk plan .never _ ks m r le_rfl

/-- The serial run never lowers `next_free`. -/
theorem Reaches.nextFree_le [LawfulGPowTable T] (A : Arms T) {plan : Plan} {x y : WalkState T}
    (h : Reaches (execInterp plan) x y) : x.2.1.nextFree ≤ y.2.1.nextFree := by
  induction h with
  | refl => exact le_rfl
  | step _ hst _ ih => exact le_trans (Execute.interpStep_nextFree A hst) ih

/-! ## The driver -/

/-- `LOW` as a cell index. -/
def lowCell : Nat := low

/-- `touched` (`segments.rs:133`): a cell written, linked or accessed. -/
def touched (c : Cell) : Bool := c.state != .unwritten || c.count != 0

/-- `E::as_base`: the word's `K` limb if its others are zero. -/
def asBase (x : E) : Option K := if x.c1 = 0 ∧ x.c2 = 0 then some x.c0 else none

/-- An argument cell of a frame: its offset, iteration 2's cell, the ratio of its word to
iteration 1's. -/
abbrev Arg : Type := Nat × Cell × K

/-- One offset of `predict`'s loop (`segments.rs:150`): the argument it adds, none, or a failed
prediction. -/
def predictOffset (m : Mem T) (at1 at2 : Start) (frame1 : List Cell) (o : Nat) :
    Option (Option Arg) :=
  let c1 := frame1.getD o Cell.unwritten
  let c2 := m.cells (at2.fp + o)
  let arg := c1.state == .written && c2.state == .written && c1.count == c2.count
  if at1.fp + o < lowCell then
    if !arg then some none else ratio c1 c2 o
  else if touched c1 != touched c2 || (touched c2 && !arg) then none
  else if !touched c2 then some none
  else ratio c1 c2 o
where
  /-- The argument at `o`: the ratio of iteration 2's word to iteration 1's. -/
  ratio (c1 c2 : Cell) (o : Nat) : Option (Option Arg) :=
    if c1.word = c2.word then some (some (o, c2, 1))
    else if c1.word = 0 then none
    else (asBase (c2.word * c1.word⁻¹)).map fun r ↦ some (o, c2, r)

/-- `predict`'s loop over the frame's offsets (`segments.rs:150`): the argument cells, or `none`
for a loop it does not predict. -/
def predictArgs (x : WalkState T) (at1 : Start) (frame1 : List Cell) (at2 : Start) :
    Option (List Arg) :=
  (List.range (at2.fp - at1.fp)).foldl
    (fun acc o ↦ acc.bind fun args ↦ (predictOffset x.1 at1 at2 frame1 o).map fun a ↦
      args ++ a.toList)
    (some [])

/-- `Prediction::args` (`segments.rs:99`): iteration `k`'s argument cells, each its word times
the ratio to the power `k - 2`. -/
def predArgs (p : Prediction Arg) (k : Nat) : List (Nat × Cell) :=
  p.args.map fun a ↦
    ((p.start k).fp + a.1, { a.2.1 with word := a.2.1.word * ofK (a.2.2 ^ (k - 2)) })

/-- Memory holds iteration `k`'s predicted arguments (`segments.rs:237`). -/
def argsHold (x : WalkState T) (p : Prediction Arg) (k : Nat) : Bool :=
  (predArgs p k).all fun c ↦ x.1.cells c.1 == c.2

/-- The cells `lo..hi`. -/
def cellRange (lo hi : Nat) : List Nat := List.range' lo (hi - lo)

/-- `unseen_is_empty` (`segments.rs:261`): no link from the segments' own cells, and nothing in a
later segment's first frame at or above `LOW`. A cell's links are its key in the Rust's map when
nonempty. -/
def unseenIsEmpty (x : WalkState T) (p : Prediction Arg) (bounds : List Nat) : Bool :=
  let a := bounds.headD 0
  let b := bounds.getLastD 0
  let own := cellRange (max (p.start a).fp low) (max (p.start b).fp low) ++
    cellRange (max (p.start a).nextFree low) (max (p.start b).nextFree low)
  own.all (fun k ↦ (x.1.links k).isEmpty) &&
    ((bounds.drop 1).dropLast).all fun k ↦
      let fp := (p.start k).fp
      (cellRange (max fp low) (fp + p.stride)).all fun c ↦ !touched (x.1.cells c)

/-- `run.streams[s].len()`: a stream's entry count, `0` without entries. -/
def streamLen (x : WalkState T) (s : Nat) : Nat :=
  ((x.2.1.streams[s]?.bind (·.entries)).map (·.size)).getD 0

/-- **`segments::run`'s reads of the run and memory**, over `walk::<Mem>`. -/
def execDriver (plan : Plan) : Driver (WalkState T) ExecError Cell Arg :=
  { execInterp plan with
    fp := fun x ↦ x.2.1.fp
    nextFree := fun x ↦ x.2.1.nextFree
    streamLen := streamLen
    cells := fun x lo hi ↦ (cellRange lo hi).map x.1.cells
    predictArgs := predictArgs
    argsHold := argsHold
    unseenIsEmpty := unseenIsEmpty
    prepare := fun x reach ↦ ((x.1.reserve reach).gGrow reach, x.2)
    maxCells := Execute.maxCells }

theorem execDriver_toInterp (plan : Plan) : (execDriver (T := T) plan).toInterp = execInterp plan :=
  rfl

end

end ProverAsm.Model.Segments
