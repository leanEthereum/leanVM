module

public import ProverAsm.Model.Execute.Walk

/-!
# `walk::<Mem>` as an interpreter for the segment executor

The segment executor's model (`ProverAsm.Model.Segments`, `Interp`) reads `walk` through its head
test, one pass of its loop, the `pc`, the streams' cursors and the plan's marks. These are the
model's (`interpHead`, `interpStep`, ...) on the state `Mem T × Run × Array KeccakState`;
`walk_unfold` is `walk`'s loop in their terms, `reached_eq` its stop test against a cursor list
read with `getD`, and `interpStep_nextFree` the fact that a pass never lowers `next_free`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T]

/-- The interpreter's state: the memory, the run, the lanes each `KECCAK` read. -/
abbrev WalkState (T : Type) : Type := Mem T × Run × Array KeccakState

/-- The head test (`execute.rs:960`). -/
def interpHead (plan : Plan) (x : WalkState T) : Except ExecError Bool := walkHead plan x.2.1

/-- One pass of the loop past the stop test. -/
def interpStep (plan : Plan) (x : WalkState T) : Except ExecError (WalkState T) :=
  walkStep plan x.2.2 x.1 x.2.1

/-- The `pc`. -/
def interpPc (x : WalkState T) : Nat := x.2.1.pc

/-- The streams' cursors (`Stream::next`). -/
def interpCursors (x : WalkState T) : List Nat := (x.2.1.streams.map (·.next)).toList

/-- `plan.at[pc] != 0`. -/
def interpHasHints (plan : Plan) (pc : Nat) : Bool := (plan.lists pc).isSome

/-- `Plan::mark`. -/
def interpMark (plan : Plan) (pc : Nat) : Option Nat := (plan.lists pc).bind (·.mark)

/-- `walk`'s loop in the interpreter's terms. -/
theorem walk_unfold (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    walk plan stop ks m r =
      match interpHead plan (m, r, ks) with
      | .error e => .error e
      | .ok true => .ok (false, m, r, ks)
      | .ok false =>
        if plan.reached stop r then .ok (true, m, r, ks)
        else match interpStep plan (m, r, ks) with
          | .error e => .error e
          | .ok x => walk plan stop x.2.2 x.1 x.2.1 := by
  rw [walk]
  unfold interpHead interpStep
  dsimp only
  rcases hh : walkHead plan r with e | b
  · rfl
  · cases b
    · dsimp only
      split
      · rfl
      · split
        · rename_i e he; rw [he]; rfl
        · rename_i m' r' ks' he; rw [he]
    · rfl

omit [GPowTable T] in
/-- The stop test against the cursors read with `getD`, for marks naming streams. -/
theorem reached_eq (plan : Plan) (stop : Stop) (x : WalkState T)
    (hmark : ∀ l s, plan.lists x.2.1.pc = some l → l.mark = some s → s < x.2.1.streams.size)
    (hat : ∀ pc s pops, stop = .at pc s pops → s < x.2.1.streams.size) :
    plan.reached stop x.2.1 = match stop with
      | .never => false
      | .first => interpHasHints plan (interpPc x) &&
          (match interpMark plan (interpPc x) with
            | some st => Nat.beq ((interpCursors x).getD st 0) 0
            | none => false)
      | .at pc st pops => interpHasHints plan (interpPc x) && Nat.beq (interpPc x) pc &&
          Nat.beq ((interpCursors x).getD st pops) pops := by
  unfold Plan.reached interpHasHints interpMark interpPc interpCursors
  rcases hl : plan.lists x.2.1.pc with _ | l
  · cases stop <;> rfl
  · cases stop with
    | never => rfl
    | first =>
      simp only [Option.isSome_some, Option.bind_some, Bool.true_and]
      rcases hm : l.mark with _ | s
      · rfl
      · have hs := hmark l s hl hm
        simp [hs]
        rfl
    | «at» pc s pops =>
      have hs := hat pc s pops rfl
      simp [hs]
      rfl

/-- A pass never lowers `next_free`. -/
theorem interpStep_nextFree [LawfulGPowTable T] (A : Arms T) {plan : Plan} {x y : WalkState T}
    (h : interpStep plan x = .ok y) : x.2.1.nextFree ≤ y.2.1.nextFree :=
  walkStep_nextFree A h

end

end ProverAsm.Model.Execute
