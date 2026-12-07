module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 7b: the stacked and glued claims both ways

The constructors of `StackClaimComp` and `GluedComp` (`Model.Complete.Invariant`), the goals of
`Model.Complete.Goals` that step 7b proves first: an equality claim of a sized column, the stack's
out-of-domain claim and the ring-switched claim on the stack; a level's out-of-domain and query
claims glued. Each is the statement's claim (the `_some` lemmas) and returns at every point of the
right length (the `_eq` lemmas).
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-- **The out-of-domain claim on the stack, both ways.** -/
theorem stackClaimCompOod : StackClaimCompOodGoal := by
  intro s z v hz
  exact ⟨stackClaimRel_eq _ _ _, fun x hx ↦ eqEvalRust_eq (by rw [hz, hx])⟩

/-- **A level's out-of-domain glued claim, both ways.** -/
theorem gluedCompOod : GluedCompOodGoal := by
  intro logN sc fs z hz
  exact ⟨⟨rfl, rfl, fun x v h ↦ eqEvalRust_some h⟩, fun x hx ↦ eqEvalRust_eq (by rw [hz, hx])⟩

/-- **A level's queries' glued claim, both ways.** -/
theorem gluedCompQueries : GluedCompQueriesGoal := by
  intro logN sc fs mu qs qw hmu h64
  exact ⟨⟨rfl, rfl, fun x v h ↦ inducedWeightRust_some h64 h⟩, fun x hx ↦
    inducedWeightRust_eq h64 (by rw [hx, hmu])⟩

/-- **The ring-switched claim on the stack, both ways.** -/
theorem stackClaimCompRing : StackClaimCompRingGoal := by
  intro s hs L p hp hvc w f hw hag target
  refine ⟨stackClaimRel_placedRing hs L p hp w f hag target, fun x hx ↦ ?_⟩
  have hl : (x.take p.variableCount).length = w.point.length := by
    rw [List.length_take, hw]; omega
  have he : w.evaluate (x.take p.variableCount) = some (f (x.take p.variableCount)) := by
    rw [RingWeightRust.evaluate_eq _ hl]
    exact congrArg some (hag _ _ (RingWeightRust.evaluate_eq _ hl))
  simp only [StackWeightRust.evaluate, Option.bind_eq_bind, p.eqAbove_eq x (by omega), he,
    Option.bind_some, Option.pure_def, ringSwitchClaim, ← hp]
  rfl

/-- **A sized column claim's equality weight on the stack, both ways.** -/
theorem stackClaimCompEq : StackClaimCompEqGoal := by
  intro l L hl hs hle c hc a b ha hb
  unfold onStackRust at ha
  unfold ColumnClaim.onStack at hb
  rw [← hl.placements, ← hl.stackLog, List.getD_eq_getElem?_getD, List.getElem?_map] at hb
  rw [List.getD_eq_getElem?_getD] at ha
  cases h : l.placements[c.column]? with
  | none => rw [h] at ha; cases ha
  | some o =>
    cases o with
    | none => rw [h] at ha; cases ha
    | some p =>
      rw [h] at ha hb
      cases ha; cases hb
      have hvc := hle _ (List.mem_of_getElem? h) p rfl
      have hlen := hc p (by rw [List.getD_eq_getElem?_getD, h]; rfl)
      refine ⟨?_, fun x hx ↦ ?_⟩
      · dsimp only
        rw [PlacementRust.stackPoint_eq _ _ _ hs]
        exact stackClaimRel_eq _ _ _
      · simp only [StackWeightRust.evaluate]
        rw [PlacementRust.stackPoint_eq _ _ _ hs, eqEvalRust_eq (by
          simp [Placement.stackPoint, selectorPoint, PlacementRust.toSpec, hx, hlen]; omega)]

end

/-- info: 'Rv64mc.Model.stackClaimCompOod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stackClaimCompOod

/-- info: 'Rv64mc.Model.gluedCompOod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gluedCompOod

/-- info: 'Rv64mc.Model.gluedCompQueries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gluedCompQueries

/-- info: 'Rv64mc.Model.stackClaimCompRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stackClaimCompRing

/-- info: 'Rv64mc.Model.stackClaimCompEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stackClaimCompEq

end Rv64mc.Model
