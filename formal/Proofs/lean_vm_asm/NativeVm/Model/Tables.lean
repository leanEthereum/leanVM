module

public import NativeVm.Model.Bus

/-!
# Phase 4: the table sumcheck

Models `tablePhase`, `tableSumcheck`, `tableWeights`, `tableTerms` and `tableColumnClaims`
(`Statement/Verifier/Bus.lean`, `Statement/Verifier/Lib.lean`, `tables.rs`).

**Takes** the layout and the bus's result. **Reads** `ξ`, whose `nTrees` powers batch the bus
trees, a plain sumcheck of degree
four over the tallest table's log-height (its challenges reversed the point), then every table's
row of evaluations, in opcode order. **Returns** each table's point (the point's first
log-height coordinates) and evaluations, `Array (Array EW × Array EW)`. Phase 6 uses `KECCAK`'s
virtual evaluations directly; `tableColumnClaims` turns the rest into column claims on the stack.
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `tableWeights`: coordinate `v` contributes `1 + equality_point[v] + r_v` to a table taller
than `v`, `r_v` to the others. -/
def tableWeights (heights : Array Nat) (equalityPoint point : Array EW) : Array EW :=
  point.zipIdx.foldl (fun weights (challenge, coord) ↦
    let equality := 1 + equalityPoint.getD coord 0 + challenge
    Array.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ ↦ 1)

/-- One table of `tableTerms`: its evaluations read, its weighted forms added to `final`, its
point and evaluations appended. -/
def tableTermsStep (formPowers point : Array EW) (acc : EW × Array (Array EW × Array EW)) :
    TableW × Nat × Array FormW × EW → VM (EW × Array (Array EW × Array EW))
  | (table, height, forms, weight) => do
    let (final, out) := acc
    let evaluations ← readScalars table.width
    let final := final + weight * dot formPowers (forms.map (·.evaluate evaluations))
    pure (final, out.push (point.extract 0 height, evaluations))

/-- `tableTerms`: each table's evaluations read, its weighted forms added to `final`; the final
sum and each table's point and evaluations. -/
def tableTerms (formPowers point : Array EW) (rows : Array (TableW × Nat × Array FormW × EW)) :
    VM (EW × Array (Array EW × Array EW)) :=
  rows.foldlM (tableTermsStep formPowers point) (0, #[])

/-- `tableSumcheck`. -/
def tableSumcheck (heights : Array Nat) (busForms : Array (Array FormW))
    (formPowers equalityPoint : Array EW) (target : EW) :
    VM (Array (Array EW × Array EW)) := do
  let nRounds := heights.foldl max 0
  let (challenges, claim) ← sumcheckPlain target 4 nRounds
  let point := challenges.reverse
  let weights := tableWeights heights equalityPoint point
  let rows := tablesW.zip (heights.zip (busForms.zip weights))
  let (final, evaluations) ← tableTerms formPowers point rows
  require (final == claim)
  pure evaluations

/-- **Phase 4** (`tablePhase`). -/
def tablePhase (layout : LayoutW) (bus : BusResultW) : VM (Array (Array EW × Array EW)) := do
  let xi ← sampleChallenge
  let formPowers := powers xi nTrees
  let target := dot formPowers bus.totals
  tableSumcheck layout.tableLogHeights bus.forms formPowers bus.point target

/-- The statement's `tableColumnClaims`: one claim per evaluation, including virtual columns. -/
def rawTableColumnClaims (evaluations : Array (Array EW × Array EW)) : Array ColumnClaimW :=
  (globalColumnBasesW.zip evaluations).flatMap fun (base, point, values) ↦
    values.zipIdx.map fun (value, column) ↦ ⟨base + column, point, value⟩

/-- The table claims stored by Rust, in their original order, without the `KECCAK` virtual words. -/
def tableColumnClaims (evaluations : Array (Array EW × Array EW)) : Array ColumnClaimW :=
  (rawTableColumnClaims evaluations).filter fun c ↦ !isVirtualColumn c.column

end NativeVm.Model
