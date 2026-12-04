/-
  Rv64mcFaithful.ProofF.Walk.Obligations.SafeShapes

  **The layout facts `walk` owes its callees' preconditions on the soundness path**: track E's
  `PlacementsFitObligation` and `TsShapeObligation` (`Walk/Obligations/Safe.lean`) and track B's
  `VbbPreObligation` (`Bus/Obligations/Defs.lean`), each proved from `layoutOk` and `busDepth_le`
  (`LayoutColumns.lean`). The module imports no completeness module and no `BoolVerdict` obligation module.

  ## Main results

  * `placementsFit : PlacementsFitObligation`
  * `tsShape : TsShapeObligation`
  * `vbbPre : Bus.Obligations.VbbPreObligation`
-/

import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns
import Rv64mcFaithful.ProofF.Walk.Obligations.Safe
import Rv64mcFaithful.ProofF.Bus.Obligations.Defs
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs

namespace Rv64mc.ProofF.Walk.Obligations

open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.TableSumcheck (maxHeight)
open Rv64mc.ProofF.Layout (layoutOk busDepth_le buildLayoutRust_heights_le returns_bus)

/-! ## The proofs -/

/-- **Every placement fits the stack**: it has its column's size, at most `stack_log`. -/
theorem placementsFit : PlacementsFitObligation := by
  rintro n l ⟨lm, rows, hrows, hb⟩ i p hp
  have hl := layoutOk hb hrows
  exact (hl.place i p hp).trans_le (hl.le i)

private theorem foldl_max_le {d : Nat} : ∀ (xs : List Nat) (a : Nat), a ≤ d → (∀ x ∈ xs, x ≤ d) →
    xs.foldl max a ≤ d
  | [], _, ha, _ => ha
  | x :: xs, a, ha, h => foldl_max_le xs _ (max_le ha (h x (by simp))) fun y hy => h y (by simp [hy])

/-- **`table_sumcheck`'s layout bounds**: six heights for six tables, each at most the push side's depth (the bus
point's length) and at most `30`. -/
theorem tsShape : TsShapeObligation := by
  rintro n l bc t t' bus ⟨lm, rows, hrows, hb⟩ hbus
  have hl := layoutOk hb hrows
  obtain ⟨hp, -, -⟩ := returns_bus hl bc _ _ _ hbus
  obtain ⟨-, -, -, -, hd⟩ := busDepth_le hb hrows
  have hm := foldl_max_le l.tableLogHeights 0 (Nat.zero_le 30) (buildLayoutRust_heights_le hb)
  refine ⟨by rw [hl.heights, hl.tables]; rfl, foldl_max_le _ _ (Nat.zero_le _) fun x hx => hp ▸ hd x hx, ?_⟩
  unfold maxHeight
  simp only [GenF.Layouts.OptionE.byteSize]
  omega

/-- **`verify_bus_balance`'s depth conjuncts** (track B's `VbbPreObligation`). -/
theorem vbbPre : Bus.Obligations.VbbPreObligation := by
  intro len lm rows l hrows hb
  obtain ⟨h1, h2, h3, h4, -⟩ := busDepth_le hb hrows
  exact ⟨h1, h2, h3, h4⟩

/-! ## E's propositions -/

example : Rv64mc.ProofF.Walk.Obligations.PlacementsFitObligation := placementsFit
example : Rv64mc.ProofF.Walk.Obligations.TsShapeObligation := tsShape

/-- info: 'Rv64mc.ProofF.Walk.Obligations.placementsFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms placementsFit

/-- info: 'Rv64mc.ProofF.Walk.Obligations.tsShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tsShape

/-- info: 'Rv64mc.ProofF.Walk.Obligations.vbbPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vbbPre

end Rv64mc.ProofF.Walk.Obligations
