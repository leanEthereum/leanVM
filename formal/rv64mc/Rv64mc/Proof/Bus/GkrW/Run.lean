/-
  Rv64mc.Proof.Bus.GkrW.Run

  `Model.verifyGkrRust` as the code runs it: the two roots, then the layer loop (`gkrLoopRust`) one layer at a time,
  each layer split at the code's cuts: after the combiner (`afterSample`), after `sumcheck` (`afterSumcheck`), after
  the children (`afterChildren`). The functional proof of `verify_gkr_grand_products` carries, at each cut, the
  final answer as the rest of the run from the current transcript state.

  ## Main definitions

  * `finR`, `stepOf`, `afterChildren`, `afterSumcheck`, `afterSample`

  ## Main results

  * `verifyGkr_run`, `gkrLoop_zero`, `gkrLoop_pos`, `gkrStep_eq`
-/

import Rv64mc.Model.Bus

namespace Rv64mc.Proof.Bus.GkrW

open Rv64mc.Model LeanVM.Parameters

/-- The result of `verifyGkrRust` from the loop's: the count root, the point, the values. -/
def finR (c : E) (o : Option ((List E × List E) × TState)) : Option ((E × List E × List E) × TState) :=
  o.map fun r => ((c, r.1.2, r.1.1), r.2)

/-- The step of layer `layer`: `1` when odd, else `2`. -/
def stepOf (layer : ℕ) : ℕ := if layer % 2 = 1 then 1 else 2

/-- A layer after its children: the products' check, the second grind, the samples, the values. -/
def afterChildren (layer : ℕ) (combiner claim : E) (x : List E) (children : List (List E)) :
    TM (List E × List E) := do
  TM.whenChecked (TM.require
    (claim = polyEvalRust (children.map fun child ↦ child.foldl (· * ·) 1) combiner))
  TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (stepOf layer <<< (if layer == stepOf layer then 1 else 0))))
  let y ← TM.samples (stepOf layer)
  let values ← TM.ofOption (children.mapM fun child ↦ multilinearEvalRust child y)
  Pure.pure (values, y ++ x)

/-- A layer after `sumcheck`: the three children, then `afterChildren`. -/
def afterSumcheck (layer : ℕ) (combiner claim : E) (x : List E) : TM (List E × List E) := do
  let child0 ← TM.nextScalars (1 <<< stepOf layer)
  let child1 ← TM.nextScalars (1 <<< stepOf layer)
  let child2 ← TM.nextScalars (1 <<< stepOf layer)
  afterChildren layer combiner claim x [child0, child1, child2]

/-- A layer after the combiner: the claim, `sumcheck`, then `afterSumcheck`. -/
def afterSample (layer : ℕ) (values point : List E) (combiner : E) : TM (List E × List E) := do
  let (x, claim) ← TM.sumcheck (polyEvalRust values combiner) ((1 <<< stepOf layer) + 1) (point.map some)
  afterSumcheck layer combiner claim x

theorem gkrStep_eq (layer : ℕ) (values point : List E) :
    gkrStepRust layer values point = (do
      TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (3 - 1)))
      let combiner ← TM.sample
      afterSample layer values point combiner) := rfl

theorem gkrLoop_zero (values point : List E) (t : TState) :
    (gkrLoopRust 0 values point).run t = some ((values, point), t) := by
  rw [gkrLoopRust]; rfl

theorem gkrLoop_pos {layer : ℕ} (h : 0 < layer) (values point : List E) (t : TState) :
    (gkrLoopRust layer values point).run t =
      ((gkrStepRust layer values point).run t).bind fun r ↦
        (gkrLoopRust (layer - stepOf layer) r.1.1 r.1.2).run r.2 := by
  rw [gkrLoopRust, dite_eq_left_iff.mpr (fun h' => absurd h h')]
  simp only [StateT.run, bind, StateT.bind, stepOf]

theorem verifyGkr_run (depth : ℕ) (t : TState) :
    (verifyGkrRust depth).run t =
      (TM.nextScalar.run t).bind fun r1 ↦ (TM.nextScalar.run r1.2).bind fun r2 ↦
        finR r2.1 ((gkrLoopRust depth [r1.1, r1.1, r2.1] []).run r2.2) := by
  simp only [verifyGkrRust, StateT.run, bind, StateT.bind, finR]
  cases h1 : TM.nextScalar t with
  | none => rfl
  | some r1 =>
    cases h2 : TM.nextScalar r1.2 with
    | none => simp only [Option.bind_some, h2, Option.bind_none]
    | some r2 =>
      simp only [Option.bind_some, h2]
      cases gkrLoopRust depth [r1.1, r1.1, r2.1] [] r2.2 <;> rfl

end Rv64mc.Proof.Bus.GkrW
