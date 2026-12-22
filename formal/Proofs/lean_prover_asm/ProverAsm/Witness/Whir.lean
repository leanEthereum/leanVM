module

public import Bridge.ProverAsm.Statement.Whir.X64
public import ProverAsm.Model.Whir.StackOpen.Full
public import ProverAsm.Model.Witness.Columns.Witness

/-!
# The opening's statements are the model's

The trusted contracts of the ring switch and the opening (`ProverAsm.Statement.Whir.X64`) state
their results on the specification; the package's (`ProverAsm.Contract.Whir`) on the Rust-shaped
model. These are the equalities that join them:

- `coordinateWeights_eq`: the ring switch's coordinate weights are the model's
  `buildCoordinateWeights`.
- `pointOf_eq`, `sliced_iff`: the statement's point claims and their shapes are the model's
  (`toPoint`, `Sliced` of a claim that is not the ring claim).
- `openingScript_eq`: the specification's ring switch and opening (`openingScript`) is the model's
  `open_batch_mixed_whir_stacked` with its recursive prover, `recursiveOf`, on any thread count and
  any glue chunk sizes (the projection's meaning, `ProjectSpec`, which `Terms::project`'s package
  contract states, proved of the model's bases by `basisOf_projectSpec`).

`induce_basis_auto`'s result, `queryTableA`, is the model's by `Induce.induceBasisAuto_eq`.

- `stackLanes_eq`: the stack the prover opens, the witness build's committed words `w.q`
  (`Witness::q`, `build_witness`), is the layout's `stackLanes` whole lanes, so
  `open_batch_mixed_whir_stacked`'s hypothesis `layout.stackLanes = nLanes` holds of it.
-/

public section

namespace ProverAsm.Witness.Whir

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier ProverAsm.Statement.Whir
open ProverAsm.Model.Whir.StackOpen

/-- **The stack the prover opens has the layout's committed lanes**: the witness build's committed
words, `stackLanes <<< (stackLog - 6)` of them (`build_witness`), are `stackLanes` lanes of
`2^(stackLog - 6)` words. -/
theorem stackLanes_eq {L : LeanVM.Protocol.Verifier.Layout} {w : Model.Witness.Columns.StackWitness}
    (hq : w.q.size = L.stackLanes <<< (L.stackLog - 6)) :
    w.q.toList.length / 2 ^ (L.stackLog - 6) = L.stackLanes := by
  rw [Array.length_toList, hq, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- The coordinate basis element is the model's. -/
theorem coordinateBasisE_eq (w : Nat) : coordinateBasisE w = coordinateBasis w := rfl

/-- **The ring switch's coordinate weights are the model's.** -/
theorem coordinateWeights_eq (ch : List E) :
    coordinateWeights ch = (buildCoordinateWeights ch).toList := by
  unfold coordinateWeights buildCoordinateWeights
  rw [Array.toList_ofFn]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_ofFn]; rfl
  · intro i _ _
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

/-- A statement's point claim is the model's, its fields in order. -/
theorem pointOf_eq (μ : Nat) (d : ClaimDesc) (hd : Statement.Whir.Sliced μ d) :
    pointOf μ d = ⟨(toPoint μ d).offset, (toPoint μ d).lowPoint, (toPoint μ d).value⟩ := by
  cases d with
  | ring => exact hd.elim
  | column => rfl
  | ood => rfl

/-- **The statement's claim shapes are the model's**, for a claim that is not the ring claim. -/
theorem sliced_iff (μ : Nat) (d : ClaimDesc) :
    Statement.Whir.Sliced μ d ↔ Model.Whir.StackOpen.Sliced μ d ∧ isRing d = false := by
  cases d <;> simp [Statement.Whir.Sliced, Model.Whir.StackOpen.Sliced, isRing]

/-- `q_keccak`'s block is the model's ring offset. -/
theorem ringBlock_eq (μ : Nat) (layout : LeanVM.Protocol.Verifier.Layout) : ringBlock μ layout = ringOffset μ layout := rfl

/-- **The specification's ring switch and opening is the model's stacked opening** with its
recursive prover `recursiveOf`, on `threads` threads and any glue chunk sizes, the ring claim at
`q_keccak`'s block with the slices `sHat`, the column and out-of-domain claims at their blocks. -/
theorem openingScript_eq (config : List Whir.Level) (μ ρ threads nLanes : Nat) (chunkOf : Nat → Nat)
    (hlad : Whir.ladder μ ρ = some config) (h6 : 6 ≤ μ) (stack : Array K) (nL : Nat)
    (hs : stack.size = nL * 2 ^ (μ - 6)) (hnL : nL ≤ 2 ^ 6) (layout : LeanVM.Protocol.Verifier.Layout)
    (point slices : List E) (sHat : Array E)
    (hpt : point.length = (layout.placement qkeccak).variableCount)
    (hpv : (layout.placement qkeccak).variableCount ≤ μ)
    (rest : List ClaimDesc) (hrest : ∀ d ∈ rest, Statement.Whir.Sliced μ d) :
    openingScript μ ρ stack layout point slices rest =
      openBatchMixedWhirStacked (recursiveOf config μ threads nLanes chunkOf stack) μ Whir.initialFold
        stack (rest.map (toPoint μ)) ⟨ringBlock μ layout, [⟨point, sHat⟩]⟩ :=
  (stackedOpening_eq config μ ρ threads nLanes chunkOf hlad h6 stack nL hs hnL layout point slices sHat
    hpt hpv rest (fun d hd ↦ (sliced_iff μ d).1 (hrest d hd))).symm

end ProverAsm.Witness.Whir

end
