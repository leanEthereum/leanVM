module

public import NativeVm.Equiv.LayoutSpec
public import NativeVm.Equiv.Transcript
public import NativeVm.Model.PublicInput
public import Statement.Verifier.Lib

/-!
# Phase 5: the public input

`Sim.publicInputPhase`: the model's `publicInputPhase` simulates the statement's on the layout read
as the statement's (`LayoutW.toSpec`) and the same digest; the claims are the statement's through
`ColumnClaimW.toSpec`. The public input's halves are `digestHalves`' limbs, each limb's line
evaluated by `toE_multilinearEval`.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

/-- `Layout.placement`. -/
theorem _root_.NativeVm.Model.LayoutW.placement_toSpec (layout : LayoutW)
    (bytecode : List LeanVM.Parameters.K) (column : ℕ) :
    layout.placement column = (layout.toSpec bytecode).placement column := by
  simp [LayoutW.placement, Verifier.Layout.placement, LayoutW.toSpec, List.getD_eq_getElem?_getD]

/-- **Phase 5** (`publicInputPhase`): the three memory columns' claims. -/
theorem Sim.publicInputPhase (layout : LayoutW) (bytecode : List LeanVM.Parameters.K)
    (publicInput : Vector UInt64 4) :
    Sim (Model.publicInputPhase layout publicInput)
      (Verifier.publicInputPhase (layout.toSpec bytecode) publicInput)
      (fun a b ↦ a.toList.map ColumnClaimW.toSpec = b) := by
  unfold Model.publicInputPhase Verifier.publicInputPhase
  refine Sim.bind Sim.sampleChallenge fun c c' hc ↦ Sim.pure ?_
  subst hc
  have zeroLine (r : E) : Verifier.multilinearEval [0, 0] [r] = 0 := by
    simp [Verifier.multilinearEval, Verifier.foldPairs]
  simp [ColumnClaimW.toSpec, toE_multilinearEval, LayoutW.placement_toSpec layout bytecode,
    KeccakHash.digestHalves, zeroLine, Verifier.memory0, Verifier.memory1, Verifier.memory2]

end NativeVm.Equiv
