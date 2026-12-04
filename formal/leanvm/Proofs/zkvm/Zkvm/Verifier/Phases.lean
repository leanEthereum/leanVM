/-
  Zkvm.Verifier.Phases

  The verifier's phases in normal form: each phase's spec lemma, which the proofs about the phase
  rewrite with instead of unfolding it.
-/

module

public import Pcs.Verifier.Phases
import Iop.RoundByRound.Prog
public import Zkvm.Statement.Verifier.Lib
public import ArkLib.OracleReduction.OracleInterface
public import CompPoly.Multilinear.Basic
public import VCVio.OracleComp.Constructions.SampleableType
public import Snark.Piop.Field
public import Pcs.Statement.Scheme

/-!
# The phases, in normal form

The normal forms (`Pcs/Verifier/Phases.lean`, `phase_nf`) of leanVM's own phases; the proofs about
a phase (each family's lemma: `allRet_*`, `costs_*`, `moves_*`, `reads_*`, `noOpen_*`, the `*Pure`
runs) rewrite with the `_eq` lemma and read the spec. The stack's root and out-of-domain sample
(step 2), ring switching and the stacked opening (step 7) are the scheme's
(`Pcs/Verifier/Phases.lean`).

* step 1, `readAnnouncedSizes`: `readScalars`, then `sizesOf` (`readAnnouncedSizes_eq`, `SizesSpec`);
* step 5, `publicInputPhase`: the challenge, then `publicClaimsOf` (`publicInputPhase_eq`).

The bus (`verifyBusBalance`), the table sumcheck (`tablePhase`) and the Keccak reduction
(`keccakPhase`) call sub-protocols between their checks and are not in normal form yet.
-/

namespace LeanVM.Protocol.Verifier

open Common

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop Common.KeccakHash
  Common.Parameters

@[expose] public section

/-! ## Step 1: the announced sizes -/

/-- **What `readAnnouncedSizes` makes of the scalars it read**: its checks, in its order, and the
layout and rate it returns. -/
def sizesOf (bytecode : List K) (announced : List E) : Option (Layout × ℕ) :=
  if (announced.all fun value ↦ value.limb 1 = 0) then
    let logMemory := kToNat ((announced.headD 0).limb 0)
    let tableRows := ((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)
    let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
    if 1 ≤ logInverseRate ∧ logInverseRate ≤ 4 then
      (buildLayout bytecode logMemory tableRows).bind fun layout ↦
        if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
          some (layout, logInverseRate)
        else none
    else none
  else none

/-- **`readAnnouncedSizes`, normal form**: its reads, then its checks (`sizesOf`). -/
theorem readAnnouncedSizes_eq (bytecode : List K) :
    readAnnouncedSizes bytecode = VerifierProgram.readScalars (2 + tables.length) >>= fun announced ↦
      liftOption (sizesOf bytecode announced) := by
  unfold readAnnouncedSizes
  phase_nf

/-- What a value `readAnnouncedSizes` returns satisfies, of the scalars it read. -/
structure SizesSpec (bytecode : List K) (announced : List E) (x : Layout × ℕ) : Prop where
  limbs : announced.all fun value ↦ value.limb 1 = 0
  rate_ge : 1 ≤ x.2
  rate_le : x.2 ≤ 4
  rate : x.2 = kToNat ((announced.getLastD 0).limb 0)
  layout : buildLayout bytecode (kToNat ((announced.headD 0).limb 0))
    (((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)) = some x.1
  stack_ge : Whir.minLogStack ≤ x.1.stackLog
  stack_le : x.1.stackLog ≤ Whir.maxLogStack

theorem sizesOf_spec {bytecode : List K} {announced : List E} {x : Layout × ℕ}
    (h : sizesOf bytecode announced = some x) : SizesSpec bytecode announced x := by
  simp only [sizesOf, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨h1, h2, layout, hb, h3, rfl⟩ := h
  exact ⟨h1, h2.1, h2.2, rfl, hb, h3.1, h3.2⟩

/-! ## Step 5: the public input -/

/-- The public input's claims at the challenge. -/
def publicClaims (layout : Layout) (publicInput : Digest256) (publicChallenge : E) : List ColumnClaim :=
  let halves := digestHalves publicInput
  let publicLimbs := ([0, 1] : List (Fin 2)).map fun limb ↦
    multilinearEval [ofK (halves.1.limb limb), ofK (halves.2.limb limb)] [publicChallenge]
  let publicPoint := publicChallenge ::
    List.replicate ((layout.placement memory0).variableCount - 1) 0
  List.zipWith (fun column value ↦ ⟨column, publicPoint, value⟩) [memory0, memory1] publicLimbs

/-- What `publicInputPhase` makes of its challenge. -/
def publicClaimsOf (layout : Layout) (publicInput : Digest256) (publicChallenge : E) :
    Option (List ColumnClaim) :=
  some (publicClaims layout publicInput publicChallenge)

theorem publicClaimsOf_spec {layout : Layout} {publicInput : Digest256} {c : E} {cl : List ColumnClaim}
    (h : publicClaimsOf layout publicInput c = some cl) : cl = publicClaims layout publicInput c := by
  simp only [publicClaimsOf, Option.some.injEq] at h
  exact h.symm

/-- **`publicInputPhase`, normal form**: the challenge, then `publicClaimsOf`. -/
theorem publicInputPhase_eq (layout : Layout) (publicInput : Digest256) :
    publicInputPhase layout publicInput = VerifierProgram.sampleChallenge >>= fun c ↦
      liftOption (publicClaimsOf layout publicInput c) := by
  unfold publicInputPhase
  phase_nf

end
end LeanVM.Protocol.Verifier
