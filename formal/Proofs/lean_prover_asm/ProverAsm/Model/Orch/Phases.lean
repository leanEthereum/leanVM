module

public import Spec.Prover.Prove
public import ProverAsm.Model.Orch.Script

/-!
# The honest script's phases, split at the orchestration's samples

The orchestration samples `ξ` before the table sumcheck, the public input's challenge `r_pi`, and
the `KECCAK` table's word challenges before the Keccak reduction; in the honest script each sample
is inside a phase (`tablePhase`, `publicInputPhase`, `keccakPhase`). Here each such phase beside
its prover is the sample, then the rest of the phase beside the rest of its prover
(`alongside_tablePhase`, `alongside_publicInputPhase`, `alongside_keccakPhase`), the rest named
(`tableRest`, `publicClaimsAt`, `keccakRest`).
-/

namespace ProverAsm.Model.Orch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The table sumcheck -/

/-- The table prover after `ξ` (`tableFast`'s body). -/
def tableFastAfter (cols : Array (Array K)) (logs : List Nat) (bus : BusResult) (xi : E) :
    Script Unit :=
  let F0 := tableInit cols
  let terms := tableTermsOf xi bus
  let sigma := tableSigmas bus.point logs terms F0
  (sumcheckBy (tableRound bus.point logs terms sigma) (tableFold bus.point logs)
    (List.replicate (logs.foldl max 0) none) ⟨F0, Array.replicate 6 1, logs.foldl max 0⟩).bind
    fun r ↦ Script.sendList (tableEvals r.2)

/-- **The table phase after `ξ`**: the verifier's table sumcheck at `ξ`'s powers beside the
prover's rounds; each table's point and evaluations. -/
def tableRest (layout : Layout) (cols : Array (Array K)) (bus : BusResult) (xi : E) :
    Script (List (List E × List E)) :=
  Script.alongside
    (tableSumcheck layout.tableLogHeights bus.forms (powers xi nTrees) bus.point
      (dot (powers xi nTrees) bus.totals))
    (tableFastAfter cols layout.tableLogHeights bus xi)

theorem alongside_tablePhase (layout : Layout) (cols : Array (Array K)) (bus : BusResult) :
    Script.alongside (tablePhase layout bus) (tableFast cols layout.tableLogHeights bus) =
      Script.sampleE.bind (tableRest layout cols bus) := rfl

/-! ## The public input -/

/-- The public input's claims at the challenge `r` (`publicInputPhase`'s result). -/
def publicClaimsAt (layout : Layout) (publicInput : Digest256) (r : E) : List ColumnClaim :=
  let halves := digestHalves publicInput
  let publicLimbs := ([0, 1, 2] : List (Fin 3)).map fun limb ↦
    multilinearEval [ofK (halves.1.limb limb), ofK (halves.2.limb limb)] [r]
  let publicPoint := r :: List.replicate ((layout.placement memory0).variableCount - 1) 0
  List.zipWith (fun column value ↦ ⟨column, publicPoint, value⟩)
    [memory0, memory1, memory2] publicLimbs

theorem alongside_publicInputPhase (layout : Layout) (publicInput : Digest256) :
    Script.alongside (publicInputPhase layout publicInput) Script.sampleE =
      Script.sampleE.bind fun r ↦ .ret (publicClaimsAt layout publicInput r) := rfl

/-! ## The Keccak phase -/

/-- The `KECCAK` table's claims at the word challenges `zs` (`keccakClaims`' result), from the
table sumcheck's evaluations. -/
def keccakClaimsAt (evaluations : List (List E × List E)) (zs : List E) :
    (List E × E) × (List E × E) :=
  let values := (evaluations.getD opKeccak ([], [])).2
  let out := (List.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0
  let input := (List.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0
  let weights := eqKernel zs
  let outputWeights := weights.take keccakOutputWords
  let inputWeights := (weights.drop keccakInputBase).take keccakInputWords
  ((keccakOutputWeights outputWeights, dot outputWeights out),
    (inputWeights, dot inputWeights input))

/-- **The Keccak phase after the word challenges `zs`**: the verifier's reduction beside the
prover's, at the `KECCAK` table's point; the point on `q_keccak` and its slices. -/
def keccakRest (layout : Layout) (cols : Array (Array K)) (evaluations : List (List E × List E))
    (zs : List E) : Script (List E × List E) :=
  let τ := layout.tableLogHeights.getD opKeccak 0
  let point := (evaluations.getD opKeccak ([], [])).1
  let claims := keccakClaimsAt evaluations zs
  Script.alongside (verifyKeccak τ point claims.1 claims.2)
    (KeccakGkr.keccakProve (fun n ↦ (cols.getD qkeccak #[]).getD n 0) (τ - 4) point claims.1
      claims.2)

theorem alongside_keccakPhase (layout : Layout) (cols : Array (Array K))
    (evaluations : List (List E × List E)) :
    Script.alongside (keccakPhase layout evaluations)
        (KeccakGkr.keccakPhaseProve (layout.tableLogHeights.getD opKeccak 0) cols evaluations) =
      (Script.sampleN keccakWordBits).bind (keccakRest layout cols evaluations) := by
  unfold keccakPhase KeccakGkr.keccakPhaseProve keccakRest keccakClaimsAt
  generalize evaluations.getD opKeccak ([], []) = p
  obtain ⟨point, values⟩ := p
  show Script.alongside (((VerifierProgram.sampleChallenges keccakWordBits).bind fun zs ↦
      VerifierProgram.ret _).bind fun c ↦ _) ((Script.follow ((VerifierProgram.sampleChallenges
      keccakWordBits).bind fun zs ↦ VerifierProgram.ret _)).bind fun r ↦ _) = _
  rw [Script.vbind_assoc, Script.follow_sampleChallenges, Script.bind_assoc,
    Script.alongside_sampleChallenges]
  rfl

end

end ProverAsm.Model.Orch
