module

public import ProverAsm.Model.Whir.StackOpen.Terms

/-!
# The stacked opening

`open_batch_mixed_whir_stacked` (`crates/prover/pcs/src/stack_open.rs`): the ring-switched claims
on `q_keccak` and the point claims on the stack in one WHIR run. It samples the ring switch's
shared map (`sample_map_challenges`, `f` then `g`) and its coordinate weights
(`build_coordinate_weights`, `Φ` of each coordinate basis element), then one batching challenge
`λ` whose powers the rings take first and the point claims after; each ring claim becomes its
target and its weight `λ_i·Φ` (`prove_finish_deferred`); the opening's target is their sum and
the point claims' `λ_c·value`, and its weight the terms `initial_basis` builds, over lanes of
`2^(logN - folds[0])` words. The recursive prover (`recursive_prover_with_prepared_basis`) is a
parameter.

The ring switch's functions are held by their meanings: `apply_map` as the specification's
`ringPhi`, `transpose_s_hat` as `transposeSHat`. A ring claim carries its `s_hat_v`, as leanVM's
caller passes it (`prove_prepare` with `Some`); the asserts on the claims' shapes are not
modeled.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `RingSwitchClaim`: the suffix point and the 64 slice values `s_hat_v`. -/
structure RingSwitchClaim where
  suffixPoint : List E
  sHatV : Array E

/-- `RingSwitchOpen`: `q_keccak`'s offset in the stack and its claims. -/
structure RingSwitchOpen where
  offset : Nat
  claims : List RingSwitchClaim

/-- `build_coordinate_weights`: `Φ(basis_w)` for each coordinate `w`, `Φ` of the map's challenges,
`f` the first eight, `g` the last. -/
def buildCoordinateWeights (challenges : List E) : Array E :=
  Array.ofFn (n := degreeE) fun w ↦
    ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) (coordinateBasis w.val)

/-- `prove_finish_deferred`: `λ·Σ_w s_hat_u[w]·weights[w]`, and the weight `λ·Φ` at the claim's
point. -/
def proveFinishDeferred (claim : RingSwitchClaim) (weights : Array E) (lambda : E) : E × RingWeight :=
  let sHatU := transposeSHat claim.sHatV
  let claimValue := (List.range degreeE).foldl
    (fun acc w ↦ acc + ofK (sHatU.getD w 0) * weights.getD w 0) 0
  (lambda * claimValue, ⟨weights.map (lambda * ·), claim.suffixPoint⟩)

/-- **`open_batch_mixed_whir_stacked`**, the recursive prover `recursive` given the basis and the
target, `folds0` the WHIR configuration's first fold. -/
def openBatchMixedWhirStacked (recursive : InitialBasis → E → Script Unit) (logN folds0 : Nat)
    (stack : Array K) (points : List PointClaim) (ring : RingSwitchOpen) : Script Unit :=
  (Script.sampleN (2 * ringMapWidth)).bind fun challenges ↦
  let weights := buildCoordinateWeights challenges
  Script.sampleE.bind fun lambda ↦
  let lambdas := powers lambda (ring.claims.length + points.length)
  let lambdasRs := lambdas.take ring.claims.length
  let lambdasPd := lambdas.drop ring.claims.length
  let outputs := (List.zip ring.claims lambdasRs).map fun cl ↦ proveFinishDeferred cl.1 weights cl.2
  let target := (outputs.map (·.1)).foldl (· + ·) 0 +
    (List.zip points lambdasPd).foldl (fun acc cl ↦ acc + cl.2 * cl.1.value) 0
  let basis := initialBasis stack logN (logN - folds0) points lambdasPd ring.offset (outputs.map (·.2))
  recursive basis target

end ProverAsm.Model.Whir.StackOpen

end
