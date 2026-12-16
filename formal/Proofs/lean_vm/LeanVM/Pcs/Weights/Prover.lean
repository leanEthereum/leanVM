module

public import LeanVM.Pcs.Weights.State
public import Spec.Schemes.LeanPcsProver
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two

/-!
# The prover's weight tables are the verifier's weights

The honest prover of leanPCS holds each weight as a whole table in the weight order. This file
proves that its tables are the weights the verifier's state denotes (`WhirState.denote`,
`WhirState.denoteFolded`):

* `Prover.getD_laneWeights`: `laneWeights` cuts a weight of the message into the lane weights
  `Level.laneWeight`;
* `Prover.inputWeights_eq`: the weights of level `0` are those of `inputState`;
* `Prover.roundWeights` is the table the rounds of a level fold (`Prover.sumcheckRounds_eq`), and
  `Prover.sum_eqKernel_mul_roundWeights`: folded at `α`, it is the weight of `roundsState`;
* `Prover.messageWeight_eq`: the weight of the next message is that of `switchState`.
-/

set_option warningAsError false -- TODO(WP-W): remove with the last `sorry`

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile LeanVM.Prover Finset

namespace Prover

/-! ## The lane weights -/

theorem length_laneWeights (level : Level) (message : List E) :
    (laneWeights level message).length = 2 ^ level.fold := by
  sorry

theorem length_getD_laneWeights (level : Level) (message : List E) {u : ℕ}
    (hu : u < 2 ^ level.fold) : ((laneWeights level message).getD u []).length = level.laneLen := by
  sorry

/-- **`laneWeights` cuts a weight of the message into the lane weights**: cell `c` of lane `u`
weighs `Level.laneWeight`. -/
theorem getD_laneWeights (level : Level) (message : List E) {u c : ℕ} (hu : u < 2 ^ level.fold)
    (hc : c < level.laneLen) :
    ((laneWeights level message).getD u []).getD c 0 =
      level.laneWeight (fun t ↦ message.getD t 0) u c := by
  sorry

/-! ## Level `0` -/

/-- **The prover's weights of level `0` are the verifier's**: `inputWeights` cuts the weight that
`inputState` denotes into the lanes. -/
theorem inputWeights_eq {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n) :
    inputWeights level claims epsilon =
      laneWeights level ((List.range (2 ^ n)).map ((inputState claims epsilon).denote level)) := by
  sorry

/-! ## The rounds -/

/-- **The lane weights that the rounds of a level fold**: `ε W_u + sl_U(u, m)` on lane `u`, from
the claim weights `W_u`, with `sl_U(u, m)` zero outside the mask cells. -/
def roundWeights (level : Level) (weights : List (List E)) (epsilon : E) : List (List E) :=
  weights.zipIdx.map fun (weight, u) ↦
    let paddedMaskWeight := List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
      laneMaskWeight level u ++ List.replicate level.auxLen 0
    List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
      paddedMaskWeight

theorem sumcheckRounds_eq (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) :
    sumcheckRounds level lanes weightsOf = (do
      let maskStart := 2 ^ level.mainVars + level.seedLen
      let mask := fun lane : List E ↦ (lane.drop maskStart).take level.maskLen
      Script.sendE (sumE (lanes.zipIdx.map fun (lane, u) ↦
        dot (laneMaskWeight level u) (mask lane)))
      let epsilon ← Script.sampleE
      foldRoundsA level.fold (cellMajor (roundWeights level (weightsOf epsilon) epsilon))
        (cellMajor lanes)) := rfl

theorem length_roundWeights (level : Level) (weights : List (List E)) (epsilon : E) :
    (roundWeights level weights epsilon).length = weights.length := by
  sorry

/-- Cell `c` of lane `u` of `roundWeights` on the lane weights of a message weight `W`:
`ε W_u[c] + sl_U(u, m)[c]`. -/
theorem getD_roundWeights (level : Level) (hmask : level.MaskOK) (message : List E) (epsilon : E)
    {u c : ℕ} (hu : u < 2 ^ level.fold) (hc : c < level.laneLen) :
    ((roundWeights level (laneWeights level message) epsilon).getD u []).getD c 0 =
      epsilon * level.laneWeight (fun t ↦ message.getD t 0) u c +
        level.maskCell (sumE (selectorPoint u level.fold)) c := by
  sorry

theorem length_getD_roundWeights (level : Level) (hmask : level.MaskOK) (message : List E)
    (epsilon : E) {u : ℕ} (hu : u < 2 ^ level.fold) :
    ((roundWeights level (laneWeights level message) epsilon).getD u []).length =
      level.laneLen := by
  sorry

/-- **The prover's weights of the rounds, folded at `α`, are the verifier's weight after the
rounds**, when the message weight `message` is the weight the state denotes before them. -/
theorem sum_eqKernel_mul_roundWeights {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.Before n level) (hmask : level.MaskOK) (epsilon : E) {alphas : List E}
    (halphas : alphas.length = level.fold) (claim : E) {message : List E}
    (hmessage : ∀ t < (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold,
      message.getD t 0 = s.denote level t) {c : ℕ} (hc : c < level.laneLen) :
    ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 *
        ((roundWeights level (laneWeights level message) epsilon).getD u []).getD c 0 =
      (roundsState level s epsilon alphas claim).denoteFolded level c := by
  sorry

/-! ## The code switch -/

/-- **The prover's weight of the next message is the verifier's**: `messageWeight` on the weight
that the state denotes after the rounds is the weight that `switchState` denotes. -/
theorem messageWeight_eq {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) :
    messageWeight level ((List.range level.laneLen).map (s.denoteFolded level)) oodPoint betas lam
        queries =
      (List.range (level.laneLen + level.padLen)).map
        ((switchState level s oodPoint betas lam queries claim).denote next) := by
  sorry

end Prover

end LeanPcs

end
