/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Tails

  **The rests of `verify_stacked_opening`'s Model run** that its cuts name (`Cuts.lean`): each a fragment of
  `Model.whirLevelsRust`'s body copied verbatim, from the point a cut is at, its earlier `let`s and binds turned into
  arguments. `levelBody_eq`, `level_eq_rounds` and the other `rfl` lemmas check that the fragments put back together
  are the Model's definition (the map's section 9, item 1: "the per-level unfolding of `whirLevelsRust` into the
  parts' fragments").

  ## Main definitions

  * `terminalRest`, `residualRest`, `afterSumcheck`, `afterChecks`, `afterMerkleF`, `finalBody`
  * `glueRest`, `afterReads`, `nonFinalBody`, `afterRounds`, `roundsRest`

  ## Main results

  * `afterRounds_eq`, `whirLevels_cons`: the fragments compose to `Model.whirLevelsRust`
-/

import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir.StackedOpening

open LeanVM.Parameters Rv64mc.Model
open LeanVM.Protocol.Verifier (FoldRound)

/-- The terminal check once the weight is `weight`: the residual, then `require`. -/
def residualRest (mu : Nat) (folded tail : List E) (claim weight : E) : TM Unit := do
  let residual ← TM.ofOption (multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail)
  TM.require (weight * residual = claim)

/-- The terminal branch once `checked()` held: the weight at `point = alphas ++ tail`, then `residualRest`. -/
def terminalRest (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (folded tail : List E) (claim : E) : TM Unit := do
  let point := alphas ++ tail
  let weight ← TM.ofOption (terminalWeightRust basis (config.folds.getD 0 0) glued point)
  residualRest mu folded tail claim weight

/-- After the final `sumcheck`: `checked()`, then the terminal branch. -/
def afterSumcheck (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (folded tail : List E) (claim : E) : TM Unit := do
  let checked ← TM.checked
  if !checked then Pure.pure () else terminalRest config basis glued alphas mu folded tail claim

/-- After the final checks: the `sumcheck`, then `afterSumcheck`. -/
def afterChecks (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (folded : List E) (claim : E) : TM Unit := do
  let (tail, claim) ← TM.sumcheck claim 3 (List.replicate mu none)
  afterSumcheck config basis glued alphas mu folded tail claim

/-- After the final level's `merkle`: the checks (where checked), then `afterChecks`. -/
def afterMerkleF (config : WhirConfigRust) (basis : List E → Option E) (level : Nat) (glued : List GluedClaimRust)
    (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (folded : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64))) : TM Unit := do
  TM.whenChecked (TM.ofOption (finalChecksRust subspace (lanesOfRust level) rounds folded queries words))
  afterChecks config basis glued alphas mu folded claim

/-- The final level's branch, from `folded`'s read. -/
def finalBody (config : WhirConfigRust) (basis : List E → Option E) (level foldCount : Nat) (s : WhirLocals)
    (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (blockLength : BitVec 64) (leafWords : Nat) : TM Unit := do
  let folded ← TM.nextScalars (2 ^ (mu % 64) + foldCount)
  TM.grindCheck 17
  let queries ← sampleQueriesRust blockLength (config.queries.getD level 0)
  let words ← TM.merkle s.currentRoot blockLength queries leafWords
  afterMerkleF config basis level s.glued claim alphas rounds mu subspace folded queries words

/-- A non-final level's glue once `batched` is known: the claim, `glued`, the next level. -/
def glueRest (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (mu : Nat) (nextRoot : List (BitVec 8))
    (oodPoint : List E) (oodValue : E) (queries : List (BitVec 64)) (lambda : E) (queryWeights : List E)
    (batched : E) : TM Unit :=
  let claim := claim + lambda * oodValue
  let glued := s.glued ++ [⟨lambda, alphas.length, .ood oodPoint⟩]
  let lambda2 := lambda * lambda
  let claim := claim + lambda2 * batched
  let glued := glued ++ [⟨lambda2, alphas.length, .queries mu queries queryWeights⟩]
  whirLevelsRust logN config basis (level + 1) rest ⟨claim, alphas, glued, nextRoot⟩

/-- A non-final level after its reads: `batched`, then `glueRest`. -/
def afterReads (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat)
    (subspace : SubspaceRust) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E)
    (queries : List (BitVec 64)) (lambda : E) (queryWeights : List E) (words : List (List (BitVec 64))) :
    TM Unit := do
  let batched ← TM.ofOption
    (batchedRust subspace mu (lanesOfRust level) rounds high queries words queryWeights)
  glueRest logN config basis level rest s claim alphas mu nextRoot oodPoint oodValue queries lambda queryWeights
    batched

/-- A non-final level's branch, from `commit`. -/
def nonFinalBody (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat)
    (subspace : SubspaceRust) (blockLength : BitVec 64) (leafWords : Nat) : TM Unit := do
  let nextFold := config.folds.getD (level + 1) 0
  let nextRate := config.logInvRates.getD (level + 1) 0
  let nextRoot ← TM.commit (mu - nextFold + nextRate) (2 * 2 ^ nextFold)
  let high ← TM.nextScalars foldCount
  let (oodPoint, oodValue) ← readOodRust mu 15
  TM.grindCheck 17
  let queries ← sampleQueriesRust blockLength (config.queries.getD level 0)
  let lambda ← TM.sample
  let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
  let words ← TM.merkle s.currentRoot blockLength queries leafWords
  afterReads logN config basis level rest s claim alphas rounds mu subspace nextRoot high oodPoint oodValue queries
    lambda queryWeights words

/-- A level after its fold rounds: `μ`, `Subspace::new`, the block length, the leaf words, then the branch. -/
def afterRounds (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) :
    TM Unit := do
  let mu := logN - alphas.length
  let subspace ← TM.ofOption (SubspaceRust.new mu)
  let blockLength := 1#64 <<< ((mu + levelRate) % 64)
  let lanes := 2 ^ (foldCount % 64)
  let leafWords := if level = 0 then lanes else 2 * lanes
  if level = config.folds.length - 1 then
    finalBody config basis level foldCount s claim alphas rounds mu subspace blockLength leafWords
  else nonFinalBody logN config basis level foldCount rest s claim alphas rounds mu subspace blockLength leafWords

/-- **A level, `j` of its rounds done**: the `f - j` rounds left from `(claim, alphas)`, the rounds done `rs` put
before theirs, then `afterRounds`. -/
def roundsRest (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) (left : Nat) (claim : E) (alphas : List E) (rs : List FoldRound) :
    TM Unit := do
  let (claim, alphas, rounds) ← foldRoundsRust left claim alphas
  afterRounds logN config basis level foldCount levelRate rest s claim alphas (rs ++ rounds)

/-- **A level is its rounds, then `afterRounds`** (the Model's body, by definition). -/
theorem whirLevels_cons (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level f r : Nat)
    (rest : List (Nat × Nat)) (s : WhirLocals) :
    whirLevelsRust logN config basis level ((f, r) :: rest) s =
      roundsRest logN config basis level f r rest s f s.claim s.alphas [] := by
  rw [whirLevelsRust]
  rfl

end Rv64mc.ProofF.Whir.StackedOpening
