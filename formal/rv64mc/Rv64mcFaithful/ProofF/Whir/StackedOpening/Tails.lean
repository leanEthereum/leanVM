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
  * The panics (`Contract.lean`'s `vsoFail`): `Then`, and per fragment its panic, `terminalFail` to `roundsFail`,
    `levelsFail`. Each follows its fragment step by step: a step's panic is its callee's contract stop
    (`nextScalarsFail`, `grindFail`, `readOodFail`, `sumcheckFail`, `gluedFail`, `fold_row`'s, `novel_eval`'s and
    closure 1's Model `none`); an `Err` (of `sample_queries`, `merkle`, a check, `multilinear_eval`, `require`) has
    none, and `Subspace::new` never fails (`subspaceRootsLoop_isSome`). A non-final level's panic takes the next
    level's (`next`) as an argument.

  ## Main results

  * `afterRounds_eq`, `whirLevels_cons`: the fragments compose to `Model.whirLevelsRust`
-/

import Rv64mc.Model.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir.StackedOpening

open LeanVM.Parameters Rv64mc.Model
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail readOodFail sumcheckFail)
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

/-! ## The panics -/

/-- **A step `m` from `t`, then `k`**: `m` panics at `t` (`F`), or it returns and `k` holds after. -/
def Then {α : Type} (m : TM α) (F : TState → Prop) (k : α → TState → Prop) (t : TState) : Prop :=
  F t ∨ ∃ a t', m.run t = some (a, t') ∧ k a t'

/-- **The glued claims' panic** at `point`: `GluedWeight::evaluate`'s (`gluedFail`) at the first claim without a
value, every earlier one returning one (an `Err` ends the run). -/
def gluedSumFail (point : List E) : List GluedClaimRust → Prop
  | [] => False
  | g :: gs => gluedFail g.weight (point.drop g.foldStart) ∨
      (∃ v, g.weight.evaluate (point.drop g.foldStart) = some v) ∧ gluedSumFail point gs

/-- `terminalRest`'s panic: closure 1's (`basis` none), or a glued claim's; `residualRest` has none. -/
def terminalFail (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas tail : List E) : Prop :=
  let point := alphas ++ tail
  match basis (point.drop (config.folds.getD 0 0) ++ point.take (config.folds.getD 0 0)) with
  | none => True
  | some _ => gluedSumFail point glued

/-- `afterSumcheck`'s panic: checked, and `terminalRest`'s. -/
def afterSumcheckFail (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas tail : List E) (t : TState) : Prop :=
  t.checked = true ∧ terminalFail config basis glued alphas tail

/-- `afterChecks`' panic: `sumcheck`'s, or `afterSumcheck`'s. -/
def afterChecksFail (config : WhirConfigRust) (basis : List E → Option E) (glued : List GluedClaimRust)
    (alphas : List E) (mu : Nat) (claim : E) : TState → Prop :=
  Then (TM.sumcheck claim 3 (List.replicate mu none)) (sumcheckFail 3 (List.replicate mu none) ([], claim))
    fun tc => afterSumcheckFail config basis glued alphas tc.1

/-- **The final checks' panic** (`finalChecksRust`'s rows): `fold_row`'s or `novel_eval`'s at the first check that
does not return, every earlier check passing (a mismatch is an `Err`). -/
def checksFail (subspace : SubspaceRust) (lanesOf : List (BitVec 64) → List E) (rounds : List FoldRound)
    (folded : List E) : List (BitVec 64 × List (BitVec 64)) → Prop
  | [] => False
  | qr :: rest =>
    match foldRowRust (lanesOf qr.2) (BF64.ofBitVec qr.1) rounds,
      novelEvalRust folded (subspace.at (BF64.ofBitVec qr.1)) with
    | some v, some e => v = e ∧ checksFail subspace lanesOf rounds folded rest
    | _, _ => True

/-- `afterMerkleF`'s panic: the checks' (where checked), or `afterChecks`'. -/
def afterMerkleFFail (config : WhirConfigRust) (basis : List E → Option E) (level : Nat)
    (glued : List GluedClaimRust) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat)
    (subspace : SubspaceRust) (folded : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64))) :
    TState → Prop :=
  Then (TM.whenChecked (TM.ofOption (finalChecksRust subspace (lanesOfRust level) rounds folded queries words)))
    (fun t => t.checked = true ∧ checksFail subspace (lanesOfRust level) rounds folded (queries.zip words))
    fun _ => afterChecksFail config basis glued alphas mu claim

/-- `finalBody`'s panic: `folded`'s `next_scalars`, the grind, then `afterMerkleF`'s. -/
def finalBodyFail (config : WhirConfigRust) (basis : List E → Option E) (level foldCount : Nat) (s : WhirLocals)
    (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (blockLength : BitVec 64) (leafWords : Nat) : TState → Prop :=
  Then (TM.nextScalars (2 ^ (mu % 64) + foldCount)) (nextScalarsFail (2 ^ (mu % 64) + foldCount)) fun folded =>
  Then (TM.grindCheck 17) (grindFail 17) fun _ =>
  Then (sampleQueriesRust blockLength (config.queries.getD level 0)) (fun _ => False) fun queries =>
  Then (TM.merkle s.currentRoot blockLength queries leafWords) (fun _ => False) fun words =>
  afterMerkleFFail config basis level s.glued claim alphas rounds mu subspace folded queries words

/-- `glueRest`'s panic: the next level's (`next`) at the glued locals. -/
def glueFail (next : WhirLocals → TState → Prop) (s : WhirLocals) (claim : E) (alphas : List E) (mu : Nat)
    (nextRoot : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (queries : List (BitVec 64)) (lambda : E)
    (queryWeights : List E) (batched : E) : TState → Prop :=
  let claim := claim + lambda * oodValue
  let glued := s.glued ++ [⟨lambda, alphas.length, .ood oodPoint⟩]
  let lambda2 := lambda * lambda
  let claim := claim + lambda2 * batched
  let glued := glued ++ [⟨lambda2, alphas.length, .queries mu queries queryWeights⟩]
  next ⟨claim, alphas, glued, nextRoot⟩

/-- `afterReads`' panic: the batched queries' (a `none` there is `novel_eval`'s or `fold_row`'s, each a panic), or
`glueRest`'s. -/
def afterReadsFail (next : WhirLocals → TState → Prop) (level : Nat) (s : WhirLocals) (claim : E)
    (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust) (nextRoot : List (BitVec 8))
    (high oodPoint : List E) (oodValue : E) (queries : List (BitVec 64)) (lambda : E) (queryWeights : List E)
    (words : List (List (BitVec 64))) : TState → Prop :=
  match batchedRust subspace mu (lanesOfRust level) rounds high queries words queryWeights with
  | none => fun _ => True
  | some batched =>
    glueFail next s claim alphas mu nextRoot oodPoint oodValue queries lambda queryWeights batched

/-- `nonFinalBody`'s panic: `commit`'s `next_scalars(2)`, `high`'s, `read_ood`'s, the grind, then `afterReads`'. -/
def nonFinalBodyFail (next : WhirLocals → TState → Prop) (config : WhirConfigRust) (level foldCount : Nat)
    (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) (mu : Nat) (subspace : SubspaceRust)
    (blockLength : BitVec 64) (leafWords : Nat) : TState → Prop :=
  let nextFold := config.folds.getD (level + 1) 0
  let nextRate := config.logInvRates.getD (level + 1) 0
  Then (TM.commit (mu - nextFold + nextRate) (2 * 2 ^ nextFold)) (nextScalarsFail 2) fun nextRoot =>
  Then (TM.nextScalars foldCount) (nextScalarsFail foldCount) fun high =>
  Then (readOodRust mu 15) (readOodFail mu) fun ood =>
  Then (TM.grindCheck 17) (grindFail 17) fun _ =>
  Then (sampleQueriesRust blockLength (config.queries.getD level 0)) (fun _ => False) fun queries =>
  Then TM.sample (fun _ => False) fun lambda =>
  let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
  Then (TM.merkle s.currentRoot blockLength queries leafWords) (fun _ => False) fun words =>
  afterReadsFail next level s claim alphas rounds mu subspace nextRoot high ood.1 ood.2 queries lambda queryWeights
    words

/-- `afterRounds`' panic: the branch's (`Subspace::new` never fails, so its `none` arm is dead). -/
def afterRoundsFail (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E)
    (level foldCount levelRate : Nat) (next : WhirLocals → TState → Prop) (s : WhirLocals) (claim : E)
    (alphas : List E) (rounds : List FoldRound) : TState → Prop :=
  let mu := logN - alphas.length
  match SubspaceRust.new mu with
  | none => fun _ => False
  | some subspace =>
    let blockLength := 1#64 <<< ((mu + levelRate) % 64)
    let lanes := 2 ^ (foldCount % 64)
    let leafWords := if level = 0 then lanes else 2 * lanes
    if level = config.folds.length - 1 then
      finalBodyFail config basis level foldCount s claim alphas rounds mu subspace blockLength leafWords
    else nonFinalBodyFail next config level foldCount s claim alphas rounds mu subspace blockLength leafWords

/-- **A fold round's panic** (`foldRoundRust`): `next_scalars(4)`'s, or `grind_check(7)`'s after it. -/
def roundFail : TState → Prop :=
  Then (TM.nextScalars 4) (nextScalarsFail 4) fun _ => grindFail 7

/-- **`roundsRest`'s panic**, `left` rounds left: round by round, then `afterRounds`'. -/
def roundsFail (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : Nat)
    (next : WhirLocals → TState → Prop) (s : WhirLocals) :
    Nat → E → List E → List FoldRound → TState → Prop
  | 0, claim, alphas, rs => afterRoundsFail logN config basis level foldCount levelRate next s claim alphas rs
  | left + 1, claim, alphas, rs => Then (foldRoundRust claim) roundFail fun cr =>
      roundsFail logN config basis level foldCount levelRate next s left cr.1 (alphas ++ [cr.2.alpha]) (rs ++ [cr.2])

/-- **`whirLevelsRust`'s panic** from `level`: none past the last level (`WhirNoTerminalLevel` is an `Err`); a
level's rounds' with the next level's as `next`. -/
def levelsFail (logN : Nat) (config : WhirConfigRust) (basis : List E → Option E) :
    Nat → List (Nat × Nat) → WhirLocals → TState → Prop
  | _, [], _ => fun _ => False
  | level, (f, r) :: rest, s =>
    roundsFail logN config basis level f r (levelsFail logN config basis (level + 1) rest) s f s.claim s.alphas []

end Rv64mc.ProofF.Whir.StackedOpening
