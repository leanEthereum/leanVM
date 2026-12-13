/-
  Guest.Functions.Whir.LevelSpec

  A level of `whirLevelsOpen`, split as the guest runs it: the fold rounds, then the level's
  claims, queries and glue (a non-final level) or its lane, queries and closing rounds (the
  final one).
-/

module

public import Guest.Functions.Whir.Split
import Iop.RoundByRound.Prog

/-!
# A level of `whirLevelsOpen` (V: `whirLevels`)

* `levelNext`: a non-final level after its folds: the next commitment, the high part, the OOD
  grind, point and value, the query grind, the positions and `λ`, the openings, the glue; `levelLast`: the final level after its folds.
* `whirLevelsOpen_next`, `whirLevelsOpen_last`: a level is its folds, then `levelNext` and the
  next level, or `levelLast`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Pcs.Verifier

@[expose] public section

/-- The opened rows' lanes in `eq_kernel` order (V: `whirLevels`' `lanesOf`). -/
def specLanes (index : ℕ) (row : List K) : List E :=
  if index = 0 then row.reverse.map ofK else extRow row

/-- A non-final level's batched query values (V: `whirLevels`' `batched`). -/
def levelBatched (mu index : ℕ) (rounds : List FoldRound) (high : List E) (queries : List ℕ)
    (words : List (List K)) (lam : E) : E :=
  sumE (List.zipWith (fun (query, row) queryWeight ↦
    queryWeight * (foldRow (specLanes index row) (K.ofBits query) rounds +
      novelEval high (subspaceAt mu (K.ofBits query)) *
        ofK ((subspaceAt mu (K.ofBits query)).getD mu 0)))
    (List.zip queries words) (powers lam queries.length))

/-- A non-final level after its folds (V: `whirLevels`, the `next :: _` arm): from the state `s`
and the rounds, up to the glued state. -/
def levelNext (logN index : ℕ) (level next : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) : VerifierProgram WhirState := do
  let mu := logN - s.alphas.length
  let depth := mu + level.logInvRate
  VerifierProgram.readCommitment (levelHeight mu next) (2 * 2 ^ next.fold) (2 * 2 ^ next.fold)
  let high ← VerifierProgram.readScalars level.fold
  VerifierProgram.grindProofOfWork Whir.oodGrindingBits
  let oodPoint ← VerifierProgram.sampleChallenges mu
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let lam ← VerifierProgram.sampleChallenge
  let words ← VerifierProgram.queryOpenings index queries
  return glueLevel s lam mu oodPoint oodValue queries (powers lam queries.length)
    (levelBatched mu index rounds high queries words lam)

/-- The final level after its folds (V: `whirLevels`, the `[]` arm), up to the terminal. -/
def levelLast (logN laneFolds index : ℕ) (level : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) : VerifierProgram WhirEnd := do
  let mu := logN - s.alphas.length
  let depth := mu + level.logInvRate
  let lanesOf : List K → List E := fun row ↦
    if index = 0 then row.reverse.map ofK else extRow row
  let folded ← VerifierProgram.readScalars (2 ^ mu + level.fold)
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let words ← VerifierProgram.queryOpenings index queries
  VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
    foldRow (lanesOf row) (K.ofBits query) rounds =
      novelEval folded (subspaceAt mu (K.ofBits query)))
  let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
  let point := s.alphas ++ tail
  let inner := s.glued.foldl
    (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart)) 0
  return ⟨point.drop laneFolds ++ point.take laneFolds, inner,
    multilinearEval (folded.take (2 ^ mu)) tail, claim⟩

/-- **A non-final level**: its folds, `levelNext`, then the next level. -/
theorem whirLevelsOpen_next (logN laneFolds index : ℕ) (level next : Whir.Level)
    (rest : List Whir.Level) (s : WhirState) :
    whirLevelsOpen logN laneFolds index (level :: next :: rest) s =
      (foldRounds level.fold s).bind fun p ↦
        (levelNext logN index level next p.1 p.2).bind fun s ↦
          whirLevelsOpen logN laneFolds (index + 1) (next :: rest) s := by
  rw [whirLevelsOpen]
  simp only [levelNext, levelBatched, specLanes, levelHeight, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The final level**: its folds, then `levelLast`. -/
theorem whirLevelsOpen_last (logN laneFolds index : ℕ) (level : Whir.Level) (s : WhirState) :
    whirLevelsOpen logN laneFolds index [level] s =
      (foldRounds level.fold s).bind fun p ↦ levelLast logN laneFolds index level p.1 p.2 := by
  rw [whirLevelsOpen]
  simp only [levelLast, VerifierProgram.bind_eq, VerifierProgram.pure_eq]

end
end LeanVM.Guest.Functions.Whir
