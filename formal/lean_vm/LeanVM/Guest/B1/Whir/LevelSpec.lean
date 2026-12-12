/-
  LeanVM.Guest.B1.Whir.LevelSpec

  A level of `whirLevelsOpen`, split as the guest runs it: the fold rounds, then the level's
  claims, queries and glue (a non-final level) or its lane, queries and closing rounds (the
  final one).
-/

module

public import LeanVM.Guest.B1.Whir.Split
import LeanVM.Protocol.Compile.Prog

/-!
# A level of `whirLevelsOpen` (V: `whirLevels`)

* `levelFolds`: a level's fold rounds, a plain degree-two sumcheck, their challenges the level's
  alphas; `levelNext`: a non-final level after its folds: the next commitment, the OOD point and
  value, the query grind, the positions and `λ`, the openings, the glue; `levelLast`: the final
  level after its folds.
* `whirLevelsOpen_next`, `whirLevelsOpen_last`: a level is its folds, then `levelNext` and the
  next level, or `levelLast`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The opened rows' lanes in `eq_kernel` order (V: `whirLevels`' `lanesOf`). -/
def specLanes (index : ℕ) (row : List K) : List E :=
  if index = 0 then row.reverse.map ofK else extRow row

/-- A level's fold rounds (V: `whirLevels`' first `sumcheck`): the state with the folded claim and
the alphas appended, and the alphas. -/
def levelFolds (fold : ℕ) (s : WhirState) : VerifierProgram (WhirState × List E) := do
  let (alphas, claim) ← sumcheck s.claim 3 (List.replicate fold none)
  return ({ s with claim := claim, alphas := s.alphas ++ alphas }, alphas)

/-- A non-final level's batched query values (V: `whirLevels`' `batched`). -/
def levelBatched (index : ℕ) (alphas : List E) (words : List (List K)) (lam : E) (n : ℕ) : E :=
  sumE (List.zipWith (fun row queryWeight ↦ queryWeight * foldRow (specLanes index row) alphas)
    words (powers lam n))

/-- A non-final level after its folds (V: `whirLevels`, the `next :: _` arm): from the state `s`
and the level's alphas, up to the glued state. -/
def levelNext (logN index : ℕ) (level next : Whir.Level) (s : WhirState) (alphas : List E) :
    VerifierProgram WhirState := do
  let mu := logN - s.alphas.length
  let depth := mu + level.logInvRate
  VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
  let oodPoint ← VerifierProgram.sampleChallenges mu
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let lam ← VerifierProgram.sampleChallenge
  let words ← VerifierProgram.queryOpenings index queries
  return glueLevel s lam mu oodPoint oodValue queries (powers lam queries.length)
    (levelBatched index alphas words lam queries.length)

/-- The final level after its folds (V: `whirLevels`, the `[]` arm), up to the terminal. -/
def levelLast (logN laneFolds index : ℕ) (level : Whir.Level) (s : WhirState) (alphas : List E) :
    VerifierProgram WhirEnd := do
  let mu := logN - s.alphas.length
  let depth := mu + level.logInvRate
  let folded ← VerifierProgram.readScalars (2 ^ mu)
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let words ← VerifierProgram.queryOpenings index queries
  VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
    foldRow (specLanes index row) alphas = novelEval folded (subspaceAt mu (K.ofBits query)))
  let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
  let point := s.alphas ++ tail
  let inner := s.glued.foldl
    (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart)) 0
  return ⟨point.drop laneFolds ++ point.take laneFolds, inner, multilinearEval folded tail, claim⟩

/-- **A non-final level**: its folds, `levelNext`, then the next level. -/
theorem whirLevelsOpen_next (logN laneFolds index : ℕ) (level next : Whir.Level)
    (rest : List Whir.Level) (s : WhirState) :
    whirLevelsOpen logN laneFolds index (level :: next :: rest) s =
      (levelFolds level.fold s).bind fun p ↦
        (levelNext logN index level next p.1 p.2).bind fun s ↦
          whirLevelsOpen logN laneFolds (index + 1) (next :: rest) s := by
  rw [whirLevelsOpen]
  simp only [levelFolds, levelNext, levelBatched, specLanes, levelHeight, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The final level**: its folds, then `levelLast`. -/
theorem whirLevelsOpen_last (logN laneFolds index : ℕ) (level : Whir.Level) (s : WhirState) :
    whirLevelsOpen logN laneFolds index [level] s =
      (levelFolds level.fold s).bind fun p ↦ levelLast logN laneFolds index level p.1 p.2 := by
  rw [whirLevelsOpen]
  simp only [levelFolds, levelLast, specLanes, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  rfl

end
end LeanVM.Guest.B1.Whir
