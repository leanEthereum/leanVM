/-
  LeanVM.Guest.Pcs.Split

  leanPCS's opening split at its terminal check: `whirOpen`, then the terminal's check.
-/

module

import LeanVM.Protocol.Compile.Prog
public import LeanVM.Guest.B1.Whir.Split
public import Spec.Schemes.LeanPcsVerifier

/-!
# `LeanPcs.verifyWhir`, split at its terminal

The sibling of `LeanVM.Guest.B1.Whir.Split` for leanPCS's levels, whose fold rounds grind
(`foldRounds`) and whose program returns the fold challenges.

* `OpenEnd`: what the opening leaves for its terminal, the stock `WhirEnd` and the fold
  challenges;
* `whirLevelsOpen`, `whirOpen`: `whirLevels` and `verifyWhir` without the final `require`,
  returning what the terminal reads (the final level's query checks stay); `whirOpen` also returns
  the batching challenge `ε`;
* `whirLevels_split`, **`verifyWhir_split`**: `verifyWhir` is `whirOpen`, then the terminal's check
  `WhirEnd.Accepts` at the weight `eq(point, ·) + ε eq(oodPoint, ·)`, then the fold challenges.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (WhirEnd foldl_add_shift prog_bind_congr)

@[expose] public section

/-- What leanPCS's opening leaves for its terminal: what the stock terminal reads, and every fold
round's challenge, those of level `0` first. -/
structure OpenEnd extends WhirEnd where
  /-- Every fold round's challenge, those of level `0` first. -/
  alphas : List E

/-- `whirLevels` without its final `require`: it returns what the terminal reads and the fold
challenges. The final level's query checks stay. -/
def whirLevelsOpen (logN laneFolds : ℕ) : ℕ → List Level → WhirState → VerifierProgram OpenEnd
  | _, [], _ => VerifierProgram.fail
  | index, ⟨level, foldGrindingBits⟩ :: rest, s => do
    let (alphas, claim) ← foldRounds foldGrindingBits level.fold s.claim
    let s := { s with claim := claim, alphas := s.alphas ++ alphas }
    let mu := logN - s.alphas.length
    let depth := mu + level.logInvRate
    let lanesOf : List K → List E := fun row ↦
      if index = 0 then row.reverse.map ofK else extRow row
    match rest with
    | [] => do
      let folded ← VerifierProgram.readScalars (2 ^ mu)
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
        foldRow (lanesOf row) alphas = novelEval folded (subspaceAt mu (K.ofBits query)))
      let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
      let point := s.alphas ++ tail
      let inner := s.glued.foldl
        (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart)) 0
      return { point := point.drop laneFolds ++ point.take laneFolds, inner := inner,
               residual := multilinearEval folded tail, target := claim, alphas := s.alphas }
    | ⟨next, _⟩ :: _ => do
      VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← VerifierProgram.sampleChallenge
      let queryWeights := powers lam queries.length
      let words ← VerifierProgram.queryOpenings index queries
      let batched := sumE (List.zipWith (fun row queryWeight ↦
        queryWeight * foldRow (lanesOf row) alphas) words queryWeights)
      let s := glueLevel s lam mu oodPoint oodValue queries queryWeights batched
      whirLevelsOpen logN laneFolds (index + 1) rest s

/-- `verifyWhir` up to its terminal: the batching challenge `ε`, and what the levels leave. -/
def whirOpen (levels : List Level) (n : ℕ) (value oodValue : E) :
    VerifierProgram (E × OpenEnd) := do
  let epsilon ← VerifierProgram.sampleChallenge
  let opened ← whirLevelsOpen n ((levels.head?.map (·.whir.fold)).getD 0) 0 levels
    ⟨value + epsilon * oodValue, [], []⟩
  return (epsilon, opened)

/-- The weight of the two batched claims at the batching challenge `ε`:
`eq(point, ·) + ε eq(oodPoint, ·)`. -/
def batchedWeight (point oodPoint : List E) (epsilon : E) (x : List E) : E :=
  eqEval point x + epsilon * eqEval oodPoint x

theorem whirLevels_split (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Level) (s : WhirState),
      whirLevels logN laneFolds eb index levels s =
        (whirLevelsOpen logN laneFolds index levels s).bind fun opened ↦
          (VerifierProgram.require (opened.Accepts eb)).bind fun _ ↦ .ret opened.alphas
  | _, [], _ => rfl
  | index, [⟨level, bits⟩], s => by
    rw [whirLevels, whirLevelsOpen]
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind, WhirEnd.Accepts]
    iterate 7 refine prog_bind_congr fun _ ↦ ?_
    rw [foldl_add_shift _ (eb _), add_comm (eb _)]
    congr 2
  | index, ⟨level, bits⟩ :: ⟨next, nextBits⟩ :: rest, s => by
    rw [whirLevels, whirLevelsOpen]
    simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
      whirLevels_split logN laneFolds eb (index + 1) (⟨next, nextBits⟩ :: rest)]

/-- **`verifyWhir` is `whirOpen`, then the terminal's check, then the fold challenges.** -/
theorem verifyWhir_split (levels : List Level) (n : ℕ) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    verifyWhir levels n point value oodPoint oodValue =
      (whirOpen levels n value oodValue).bind fun r ↦
        (VerifierProgram.require (r.2.Accepts (batchedWeight point oodPoint r.1))).bind fun _ ↦
          .ret r.2.alphas := by
  simp only [verifyWhir, whirOpen, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind, whirLevels_split]
  rfl

end
end LeanPcs
