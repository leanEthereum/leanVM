module

public import NativeRustcVm.Whir.Rep

/-!
# `whirLevels` as `whir.rs` splits it

`whir_levels` runs a level's fold rounds (`fold_rounds`), then hands the level to `next_level`
(before the last) or `final_level` (the last), `μ` the variables left. Their models are
`whirLevels`' two branches after the fold rounds: `nextLevelM` (the next commitment, the
out-of-domain sample, the queries batched, `glueLevel`) and `finalLevelM` (the folded lane, the
queries checked, the last sumcheck and the end check), the queries' work by `each_row`:
`batchedOf` for a non-final level, `finalOk` for the final one. `whirLevels_nil_cons`,
`whirLevels_cons_cons`: the model is the fold rounds then these.
-/

namespace NativeRustcVm.Whir

open NativeVm.Model LeanVM.Parameters

@[expose] public section

/-- **`next_level`**: level `index` (`level`, then `next`) after its fold rounds `rounds`, `μ`
variables left; the glued state. -/
def nextLevelM (index : Nat) (level next : Whir.Level) (mu : Nat) (s : WhirStateW)
    (rounds : Array EW) : VM WhirStateW := do
  let depth := mu + level.logInvRate
  let (height, width) := levelShape mu next (3 * 2 ^ next.fold)
  readCommitment height width width
  let oodPoint ← sampleChallenges mu
  let oodValue ← readScalar
  grind Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let lam ← sampleChallenge
  let rows ← queryOpenings index queries
  let words ← liftOpt (queries.mapM rows.leaf)
  pure (glueLevel s lam oodPoint oodValue queries (batchedOf index rounds words lam))

/-- **`final_level`**: the last level `index` after its fold rounds `rounds`, `μ` variables
left. -/
def finalLevelM (index : Nat) (level : Whir.Level) (mu laneFolds : Nat) (basis : BasisW)
    (s : WhirStateW) (rounds : Array EW) : VM Unit := do
  let depth := mu + level.logInvRate
  let folded ← readScalars (2 ^ mu)
  grind Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let rows ← queryOpenings index queries
  let words ← liftOpt (queries.mapM rows.leaf)
  require (finalOk index mu rounds folded queries words)
  let (tail, claim) ← sumcheckPlain s.claim 3 mu
  require (finalWeight laneFolds basis s tail * multilinearEval folded tail
    == claim)

/-- The last level: its fold rounds, then `final_level`. -/
theorem whirLevels_single (logN laneFolds : Nat) (basis : BasisW) (index : Nat)
    (level : Whir.Level) (s : WhirStateW) :
    whirLevels logN laneFolds basis index [level] s =
      (foldRounds level.fold s >>= fun r ↦
        finalLevelM index level (logN - r.1.alphas.size) laneFolds basis r.1 r.2) := by
  simp only [whirLevels, finalLevelM]

/-- A level before the last: its fold rounds, `next_level`, the levels after it. -/
theorem whirLevels_cons_cons (logN laneFolds : Nat) (basis : BasisW) (index : Nat)
    (level next : Whir.Level) (rest : List Whir.Level) (s : WhirStateW) :
    whirLevels logN laneFolds basis index (level :: next :: rest) s =
      (foldRounds level.fold s >>= fun r ↦
        nextLevelM index level next (logN - r.1.alphas.size) r.1 r.2 >>=
          whirLevels logN laneFolds basis (index + 1) (next :: rest)) := by
  simp only [whirLevels, nextLevelM, bind_assoc, pure_bind]

end

end NativeRustcVm.Whir
