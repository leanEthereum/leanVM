/-
  LeanVM.Protocol.Verifier.Queries

  The query positions without the challenge they are read from.
-/

module

public import LeanVM.Protocol.Compile.Prog

/-!
# The query positions alone

`sampleQueries` returns the positions behind the first challenge they are read from, which the
final level's proof repeats. A proof about the positions reads them from the same loop without
that challenge:

* `samplePositionsAux`, `samplePositions`: the positions of `sampleQueriesAux` and `sampleQueries`
  (`sampleQueriesAux_bind_snd`, `sampleQueries_bind_snd`, `samplePositions_eq`);
* `sampleFinalQueries`: the final level's positions, `sampleQueries` then the echo of its
  challenge (`sampleFinalQueries_bind`); from a positive count the challenge is the loop's first
  sample (`sampleQueries_succ`, `sampleFinalQueries_of_pos`).
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram

@[expose] public section

variable {β : Type}

/-- The positions of `sampleQueriesAux`. -/
def samplePositionsAux (depth : ℕ) : ℕ → ℕ → VerifierProgram (List ℕ)
  | 0, _ => return []
  | fuel + 1, remaining =>
    if remaining = 0 then return []
    else do
      let bits := eToNat (← VerifierProgram.sampleChallenge)
      let n := min (128 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let rest ← samplePositionsAux depth fuel (remaining - n)
      return chunk ++ rest

/-- The positions of `sampleQueries`. -/
def samplePositions (depth count : ℕ) : VerifierProgram (List ℕ) :=
  samplePositionsAux depth count count

/-- The final level's positions: `sampleQueries`, then the proof repeats its challenge. -/
def sampleFinalQueries (depth count : ℕ) : VerifierProgram (List ℕ) :=
  (sampleQueries depth count).bind fun r ↦ readScalar.bind fun echo ↦
    (VerifierProgram.require (echo = r.1)).bind fun _ ↦ ret r.2

/-- A round of `sampleQueriesAux` that has positions left to draw. -/
theorem sampleQueriesAux_succ (depth fuel : ℕ) {remaining : ℕ} (h : remaining ≠ 0) :
    sampleQueriesAux depth (fuel + 1) remaining = sampleChallenge.bind fun sample ↦
      (sampleQueriesAux depth fuel (remaining - min (128 / depth) remaining)).bind fun r ↦
        ret (sample, (List.range (min (128 / depth) remaining)).map
          (fun c ↦ (eToNat sample >>> (c * depth)) % 2 ^ depth) ++ r.2) := by
  simp only [sampleQueriesAux, h, ↓reduceIte, bind_eq, pure_eq]

/-- **The positions of `sampleQueriesAux` are `samplePositionsAux`'**, whatever reads them. -/
theorem sampleQueriesAux_bind_snd (depth : ℕ) : ∀ (fuel remaining : ℕ)
    (k : List ℕ → VerifierProgram β),
    (sampleQueriesAux depth fuel remaining).bind (fun r ↦ k r.2) =
      (samplePositionsAux depth fuel remaining).bind k
  | 0, _, _ => rfl
  | fuel + 1, remaining, k => by
    by_cases h : remaining = 0
    · simp only [sampleQueriesAux, samplePositionsAux, h, ↓reduceIte, pure_eq, ret_bind]
    · simp only [sampleQueriesAux_succ depth fuel h, samplePositionsAux, h, ↓reduceIte, bind_eq,
        pure_eq, VerifierProgram.bind_assoc, ret_bind]
      exact congrArg sampleChallenge.bind (funext fun sample ↦
        sampleQueriesAux_bind_snd depth fuel _ fun rest ↦ k (_ ++ rest))

theorem sampleQueries_bind_snd (depth count : ℕ) (k : List ℕ → VerifierProgram β) :
    (sampleQueries depth count).bind (fun r ↦ k r.2) = (samplePositions depth count).bind k :=
  sampleQueriesAux_bind_snd depth count count k

theorem samplePositionsAux_eq (depth fuel remaining : ℕ) :
    samplePositionsAux depth fuel remaining =
      (sampleQueriesAux depth fuel remaining).bind fun r ↦ ret r.2 := by
  rw [sampleQueriesAux_bind_snd, VerifierProgram.bind_ret]

theorem samplePositions_eq (depth count : ℕ) :
    samplePositions depth count = (sampleQueries depth count).bind fun r ↦ ret r.2 :=
  samplePositionsAux_eq depth count count

/-- **The final positions, then a follower**: `sampleQueries`, the echo of its challenge, then the
follower on the positions. -/
theorem sampleFinalQueries_bind (depth count : ℕ) (k : List ℕ → VerifierProgram β) :
    (sampleFinalQueries depth count).bind k =
      (sampleQueries depth count).bind fun r ↦ readScalar.bind fun echo ↦
        (VerifierProgram.require (echo = r.1)).bind fun _ ↦ k r.2 := by
  simp only [sampleFinalQueries, VerifierProgram.bind_assoc, ret_bind]

/-- From a positive count, the challenge of `sampleQueries` is its first sample. -/
theorem sampleQueries_succ (depth count : ℕ) :
    sampleQueries depth (count + 1) = sampleChallenge.bind fun first ↦
      (samplePositionsAux depth count (count + 1 - min (128 / depth) (count + 1))).bind fun rest ↦
        ret (first, (List.range (min (128 / depth) (count + 1))).map
          (fun c ↦ (eToNat first >>> (c * depth)) % 2 ^ depth) ++ rest) := by
  rw [sampleQueries, sampleQueriesAux_succ depth count (Nat.succ_ne_zero count)]
  exact congrArg sampleChallenge.bind (funext fun first ↦
    sampleQueriesAux_bind_snd depth count _ fun rest ↦ ret (first, _ ++ rest))

/-- **The final positions from a positive count**: the first challenge, the other samples'
positions, then the echo of the first. -/
theorem sampleFinalQueries_of_pos (depth : ℕ) {count : ℕ} (hc : count ≠ 0) :
    sampleFinalQueries depth count = sampleChallenge.bind fun first ↦
      (samplePositionsAux depth (count - 1) (count - min (128 / depth) count)).bind fun rest ↦
        readScalar.bind fun echo ↦ (VerifierProgram.require (echo = first)).bind fun _ ↦
          ret ((List.range (min (128 / depth) count)).map
            (fun c ↦ (eToNat first >>> (c * depth)) % 2 ^ depth) ++ rest) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  simp only [sampleFinalQueries, sampleQueries_succ, Nat.succ_eq_add_one, Nat.add_sub_cancel,
    VerifierProgram.bind_assoc, ret_bind]

end

end LeanVM.Protocol.Verifier
