module

public import Functional.LeanDa
public import Security.RandomPermutation

/-!
# LeanDA: completeness, position binding and the membership test's soundness

What LeanDA (`Functional/LeanDa.lean`) guarantees in the random-permutation model: its commitment
is complete and position binding, and its membership test is sound.

**Credit.** The notions these statements come from are Benedikt Wagner's framework for erasure
code commitments, https://github.com/b-wagn/fv-pq-da (his post:
https://ethresear.ch/t/formally-verified-security-for-pq-das-leanda/25746), under the Apache
License 2.0. Position binding is his vector commitment's. The membership test's soundness is his
committed soundness, the non-interactive game of his code-binding proof (the adversary outputs a
commitment and a vector, and wins if the vector is not a codeword, passes the code check on the
randomness derived from the commitment, and commits to it); the grind and the bound are LeanDA's.
Both are moved to the random-permutation model and proved in `lean_da`, on the definitions of his
that it keeps (`Proofs/lean_da/PqDas/Defs.lean`, `Proofs/lean_da/NOTICE`); his theorems and proofs are in his
repository. His code binding composes them with an argument of knowledge for the relation. It is
not stated here: the deployed argument is leanVM, whose relation is over the deployed
Keccak-f[1600], not `relationWith` over the model's permutation, so it cannot be that argument.

The file: what a matrix of codewords is (`IsCodewordMatrix`), the games in the
random-permutation model on LeanDA and its relation (`Functional/LeanDa.lean`; Keccak-256 and the
membership challenge over `π`; no random oracle, no argument), and the end statements (last
section).
-/

@[expose] public section

open Polynomial OracleComp ENNReal Common

namespace LeanDa

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)

/-! ## Matrices of codewords -/

def IsCodewordMatrix {r : ℕ} (cells : Fin (r * cellsPerRow) → Cell) : Prop :=
  ∃ message : Fin r → Payload, cells = encodeMatrix message

/-! ## The games in the random-permutation model

The adversary queries coins, `π` and `π⁻¹` (`RandomPermutationOracles`), and LeanDA's verifier
hashes with Keccak-256 over `π` (`keccak256With queryPermutation`). A game is run against the
lazily sampled permutation (`runWithRandomPermutation`). No argument system appears: these are the
guarantees of LeanDA's commitment and of its membership test. An argument that proves the relation
with knowledge, over the same `π`, composes them into Wagner's code binding, which is not stated
here; leanVM's, whose relation uses the deployed Keccak-f[1600], does not. -/

/-- A position-binding adversary: a commitment, a position, two cells and their openings. -/
abbrev PositionBindingAdversary (r : ℕ) :=
  OracleComp RandomPermutationOracles
    (Digest256 × Fin (r * cellsPerRow) × Cell × CellOpening × Cell × CellOpening)

def positionBindingGame (r : ℕ) (adversary : PositionBindingAdversary r) :
    OracleComp RandomPermutationOracles Bool := do
  let (commitment, position, cell, opening, cell', opening') ← adversary
  let b ← verifyCellWith queryPermutation r commitment position cell opening
  let b' ← verifyCellWith queryPermutation r commitment position cell' opening'
  pure (decide (cell ≠ cell') && b && b')

/-- A membership adversary: a root and a matrix. -/
abbrev MembershipAdversary (r : ℕ) :=
  OracleComp RandomPermutationOracles (Digest256 × (Fin (r * cellsPerRow) → Cell))

noncomputable def membershipGame (r : ℕ) (adversary : MembershipAdversary r) :
    OracleComp RandomPermutationOracles (Bool × (Fin (r * cellsPerRow) → Cell)) := do
  let (root, cells) ← adversary
  let accepted ← relationWith queryPermutation root cells
  pure (accepted, cells)

/-! ### The end statements -/

/-- **LeanDA is complete, for every function `π`.** For at most `maxRows` rows and every function
`π` on the Keccak state, the hash Keccak-256 over `π`: every position of the commitment to a matrix
opens and verifies, and the matrix of encoded payloads satisfies the relation at its commitment
(it passes the membership test on its root's challenge, whatever that is). No probability: holding
for each `π`, it holds for every outcome of the binding statements' random permutation. Proved by
`LeanDa.leanDa_complete`. -/
abbrev LeanDaComplete : Prop :=
  ∀ (r : ℕ) (π : KeccakState → KeccakState), r ≤ maxRows →
    (∀ (cells : Fin (r * cellsPerRow) → Cell) (position : Fin (r * cellsPerRow)),
      Id.run (verifyCellWith (fun x ↦ pure (π x)) r (commitCells π cells) position (cells position)
        (openCell π cells position)) = true) ∧
    ∀ message : Fin r → Payload,
      Id.run (relationWith (fun x ↦ pure (π x)) (commitCells π (encodeMatrix message))
        (encodeMatrix message)) = true

/-- **LeanDA is position binding in the random-permutation model.** For every adversary whose game,
the two verifications included, makes at most `Q` calls of `π` and `π⁻¹` on every path
(`permutationCallCost`; a hash of `n` bytes, Keccak-256 over `π`, makes `⌊n / 136⌋ + 1`), the
probability of opening a position to two different cells is at most `(Q + 1)² · 2^-256`, for every
`Q` (past `2^128` the bound exceeds one). Proved by `LeanDa.leanDa_positionBinding_rpm`. -/
abbrev LeanDaPositionBinding : Prop :=
  ∀ (r : ℕ) (adversary : PositionBindingAdversary r) (Q : ℕ),
    QueryCostAtMost (positionBindingGame r adversary) permutationCallCost Q →
      Pr{let b ← runWithRandomPermutation (positionBindingGame r adversary)}[b = true] ≤
        ((Q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **LeanDA's membership test is sound in the random-permutation model** (Wagner's committed
soundness, with LeanDA's grind): for at most `maxRows` rows and every adversary that itself makes
at most `Q` calls of `π` and `π⁻¹` on every path (the relation's check, the game's, is not
charged), its matrix satisfies the relation at its root and yet is not a matrix of codewords with
probability at most `(Q + 2^10) · 2^-125 + (Q + 2^19)² · 2^-247`.
Proved by `LeanDa.leanDa_membershipSound_rpm`. -/
abbrev LeanDaMembershipSound : Prop :=
  ∀ (r : ℕ), r ≤ maxRows → ∀ (adversary : MembershipAdversary r) (Q : ℕ),
    QueryCostAtMost adversary permutationCallCost Q →
      Pr{let out ← runWithRandomPermutation (membershipGame r adversary)}[
          out.1 = true ∧ ¬ IsCodewordMatrix out.2] ≤
        ((Q : ℝ≥0∞) + 2 ^ 10) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          ((Q : ℝ≥0∞) + 2 ^ 19) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 247

end LeanDa

end
