module

public import Common.CostCombinators
public import Common.RandomPermutation
public import Common.TwoHash.Shake

@[expose] public section

/-!
# Worst-case permutation calls of a hash

The permutation calls of Keccak-256 and SHAKE256 over `π`, on every path (`QueryCostAtMost`).
-/

open OracleComp OracleSpec

namespace Common.TwoHash




section Hash

open Common.TwoHash.Lane LeanVM.Semantics LeanVM.Protocol
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol.KeccakHash
  (rate padFirst padLast littleEndianLane absorbBlockWith wordBytes digestBytes keccak256With)

local notation "LState" => KeccakState

theorem isWeightBound_absorbWith (first : UInt8) {β : Type}
    {g : LState → OracleComp RandomPermutationOracles β} {Q' : ℕ}
    (hg : ∀ s, QueryCostAtMost (g s) permutationCallCost Q') :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      QueryCostAtMost (Lane.absorbWith queryPermutation first n s d >>= g) permutationCallCost
        (Q' + (n + 1))
  | 0, s, d => by
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= g)
      permutationCallCost (Q' + 1)
    rw [isWeightBound_query_bind_iff]
    exact ⟨by simp [permutationCallCost], fun u ↦ by simpa [permutationCallCost] using hg u⟩
  | n + 1, s, d => by
    simp only [Lane.absorbWith, bind_assoc]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      Lane.absorbWith queryPermutation first n s' _ >>= g) permutationCallCost (Q' + (n + 1 + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_absorbWith first hg n u (d.drop KeccakHash.rate)
    simpa [permutationCallCost, show Q' + (n + 1 + 1) - 1 = Q' + (n + 1) by omega] using h

theorem isWeightBound_absorbWith_inv (first : UInt8) {β : Type}
    {g : LState → OracleComp RandomPermutationOracles β} :
    ∀ (n : ℕ) (s : LState) (d : List UInt8) (Q : ℕ),
      QueryCostAtMost (Lane.absorbWith queryPermutation first n s d >>= g)
        permutationCallCost Q →
        n + 1 ≤ Q ∧ ∀ s', QueryCostAtMost (g s') permutationCallCost (Q - (n + 1))
  | 0, s, d, Q, h => by
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= g)
      permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    exact ⟨by simpa [permutationCallCost] using h.1, fun s' ↦ by simpa [permutationCallCost] using h.2 s'⟩
  | n + 1, s, d, Q, h => by
    simp only [Lane.absorbWith, bind_assoc] at h
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      Lane.absorbWith queryPermutation first n s' _ >>= g) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv first n s (d.drop KeccakHash.rate) _ (h.2 s)
    refine ⟨by simp [permutationCallCost] at h1; omega, fun s' ↦ ?_⟩
    have := h2 s'
    simpa [permutationCallCost, show Q - 1 - (n + 1) = Q - (n + 1 + 1) by omega] using this

/-- Keccak-256 over `π` of `n` bytes makes at most `⌊n / 136⌋ + 1` permutation calls. -/
theorem keccak256With_cost (d : List UInt8) :
    QueryCostAtMost (KeccakHash.keccak256With queryPermutation d) permutationCallCost
      (d.length / 136 + 1) := by
  have h := isWeightBound_absorbWith KeccakHash.padFirst (g := fun state ↦
      (pure #v[Keccak.lane state 0, Keccak.lane state 1,
        Keccak.lane state 2, Keccak.lane state 3] :
        OracleComp RandomPermutationOracles _))
    (fun _ ↦ isWeightBound_pure _ _ 0) (d.length / KeccakHash.rate) (Vector.replicate 25 0) d
  simpa [KeccakHash.keccak256With, KeccakHash.rate, Lane.keccakAbsorbWith_eq] using h

theorem isWeightBound_squeezeWith {β : Type} :
    ∀ (more : ℕ) {g : List (Vector UInt8 136) → OracleComp RandomPermutationOracles β} {Q' : ℕ}
      (_ : ∀ blocks, QueryCostAtMost (g blocks) permutationCallCost Q') (s : LState),
      QueryCostAtMost (Lane.squeezeWith queryPermutation more s >>= g) permutationCallCost
        (Q' + more)
  | 0, g, Q', hg, s => by
    simpa [Lane.squeezeWith] using hg _
  | more + 1, g, Q', hg, s => by
    simp only [Lane.squeezeWith, bind_assoc, pure_bind]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      Lane.squeezeWith queryPermutation more s' >>= fun rest ↦ g (_ :: rest))
      permutationCallCost (Q' + (more + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_squeezeWith more (g := fun rest ↦ g (Lane.rateBytes s :: rest))
      (fun rest ↦ hg _) u
    simpa [permutationCallCost, show Q' + (more + 1) - 1 = Q' + more by omega] using h

/-- SHAKE256 over `π`, read to `L` bytes, makes at most `⌊(L - 1) / 136⌋` more permutation calls. -/
theorem shake256With_cost (d : List UInt8) (L : ℕ) :
    QueryCostAtMost (Lane.shake256With queryPermutation d L) permutationCallCost
      (d.length / 136 + 1 + (L - 1) / 136) := by
  have h := isWeightBound_absorbWith Lane.shakePadFirst (g := fun state ↦
      Lane.squeezeWith queryPermutation ((L - 1) / KeccakHash.rate) state >>= fun blocks ↦
        (pure (Vector.ofFn fun j : Fin L ↦ (blocks.flatMap Vector.toList).getD j.val 0) :
          OracleComp RandomPermutationOracles _))
    (Q' := 0 + (L - 1) / KeccakHash.rate)
    (fun s ↦ isWeightBound_squeezeWith _ (fun _ ↦ isWeightBound_pure _ _ 0) s)
    (d.length / KeccakHash.rate) (Vector.replicate 25 0) d
  have e : 0 + (L - 1) / KeccakHash.rate + (d.length / KeccakHash.rate + 1) =
      d.length / 136 + 1 + (L - 1) / 136 := by
    simp only [KeccakHash.rate]; omega
  rw [e] at h
  exact h

theorem isWeightBound_statementSqueeze {β : Type} :
    ∀ (more : ℕ) {g : List UInt8 → OracleComp RandomPermutationOracles β} {Q' : ℕ}
      (_ : ∀ bytes, QueryCostAtMost (g bytes) permutationCallCost Q') (s : LState),
      QueryCostAtMost (HashSig.OverPermutation.squeezeWith queryPermutation more s >>= g)
        permutationCallCost (Q' + more)
  | 0, g, Q', hg, s => by
    simpa [HashSig.OverPermutation.squeezeWith] using hg _
  | more + 1, g, Q', hg, s => by
    simp only [HashSig.OverPermutation.squeezeWith, bind_assoc, pure_bind]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      HashSig.OverPermutation.squeezeWith queryPermutation more s' >>= fun rest ↦ g (_ ++ rest))
      permutationCallCost (Q' + (more + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_statementSqueeze more
      (g := fun rest ↦ g (HashSig.OverPermutation.rateBytes s ++ rest)) (fun rest ↦ hg _) u
    simpa [permutationCallCost, show Q' + (more + 1) - 1 = Q' + more by omega] using h

/-- **SHAKE256 over `π` of `n` bytes, read to `L` bytes, makes at most
`⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋` permutation calls** (the statement's
`HashSig.OverPermutation.shake256`). -/
theorem shake256_cost (d : List UInt8) (L : ℕ) :
    QueryCostAtMost (HashSig.OverPermutation.shake256 queryPermutation d L) permutationCallCost
      (d.length / 136 + 1 + (L - 1) / 136) := by
  have h := isWeightBound_absorbWith Lane.shakePadFirst (g := fun state ↦
      HashSig.OverPermutation.squeezeWith queryPermutation ((L - 1) / KeccakHash.rate) state >>=
        fun bytes ↦ (pure (bytes.take L) : OracleComp RandomPermutationOracles _))
    (Q' := 0 + (L - 1) / KeccakHash.rate)
    (fun s ↦ isWeightBound_statementSqueeze _ (fun _ ↦ isWeightBound_pure _ _ 0) s)
    (d.length / KeccakHash.rate) (Vector.replicate 25 0) d
  have e : 0 + (L - 1) / KeccakHash.rate + (d.length / KeccakHash.rate + 1) =
      d.length / 136 + 1 + (L - 1) / 136 := by
    simp only [KeccakHash.rate]; omega
  rw [e] at h
  simpa [HashSig.OverPermutation.shake256, Lane.shakeAbsorbWith_eq] using h

end Hash

end Common.TwoHash
