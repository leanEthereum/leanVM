module

public import Common.CostCombinators
public import HashSignatures.Statement.HashSignatures

@[expose] public section

/-!
# Worst-case permutation calls of the hash-based combinators

Bounds on every path (`QueryCostAtMost`) of the shared combinators of `HashSignatures/Statement/HashSignatures.lean`
(`sequenceFin`, `walkChain`, `foldPath`, `buildTree`) from bounds on their steps, and the cost of the
schemes' hash `H` over `π` in permutation calls (`keccakHash_cost`). The schemes' key generation, signer and
verifier are bounded with them (`LeanXmss.Cost`, `Common.SphincsCost`).
-/

open OracleComp OracleSpec

namespace Common

section Combinators

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}

theorem sequenceFin_cost {α : Type} (b : ℕ) :
    ∀ {n : ℕ} (c : Fin n → OracleComp spec α), (∀ i, QueryCostAtMost (c i) w b) →
      QueryCostAtMost (HashSig.OverPermutation.sequenceFin c) w (n * b)
  | 0, c, _ => by
    simp only [HashSig.OverPermutation.sequenceFin]
    exact isWeightBound_pure _ _ _
  | n + 1, c, h => by
    simp only [HashSig.OverPermutation.sequenceFin]
    refine ((h 0).bind fun _ ↦ (sequenceFin_cost b (fun i : Fin n ↦ c i.succ)
      (fun i ↦ h i.succ)).bind fun _ ↦ isWeightBound_pure _ w 0).mono ?_
    rw [Nat.succ_mul]
    omega

theorem walkChain_cost {S : ℕ} (step : Fin S → HashSig.Digest → OracleComp spec HashSig.Digest)
    (b : ℕ) (h : ∀ t v, QueryCostAtMost (step t v) w b) :
    ∀ start steps v, QueryCostAtMost (HashSig.OverPermutation.walkChain step start steps v) w (steps * b)
  | _, 0, v => by
    simp only [HashSig.OverPermutation.walkChain]
    exact isWeightBound_pure _ _ _
  | start, steps + 1, v => by
    simp only [HashSig.OverPermutation.walkChain]
    refine ((walkChain_cost step b h start steps v).bind fun prev ↦ ?_).mono
      (Q := steps * b + b) (by rw [Nat.succ_mul])
    split
    · exact h _ _
    · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem foldPath_cost (node : ℕ → ℕ → HashSig.HashInput → OracleComp spec HashSig.Digest)
    (b : ℕ) (h : ∀ l j left right, QueryCostAtMost (node l j (HashSig.OverPermutation.nodePayload left right)) w b)
    (leafIndex : ℕ) (sibling : ℕ → HashSig.Digest) :
    ∀ levels v, QueryCostAtMost (HashSig.OverPermutation.foldPath node leafIndex sibling levels v) w (levels * b)
  | 0, v => by
    simp only [HashSig.OverPermutation.foldPath]
    exact isWeightBound_pure _ _ _
  | l + 1, v => by
    simp only [HashSig.OverPermutation.foldPath]
    refine ((foldPath_cost node b h leafIndex sibling l v).bind fun _ ↦ ?_).mono
      (by rw [Nat.succ_mul])
    split
    · exact h _ _ _ _
    · exact h _ _ _ _

theorem buildTree_cost (leaf : ℕ → OracleComp spec HashSig.Digest)
    (node : ℕ → ℕ → HashSig.HashInput → OracleComp spec HashSig.Digest) (a b : ℕ)
    (hl : ∀ i, QueryCostAtMost (leaf i) w a)
    (hn : ∀ l j left right, QueryCostAtMost (node l j (HashSig.OverPermutation.nodePayload left right)) w b) :
    ∀ l j, QueryCostAtMost (HashSig.OverPermutation.buildTree leaf node l j) w (2 ^ l * a + (2 ^ l - 1) * b)
  | 0, j => by
    simp only [HashSig.OverPermutation.buildTree]
    simpa using hl j
  | l + 1, j => by
    simp only [HashSig.OverPermutation.buildTree]
    refine ((buildTree_cost leaf node a b hl hn l (2 * j)).bind fun _ ↦
      (buildTree_cost leaf node a b hl hn l (2 * j + 1)).bind fun _ ↦ hn l j _ _).mono ?_
    have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rw [pow_succ]
    have e1 : (2 ^ l * 2 - 1) * b = (2 ^ l - 1) * b + (2 ^ l - 1) * b + b := by
      rw [← Nat.add_mul, ← Nat.succ_mul]
      congr 1
      omega
    rw [e1]
    ring_nf
    omega

end Combinators

section Hash

/-- **The hash `H` of `n` bytes makes `⌊n / 136⌋ + 1` permutation calls.** -/
theorem keccakHash_cost (d : HashSig.HashInput) :
    QueryCostAtMost (HashSig.OverPermutation.keccakHash queryPermutation d) permutationCallCost
      (d.length / 136 + 1) :=
  isWeightBound_map _ (keccak256With_cost d)

/-- The hash of at most `136 · k + 135` bytes makes at most `k + 1` permutation calls. -/
theorem keccakHash_cost_le (d : HashSig.HashInput) {k : ℕ} (h : d.length < 136 * (k + 1)) :
    QueryCostAtMost (HashSig.OverPermutation.keccakHash queryPermutation d) permutationCallCost
      (k + 1) :=
  (keccakHash_cost d).mono (by
    have : d.length / 136 < k + 1 := Nat.div_lt_of_lt_mul (by omega)
    omega)

end Hash

end Common
