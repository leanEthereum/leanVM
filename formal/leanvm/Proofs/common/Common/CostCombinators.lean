module

public import Common.QueryCost
public import Common.Statement.RandomPermutation
public import Common.Statement.Fast.Keccak

@[expose] public section

/-!
# Worst-case permutation calls: combinators and Keccak-256

Bounds on every path (`QueryCostAtMost`) of a bind on the support and of `mapM` from bounds on their
steps, and the cost of a Keccak-256 hash over `π` in permutation calls: `⌊n / 136⌋ + 1` for `n` bytes
(`keccak256With_cost`).
-/

open OracleComp OracleSpec

namespace Common

section Combinators

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}

/-- Weight bounds add along a bind whose continuation is bounded on the support. -/
theorem QueryCostAtMost.bind_of_support {α β : Type} {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} {a b : ℕ} (ha : QueryCostAtMost oa w a)
    (hb : ∀ x ∈ support oa, QueryCostAtMost (ob x) w b) : QueryCostAtMost (oa >>= ob) w (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x =>
    simpa using (hb x (by simp)).mono (Nat.le_add_left b a)
  | query_bind t k ih =>
    rw [bind_assoc, isWeightBound_query_bind_iff]
    rw [isWeightBound_query_bind_iff] at ha
    refine ⟨ha.1.trans (Nat.le_add_right _ _), fun u ↦ ?_⟩
    refine (ih u (ha.2 u) fun x hx ↦ hb x ?_).mono (by omega)
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, hx⟩

/-- `mapM` makes the calls of its steps. -/
theorem mapM_cost {α β : Type} (f : α → OracleComp spec β) (b : ℕ) (h : ∀ x, QueryCostAtMost (f x) w b) :
    ∀ l : List α, QueryCostAtMost (l.mapM f) w (l.length * b)
  | [] => by
    rw [List.mapM_nil]
    exact isWeightBound_pure _ _ _
  | x :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h x).bind fun _ ↦ ((mapM_cost f b h l).bind fun _ ↦ isWeightBound_pure _ w 0).mono le_rfl

end Combinators

section Hash

/-- The statement's Keccak state, `25` lanes. -/
local notation "LState" => Common.KeccakState

/-- Absorbing `n + 1` blocks over `π`, then `g`: within `Q' + (n + 1)` permutation calls when `g`
is within `Q'` from every state. -/
theorem isWeightBound_absorbWith {β : Type} {g : LState → OracleComp RandomPermutationOracles β} {Q' : ℕ}
    (hg : ∀ s, QueryCostAtMost (g s) permutationCallCost Q') :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      QueryCostAtMost (KeccakHash.absorbWith queryPermutation n s d >>= g) permutationCallCost (Q' + (n + 1))
  | 0, s, d => by
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= g) permutationCallCost (Q' + 1)
    rw [isWeightBound_query_bind_iff]
    exact ⟨by simp [permutationCallCost], fun u ↦ by simpa [permutationCallCost] using hg u⟩
  | n + 1, s, d => by
    simp only [KeccakHash.absorbWith, bind_assoc]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      KeccakHash.absorbWith queryPermutation n s' _ >>= g) permutationCallCost (Q' + (n + 1 + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_absorbWith hg n u (d.drop KeccakHash.rate)
    simpa [permutationCallCost, show Q' + (n + 1 + 1) - 1 = Q' + (n + 1) by omega] using h

/-- Absorbing `n + 1` blocks over `π`, then `g`, within `Q` permutation calls: `n + 1 ≤ Q`, and
`g` is within the rest from every state (the last call of `π` can answer any). -/
theorem isWeightBound_absorbWith_inv {β : Type} {g : LState → OracleComp RandomPermutationOracles β} :
    ∀ (n : ℕ) (s : LState) (d : List UInt8) (Q : ℕ),
      QueryCostAtMost (KeccakHash.absorbWith queryPermutation n s d >>= g) permutationCallCost Q →
        n + 1 ≤ Q ∧ ∀ s', QueryCostAtMost (g s') permutationCallCost (Q - (n + 1))
  | 0, s, d, Q, h => by
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= g) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    exact ⟨by simpa [permutationCallCost] using h.1, fun s' ↦ by simpa [permutationCallCost] using h.2 s'⟩
  | n + 1, s, d, Q, h => by
    simp only [KeccakHash.absorbWith, bind_assoc] at h
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      KeccakHash.absorbWith queryPermutation n s' _ >>= g) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv n s (d.drop KeccakHash.rate) _ (h.2 s)
    refine ⟨by simp [permutationCallCost] at h1; omega, fun s' ↦ ?_⟩
    have := h2 s'
    simpa [permutationCallCost, show Q - 1 - (n + 1) = Q - (n + 1 + 1) by omega] using this

/-- **Keccak-256 over `π` of `n` bytes makes `⌊n / 136⌋ + 1` permutation calls.** -/
theorem keccak256With_cost (d : List UInt8) :
    QueryCostAtMost (KeccakHash.keccak256With queryPermutation d) permutationCallCost
      (d.length / 136 + 1) := by
  have h := isWeightBound_absorbWith (g := fun state ↦
      (pure #v[Common.Keccak.lane state 0, Common.Keccak.lane state 1,
        Common.Keccak.lane state 2, Common.Keccak.lane state 3] :
        OracleComp RandomPermutationOracles _))
    (fun _ ↦ isWeightBound_pure _ _ 0) (d.length / KeccakHash.rate) (Vector.replicate 25 0) d
  simpa [KeccakHash.keccak256With, KeccakHash.rate] using h

end Hash

end Common
