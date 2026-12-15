module

public import Common.HashOracle
public import Common.Lanes
public import Common.WithHash
public import Common.MonadMorphism
public import Common.CostCombinators

@[expose] public section

/-!
# The statement's model: `π` and `π⁻¹`, nothing else

The statement's model has coins, `π` and `π⁻¹` (`RandomPermutationOracles`); every party hashes with Keccak-256 over
`π` (`keccak256OverPermutation`). The proofs reason in the model with a Keccak-256 oracle (`KSpecH`,
`Common.HashOracle`). A game of that model with each hash call expanded into its permutation
calls (`expand`) is a game of the statement's model:

* `runK_expand`: with the same distribution against the lazily sampled permutation;
* `isWeightBound_expand_iff`: with the same number of permutation calls on every path (a hash of
  `n` bytes is `⌊n / 136⌋ + 1` calls of `π` on every path, and its digest can be any);
* `simulateQ_expand_embed`: an adversary of the statement's model, read in the model with the
  hash oracle (`embed`), is itself once expanded.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Protocol

/-- The statement's Keccak state, `25` lanes (`Common.KState` is the bytes'). -/
local notation "LState" => LeanVM.Semantics.KeccakState

/-! ## Keccak-256 over `π`, through a simulation and in permutation calls -/

section Absorb

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Absorbing commutes with a simulation. -/
theorem simulateQ_absorbWith (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (n : ℕ) (s : LState) (d : List UInt8) :
    simulateQ impl (KeccakHash.absorbWith π n s d) =
      KeccakHash.absorbWith (fun x ↦ simulateQ impl (π x)) n s d :=
  KeccakHash.absorbWith_natural (fun x ↦ simulateQ impl x) (fun _ _ ↦ simulateQ_bind ..) π n s d

/-- **Keccak-256 over `π` commutes with a simulation.** -/
theorem simulateQ_keccak256With (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (d : List UInt8) :
    simulateQ impl (KeccakHash.keccak256With π d) =
      KeccakHash.keccak256With (fun x ↦ simulateQ impl (π x)) d :=
  KeccakHash.keccak256With_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) π d

end Absorb

/-- A state whose first four lanes are the digest's words: Keccak-256's output can be any
digest. -/
def digestState (d : DigestBytes) : LState := Vector.ofFn fun i ↦ KeccakHash.littleEndianLane
    d.toList i

/-- The digest of a final state: the bytes of its first four lanes (`keccak256With`). -/
def digestOf (s : LState) : DigestBytes :=
  Digest256.toBytes #v[LeanVM.Semantics.Keccak.lane s 0, LeanVM.Semantics.Keccak.lane s 1,
    LeanVM.Semantics.Keccak.lane s 2, LeanVM.Semantics.Keccak.lane s 3]

theorem digestOf_digestState (d : DigestBytes) : digestOf (digestState d) = d := by
  have h : (#v[LeanVM.Semantics.Keccak.lane (digestState d) 0,
      LeanVM.Semantics.Keccak.lane (digestState d) 1,
      LeanVM.Semantics.Keccak.lane (digestState d) 2,
      LeanVM.Semantics.Keccak.lane (digestState d) 3] : Digest256) = LeanVM.Digest256.ofRpm d := by
    simp [LeanVM.Semantics.Keccak.lane, digestState, LeanVM.Digest256.ofRpm]
  rw [digestOf, h, LeanVM.RpmVcv.toBytes_ofRpm]

/-- The cost of Keccak-256 over `π` on `m`: one call per block of the padded message. -/
theorem keccakK_bind {β : Type} (m : List UInt8) (f : DigestBytes → OracleComp RandomPermutationOracles β) :
    keccak256OverPermutation m >>= f = KeccakHash.absorbWith queryPermutation (m.length / KeccakHash.rate)
      (Vector.replicate 25 0) m >>= fun s ↦ f (digestOf s) := by
  simp [keccak256OverPermutation, KeccakHash.keccak256With, digestOf]

/-- **Keccak-256 over `π` makes `⌊n / 136⌋ + 1` permutation calls.** -/
theorem isWeightBound_keccakK_bind {β : Type} (m : List UInt8) {f : DigestBytes → OracleComp RandomPermutationOracles β}
    {Q' : ℕ} (hf : ∀ d, QueryCostAtMost (f d) permutationCallCost Q') :
    QueryCostAtMost (keccak256OverPermutation m >>= f) permutationCallCost (Q' + (m.length / 136 + 1)) := by
  rw [keccakK_bind]
  exact isWeightBound_absorbWith (fun s ↦ hf _) _ _ _

/-- **Keccak-256 over `π` makes `⌊n / 136⌋ + 1` permutation calls on every path**, and its
digest can be any. -/
theorem isWeightBound_keccakK_bind_inv {β : Type} (m : List UInt8)
    {f : DigestBytes → OracleComp RandomPermutationOracles β} {Q : ℕ} (h : QueryCostAtMost (keccak256OverPermutation m >>= f) permutationCallCost Q) :
    m.length / 136 + 1 ≤ Q ∧ ∀ d, QueryCostAtMost (f d) permutationCallCost (Q - (m.length / 136 + 1)) := by
  rw [keccakK_bind] at h
  obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv _ _ _ _ h
  refine ⟨h1, fun d ↦ ?_⟩
  have := h2 (digestState d)
  rwa [digestOf_digestState] at this

/-! ## Expanding the hash oracle -/

/-- **Each hash call expanded into its permutation calls**: coins, `π` and `π⁻¹` as they are,
Keccak-256 over `π` for the hash oracle. -/
def expand : QueryImpl KSpecH (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.inl m) => keccak256OverPermutation m
  | .inr (.inr q) => liftM (RandomPermutationOracles.query (.inr q))

/-- The statement's oracles among those with the hash oracle. -/
def embed : QueryImpl RandomPermutationOracles (OracleComp KSpecH)
  | .inl n => liftM (KSpecH.query (.inl n))
  | .inr q => liftM (KSpecH.query (.inr (.inr q)))

/-- The statement's answers to an expanded query are the answers with the hash oracle. -/
theorem kImpl_compose_expand : lazyRandomPermutationOracles ∘ₛ expand = kImplH := by
  funext t
  rcases t with n | m | q
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, expand, keccak256OverPermutation, simulateQ_map, simulateQ_keccak256With,
      queryPermutation, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl

/-- **An expanded game has the game's distribution.** -/
theorem runK_expand {α : Type} (G : OracleComp KSpecH α) : runWithRandomPermutation (simulateQ expand G) = runKH G := by
  rw [runWithRandomPermutation, runKH, ← QueryImpl.simulateQ_compose, kImpl_compose_expand]

/-- **An adversary of the statement's model, embedded then expanded, is itself.** -/
theorem simulateQ_expand_embed {α : Type} (A : OracleComp RandomPermutationOracles α) :
    simulateQ expand (simulateQ embed A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with n | q
  · simp [embed, expand]
  · simp [embed, expand]

/-- **An expanded game makes the game's permutation calls.** -/
theorem isWeightBound_expand {α : Type} {G : OracleComp KSpecH α} {Q : ℕ}
    (h : QueryCostAtMost G permCallsH Q) : QueryCostAtMost (simulateQ expand G) permutationCallCost Q := by
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨Nat.zero_le _, fun u ↦ ih u (h.2 u)⟩
    · change QueryCostAtMost (keccak256OverPermutation m >>= fun u ↦ simulateQ expand (k u)) permutationCallCost Q
      have h1 : m.length / 136 + 1 ≤ Q := h.1
      have := isWeightBound_keccakK_bind m (fun d ↦ ih d (h.2 d))
      rwa [show Q - permCallsH (.inr (.inl m)) + (m.length / 136 + 1) = Q by
        simp only [permCallsH]; omega] at this
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **An expanded game's permutation calls bound the game's.** -/
theorem isWeightBound_expand_iff {α : Type} (G : OracleComp KSpecH α) (Q : ℕ) :
    QueryCostAtMost (simulateQ expand G) permutationCallCost Q ↔ QueryCostAtMost G permCallsH Q := by
  refine ⟨fun h ↦ ?_, isWeightBound_expand⟩
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind] at h
    rw [isWeightBound_query_bind_iff]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨Nat.zero_le _, fun u ↦ ih u _ (h.2 u)⟩
    · change QueryCostAtMost (keccak256OverPermutation m >>= fun u ↦ simulateQ expand (k u)) permutationCallCost Q at h
      obtain ⟨h1, h2⟩ := isWeightBound_keccakK_bind_inv m h
      exact ⟨h1, fun d ↦ ih d _ (h2 d)⟩
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩

end Common
