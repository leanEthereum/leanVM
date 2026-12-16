module

public import LeanVM.Pcs.Sound.Extractor
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle

/-!
# The commitment binds: the probabilities of the extractor's events

The events of `extract_of_static` (`Pcs/Sound/Extractor.lean`) are rare in the random-oracle
experiment split at the commitment (`commitExperiment`): the adversary's commit phase `A₁`, its
opening phase `A₂`, then the verifier `V`, against the two lazily sampled random oracles over one
ordered log (`LeanVM.Protocol.Rom.loggedRO`); the outcome holds the commit phase's output, the
length `k` of the log when it ends and the final log. Read without `k`, it is the logged
experiment of `A₁ >>= A₂` (`map_commitExperiment`).

* `prEvent_rootHit_le` (iii): each fresh hash answer after the commitment is the committed root
  with probability `2^-256`, so `RootHit` has probability at most `N/2^256` over the `N` queries
  after it.
* `prEvent_oodColl_le` (iv): a coordinate answer is uniform in `E` (its last 24 bytes of a uniform
  digest, `card_oodCoordinate_preimage_le`), and the multilinear difference of two members,
  restricted to the coordinates still unknown, is affine in it: if it is not identically zero, at
  most one value makes it so (`card_transition_le`). So `OodColl` has probability at most
  `N·C(L, 2)/2^192`, `L` a bound on the lists' sizes.
* `prEvent_nonConstFit_le` (v): likewise one member and the committed value, `N·L/2^192` over the
  `N` queries after the commitment.
-/

@[expose] public section

set_option warningAsError false -- TODO(WP-X): remove

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The experiment split at the commitment -/

/-- **The logged experiment split at the commitment**: the commit phase `A₁` against the logged
random oracles (`Rom.loggedRO`) from the empty log, then the opening phase `A₂` on its output and
the verifier `V` on the opening, from the log the commit phase left. The outcome is the commit
phase's output, the opening and the verdict, the length of the log at the commitment, and the
final log. -/
noncomputable def commitExperiment {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool) :
    ProbComp ((γ × α × Bool) × ℕ × Compile.Rom.Log) := do
  let (c, ℓ₁) ← (simulateQ Rom.loggedRO A₁).run []
  let ((a, b), ℓ) ← (simulateQ Rom.loggedRO (A₂ c >>= fun a ↦ (a, ·) <$> V a)).run ℓ₁
  return ((c, a, b), ℓ₁.length, ℓ)

/-- **Read without the split, it is the logged experiment** of the two phases together. -/
theorem map_commitExperiment {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool) :
    (fun z ↦ ((z.1.2.1, z.1.2.2), z.2.2)) <$> commitExperiment A₁ A₂ V =
      Rom.logExperiment (A₁ >>= A₂) V := by
  sorry

/-! ## The coordinates -/

open Classical in
/-- **A coordinate is uniform**: at most `|T|·2^64` digests give a coordinate in `T`, as the
coordinate is the last 24 bytes of the digest. -/
theorem card_oodCoordinate_preimage_le (T : Finset E) :
    (Finset.univ.filter fun d : Digest256 ↦ oodCoordinate d ∈ T).card ≤ T.card * 2 ^ 64 := by
  sorry

open Classical in
/-- **One coordinate zeroes a nonzero affine restriction at most once**: for a table `f` of
`2^n` entries, a value `v` and a partial point `p` of `n` coordinates whose coordinate `b` is
unknown, at most one value `c` of the coordinate makes `f` fit `v` on `p` completed by `c` when it
did not fit on `p`. -/
theorem card_transition_le {n : ℕ} {f : List E} (hf : f.length = 2 ^ n) {p : List (Option E)}
    (hp : p.length = n) {b : ℕ} (hb : p[b]? = some none) (v : E) :
    (Finset.univ.filter fun c : E ↦
      ¬ FitsOn f p v ∧ FitsOn f (p.set b (some c)) v).card ≤ 1 := by
  sorry

/-! ## The bounds -/

/-- **(iii) The root is hit after the commitment** with probability at most `N/2^256`, `N` the
queries of the opening phase and the verifier. -/
theorem prEvent_rootHit_le {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (root : γ → Digest256) (Q QV : ℕ) (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q)
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[RootHit (root z.1.1) z.2.1 z.2.2] ≤
      ((Q + QV : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  sorry

/-- **(iv) An out-of-domain collision** has probability at most `N·C(L, 2)/2^192`, `N` the
queries of the whole experiment and `L` a bound on the lists' sizes at level `0`. -/
theorem prEvent_oodColl_le {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (logInvRate : ℕ) (A : Shape → ℕ) (L : ℕ)
    (hL : ∀ (n : ℕ) (level : Level) (word : ℕ → List K), levelZero ⟨n, logInvRate⟩ = some level →
      (list0 level (A ⟨n, logInvRate⟩) word).card ≤ L)
    (Q₁ Q QV : ℕ) (hA₁ : IsTotalQueryBound A₁ Q₁) (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q)
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[OodColl logInvRate A z.2.2] ≤
      ((Q₁ + Q + QV : ℕ) : ℝ≥0∞) * (L.choose 2 : ℕ) / 2 ^ 192 := by
  sorry

/-- **(v) A non-constant fit after the commitment** has probability at most `N·L/2^192`, `N` the
queries of the opening phase and the verifier and `L` a bound on the lists' sizes at level `0`. -/
theorem prEvent_nonConstFit_le {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (A : Shape → ℕ) (L : ℕ)
    (hL : ∀ (shape : Shape) (level : Level) (word : ℕ → List K), levelZero shape = some level →
      (list0 level (A shape) word).card ≤ L)
    (shape : γ → Shape) (commitment : γ → Commitment) (Q QV : ℕ)
    (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[
      NonConstFit A (shape z.1.1) (commitment z.1.1) z.2.1 z.2.2] ≤
      ((Q + QV : ℕ) : ℝ≥0∞) * L / 2 ^ 192 := by
  sorry

end LeanPcs

end
