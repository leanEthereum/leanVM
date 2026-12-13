/-
  Snark.Compiler.Bcs.Runs.Hit

  A fresh hash answer of the verifier that is a root the cut's replay reads, at most
  `cap · 2^-256` per verifier query.
-/

module

public import Snark.Compiler.Bcs.Runs.Avail
import Snark.Rom.Step

/-!
# The fresh roots

The replay of the cut on the adversary's answers reads at most `cap` roots (`replayRoots`); a fresh
hash answer is one of them with probability at most `cap · 2^-256`, so the verifier's fresh hash
answers are with probability at most `QV · cap · 2^-256` (`prEvent_logged2_roots_le`).
-/

namespace Snark

open Common.Parameters Common Common.Transcript Iop Snark.Rom
open Common.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {X : Type} (σ : Seeding X) {D : Type}
  (cut : X → VerifierProgram (D × VerifierProgram Unit))

/-! ## The roots -/

/-- **The roots the cut's replay reads** on the log `ℓ₀`'s answers, at most `cap`. -/
def replayRoots (cap : ℕ) (x : X) (π : Proof) (ℓ₀ : Log) : List Digest256 :=
  (((σ.toSeed x).run (lookH ℓ₀) (lookF ℓ₀)).bind fun seed ↦
    (replayU (lookF ℓ₀) (cut x) (startState π seed)).map fun r ↦
      (r.2.roots.map (·.1)).take cap).getD []

theorem length_replayRoots_le (cap : ℕ) (x : X) (π : Proof) (ℓ₀ : Log) :
    (replayRoots σ cut cap x π ℓ₀).length ≤ cap := by
  unfold replayRoots
  rcases (σ.toSeed x).run (lookH ℓ₀) (lookF ℓ₀) with _ | seed
  · simp
  · rcases h : replayU (lookF ℓ₀) (cut x) (startState π seed) with _ | r
    · simp [h]
    · simp [h]

/-- A hash entry past the adversary's log answers one of the replay's roots. -/
def RootsAnswered (cap : ℕ) (x : X) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∃ r ∈ replayRoots σ cut cap x π ℓ₀, ∃ y, .inl (y, r) ∈ ℓ.drop ℓ₀.length

/-- **The verifier rarely answers a root afresh**: the probability that a fresh hash answer of
the verifier, past the adversary's log, is one of the at most `cap` roots the cut's replay reads
on the adversary's answers is at most `cap · 2^-256` per verifier query. -/
theorem prEvent_logged2_roots_le (cap : ℕ) (B : OracleComp KeccakCalls (X × Proof))
    (V : X × Proof → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let w ← logged2 B V}[¬ w.1.2 <+: w.2.2 ∨
      RootsAnswered σ cut cap w.1.1.1 w.1.1.2 w.1.2 w.2.2] ≤
      QV * (cap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set R := replayRoots σ cut cap p.1.1 p.1.2 p.2 with hRdef
  have hR : R.length ≤ cap := length_replayRoots_le _ _ _ _ _ _
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ y, .inl (y, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e y hy
    rw [List.drop_append] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (List.mem_of_mem_drop hy)
  have hsum : ∑ u : Digest256, ind (u ∈ R) ≤ cap := by
    calc ∑ u : Digest256, ind (u ∈ R) ≤ ∑ u : Digest256, (R.map fun r ↦ ind (u = r)).sum := by
          gcongr with u
          exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le R fun r ↦ u = r)
      _ = (R.map fun r ↦ ∑ u : Digest256, ind (u = r)).sum :=
          sum_list_sum_comm R fun r u ↦ ind (u = r)
      _ ≤ R.length * 1 := list_sum_le _ _ _ fun r _ ↦
          sum_ind_le_one fun a b ha hb ↦ ha.trans hb.symm
      _ ≤ cap := by rw [mul_one]; exact_mod_cast hR
  have hΦ : LogFreshStepBound Φ (cap * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ R) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨r, hr, y, hy⟩
        rcases List.mem_append.mp (hdrop ℓ _ hy) with hy | hy
        · exact Or.inl ⟨r, hr, y, hy⟩
        · rw [List.mem_singleton] at hy
          cases hy
          exact Or.inr hr
      calc (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest256
          ≤ (∑ u, (ind (u ∈ R) + Φ ℓ)) / Fintype.card Digest256 := by
            gcongr with u
            exact hstep u
        _ = (∑ u, ind (u ∈ R)) / Fintype.card Digest256 + Φ ℓ := Snark.Rom.avg_add_const _ _
        _ ≤ cap * (2 ^ 256 : ℝ≥0∞)⁻¹ + Φ ℓ := by
            gcongr
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
            gcongr
        _ = Φ ℓ + cap * (2 ^ 256 : ℝ≥0∞)⁻¹ := add_comm _ _
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨r, hr, y, hy⟩
        rcases List.mem_append.mp (hdrop ℓ _ hy) with hy | hy
        · exact ⟨r, hr, y, hy⟩
        · simp at hy
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ RootsAnswered σ cut cap p.1.1 p.1.2 p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, ind]

end
end Snark
