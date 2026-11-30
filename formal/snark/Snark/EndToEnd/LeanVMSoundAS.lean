/-
  Snark.EndToEnd.LeanVMSoundAS

  The knowledge-soundness error of the leanVM verifier for the agreement-set extractor, and its
  fit in the end statement's bound.
-/

module

public import Snark.EndToEnd.Sound.AgreementExtractor
public import Snark.EndToEnd.Errors
import Snark.EndToEnd.ErrorBounds
import Common.Linear

/-!
# leanVM, the knowledge-soundness error for the agreement-set extractor

`soundnessErrorAS Q`: leanVM's two-oracle error `fsRomError` (`Compiler/FiatShamir/Defs.lean`) for
an adversary of `Q` queries: `(Q + V) · (2^-125 + 5 (Q + V) / 2^256)` for the rounds, `2^-127` for a
fresh hit of the final query's proof of work, and `V · rootCap · 2^-256` for a fresh root, `V` the
verifier's queries. `soundnessRpmAS_le_statement`: with the transfer to the random-permutation
model, it fits the end statement's bound up to `2^128` queries.
-/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd
open scoped ENNReal

@[expose] public section

/-- **The knowledge-soundness error for the agreement-set extractor**: the random-oracle theorem's,
a fresh hit of the final proof of work (`2^-127`, once), and a fresh hash answer of the verifier
that is a root the replay reads (`rootCap · 2^-256` per call). -/
noncomputable def soundnessErrorAS (Q : ℕ) : ℝ≥0∞ :=
  ((Q + verifierQueries : ℕ) : ℝ≥0∞) *
      ((2 : ℝ≥0∞)⁻¹ ^ 125 + ((5 * (Q + verifierQueries) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (2 : ℝ≥0∞)⁻¹ ^ 127 + (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹)

/-! ## The numbers -/

theorem rootCap_le : Sound.rootCap ≤ 2 ^ 16 := by decide

/-- **The agreement-set extractor's error fits the end statement's bound**: for `Q ≤ 2^128`
queries, with the transfer to the random-permutation model, at most
`(Q + 2^14) · 2^-125 + 5 (Q + 2^14)² · 2^-256`. The new terms, the fresh hit
`2^-127` and the fresh roots `V · rootCap · 2^-256`, are each at most `2^-125`, as are the
transfer's, and `Q + V + 3 ≤ Q + 2^14`. -/
theorem soundnessRpmAS_le_statement {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    soundnessErrorAS Q + rpmError (Q + verifierPermCalls) ≤
      (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hA3 : ((Q + verifierQueries : ℕ) : ℝ≥0∞) + 3 ≤ (Q + 2 ^ 14 : ℝ≥0∞) := by
    have h : Q + verifierQueries + 3 ≤ Q + 2 ^ 14 := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (by rw [verifierQueries_eq]; norm_num) Q
    exact_mod_cast h
  have hHit : (2 : ℝ≥0∞)⁻¹ ^ 127 ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.inv_two_pow_le_of_le (by norm_num)
  have hRoots : (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 125 := by
    have hn : verifierQueries * Sound.rootCap ≤ 2 ^ 131 := by
      have := rootCap_le
      rw [verifierQueries_eq]
      calc 13708 * Sound.rootCap ≤ 13708 * 2 ^ 16 := Nat.mul_le_mul_left _ this
        _ ≤ 2 ^ 131 := by norm_num
    calc (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹)
        = ((verifierQueries * Sound.rootCap : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
          rw [Nat.cast_mul, mul_assoc, ENNReal.inv_pow]
      _ ≤ (2 : ℝ≥0∞) ^ 131 * (2 : ℝ≥0∞)⁻¹ ^ (131 + 125) := by
          gcongr
          exact_mod_cast hn
      _ = (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.two_pow_mul_inv_pow 131 125
  have hq : Q + verifierPermCalls ≤ 2 ^ 129 :=
    calc Q + verifierPermCalls ≤ 2 ^ 128 + verifierPermCalls := Nat.add_le_add_right hQ _
      _ ≤ 2 ^ 129 := by rw [verifierPermCalls_eq]; norm_num
  have hR : rpmError (Q + verifierPermCalls) ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 :=
    calc rpmError (Q + verifierPermCalls)
        ≤ ((Q + verifierPermCalls : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 379 :=
          Common.sq_div_le_mul_inv_pow (k := 129) 379 hq
      _ ≤ (2 : ℝ≥0∞) ^ 129 * (2 : ℝ≥0∞)⁻¹ ^ (129 + 250) := by
          gcongr
          exact_mod_cast hq
      _ = (2 : ℝ≥0∞)⁻¹ ^ 250 := Common.two_pow_mul_inv_pow 129 250
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.inv_two_pow_le_of_le (by norm_num)
  have h5 : ((5 * (Q + verifierQueries) : ℕ) : ℝ≥0∞) / 2 ^ 256 =
      5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_ofNat]
  unfold soundnessErrorAS
  rw [h5]
  calc ((Q + verifierQueries : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) +
        (2 : ℝ≥0∞)⁻¹ ^ 127 + (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        rpmError (Q + verifierPermCalls)
      = ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          ((2 : ℝ≥0∞)⁻¹ ^ 127 + (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹) +
            rpmError (Q + verifierPermCalls)) := by ring
    _ ≤ ((Q + verifierQueries : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          ((2 : ℝ≥0∞)⁻¹ ^ 125 + (2 : ℝ≥0∞)⁻¹ ^ 125 + (2 : ℝ≥0∞)⁻¹ ^ 125) :=
        add_le_add le_rfl (add_le_add (add_le_add hHit hRoots) hR)
    _ = (((Q + verifierQueries : ℕ) : ℝ≥0∞) + 3) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + verifierQueries : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        have hA : ((Q + verifierQueries : ℕ) : ℝ≥0∞) ≤ (Q + 2 ^ 14 : ℝ≥0∞) := le_self_add.trans hA3
        gcongr

end
end LeanVM
