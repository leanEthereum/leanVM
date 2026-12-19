module

public import LeanVM.Pcs.Complete.ZkRefusalEmbed

/-!
# The refusals' bound, from the Merkle-lazy world of the zero-knowledge proof

The out-of-domain point of a commitment and the fold challenges of an opening are fresh for the
adversary only where the tree of level `0` hides its leaves: in the Merkle-lazy world of the
zero-knowledge proof (`LeanPcs.Zk.lazyWorld false LeanPcs.Zk.realPick`, `Pcs/Zk/Hybrids.lean`).
This file takes two facts of that proof as hypotheses, the Merkle-lazy world being read only
through the probability `lazyTrue` that it says `true` for a distinguisher:

* `LazyLeReal lazyTrue leaveError`: the Merkle-lazy world says `true` at most `leaveError Q` more
  often than the real world;
* `LazyRefusalRare lazyTrue refuseError`: the Merkle-lazy world makes a commitment and gives an
  opening on a point that hides the data, except with probability `refuseError Q`.

`zkRefusalAtMost_of_zk`: they give `ZkRefusalAtMost` at `leaveError Q + refuseError Q`, the
refusal experiment read in the real world of the zero-knowledge game (`pr_zkRefusal_le`).
`zkRefusal_le_of_zk`: the statement's bound, if the two errors fit it below `2^189` calls, which
`LeanPcs.Zk.refusal_fit` (`Pcs/Zk/RefusalFit.lean`) shows of the errors the zero-knowledge proof
gives.
-/

@[expose] public section

namespace LeanPcs.Complete

open scoped ENNReal

/-! ## The facts of the zero-knowledge proof -/

/-- **The Merkle-lazy world says `true` at most `leaveError Q` more often than the real world**,
for a distinguisher of at most `Q` calls, `lazyTrue` being the probability that the Merkle-lazy
world says `true`.

Owned by the zero-knowledge proof: `lazyTrue distinguisher` is
`Pr{let b ← LeanPcs.Zk.lazyWorld false LeanPcs.Zk.realPick distinguisher}[b = true]`, and the
fact is `LeanPcs.Zk.lazyLeReal_tight` (`Pcs/Zk/RefusalTight.lean`), at `leaveErrorTight`: the
second halves of the Merkle-lazy step and of `LeanPcs.Zk.real_close_rom` (`Pcs/Zk/Stop/Real.lean`,
statement `RealCloseRom` in `Pcs/Zk/Transfer.lean`), chained. -/
def LazyLeReal (lazyTrue : ZeroKnowledgeDistinguisher → ℝ≥0∞) (leaveError : ℕ → ℚ) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : ℕ), distinguisher.CallsAtMost Q →
    lazyTrue distinguisher ≤
      ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
        ENNReal.ofReal (leaveError Q)

/-- **The Merkle-lazy world makes a commitment and gives an opening on a point that hides the
data, except with probability `refuseError Q`**: for the distinguisher that counts the refusals
to a completeness adversary of at most `Q` calls (`refusalDistinguisher`), it says `true` with
probability at least `1 - refuseError Q`.

Owned by the zero-knowledge proof. The choice of this distinguisher is always admitted
(`zkValid_refusalChoice`), so its Merkle-lazy world says `false` in two cases. Every attempt of
the commitment is refused: `LeanPcs.Zk.headRefused_le` (`Pcs/Zk/Step/RefuseBound.lean`) at the
honest table (`LeanPcs.Zk.realPick`), within `LeanPcs.Zk.attemptError Q`. Or the Merkle-lazy
opening (`LeanPcs.Zk.lazyProve`) of the honest table gives none on a point that hides the data:
a fold challenge of level `0` lies in `K`, a proof-of-work search finds no nonce, or the
verifier's run rejects the proof. The fact is `LeanPcs.Zk.lazyRefusalRare`
(`Pcs/Zk/RefusalRare.lean`). -/
def LazyRefusalRare (lazyTrue : ZeroKnowledgeDistinguisher → ℝ≥0∞) (refuseError : ℕ → ℚ) : Prop :=
  ∀ (adversary : ZkCompletenessAdversary) (Q : ℕ), adversary.CallsAtMost Q →
    1 ≤ lazyTrue (refusalDistinguisher adversary) + ENNReal.ofReal (refuseError Q)

/-! ## The bound -/

/-- **The refusals are rare, from the Merkle-lazy world**: the two facts of the zero-knowledge
proof bound the refusals by `leaveError Q + refuseError Q`. -/
theorem zkRefusalAtMost_of_zk {lazyTrue : ZeroKnowledgeDistinguisher → ℝ≥0∞}
    {leaveError refuseError : ℕ → ℚ} (hl : ∀ Q, 0 ≤ leaveError Q) (hr : ∀ Q, 0 ≤ refuseError Q)
    (hleave : LazyLeReal lazyTrue leaveError) (hrefuse : LazyRefusalRare lazyTrue refuseError) :
    ZkRefusalAtMost fun Q ↦ leaveError Q + refuseError Q := by
  intro adversary Q hQ
  have hA := pr_zkRefusal_le adversary
  have ha0 := Rpm.Pr_nonneg (Rpm.run (realWorld (refusalDistinguisher adversary))) (· = true)
  have h1 := hleave _ Q (refusalDistinguisher_calls hQ)
  have h2 := hrefuse adversary Q hQ
  have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal
      ((Rpm.Pr (Rpm.run (realWorld (refusalDistinguisher adversary))) (· = true) +
        leaveError Q + refuseError Q : ℚ) : ℝ) := by
    rw [Rpm.ofReal_ratCast_add (add_nonneg ha0 (hl Q)) (hr Q), Rpm.ofReal_ratCast_add ha0 (hl Q)]
    exact h2.trans (add_le_add_left h1 _)
  rw [ENNReal.one_le_ofReal] at h3
  have h4 : (1 : ℚ) ≤
      Rpm.Pr (Rpm.run (realWorld (refusalDistinguisher adversary))) (· = true) +
        leaveError Q + refuseError Q := by
    exact_mod_cast h3
  linarith

/-! ## The statement's constant -/

/-- **A bound on the refusals that fits the statement's below `2^189` calls gives the
statement's**: from `2^189` calls on, the statement's bound is at least one. -/
theorem ZkRefusalAtMost.of_fits {ρ : ℕ → ℚ} (h : ZkRefusalAtMost ρ)
    (hfit : ∀ Q, Q < 2 ^ 189 → ρ Q ≤ zkRefusalBound Q) : ZkRefusalAtMost zkRefusalBound := by
  intro adversary Q hQ
  by_cases hbig : Q < 2 ^ 189
  · exact (h adversary Q hQ).trans (hfit Q hbig)
  · refine (pr_le_one _ _).trans ?_
    have hq : (2 : ℚ) ^ 189 ≤ Q := by exact_mod_cast not_lt.1 hbig
    have h1 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 51) / 2 ^ 189 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      linarith [show (0 : ℚ) ≤ 2 ^ 51 by positivity]
    have h2 : (0 : ℚ) ≤ 1 / 2 ^ 120 := by positivity
    unfold zkRefusalBound
    linarith

/-- **The refusals' bound of the statement, from the Merkle-lazy world**: the two facts of the
zero-knowledge proof, with errors that fit `zkRefusalBound` below `2^189` calls. -/
theorem zkRefusal_le_of_zk {lazyTrue : ZeroKnowledgeDistinguisher → ℝ≥0∞}
    {leaveError refuseError : ℕ → ℚ} (hl : ∀ Q, 0 ≤ leaveError Q) (hr : ∀ Q, 0 ≤ refuseError Q)
    (hleave : LazyLeReal lazyTrue leaveError) (hrefuse : LazyRefusalRare lazyTrue refuseError)
    (hfit : ∀ Q, Q < 2 ^ 189 → leaveError Q + refuseError Q ≤ zkRefusalBound Q) :
    ZkRefusalAtMost zkRefusalBound :=
  (zkRefusalAtMost_of_zk hl hr hleave hrefuse).of_fits hfit

end LeanPcs.Complete

end
