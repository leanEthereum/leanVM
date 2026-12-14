module

public import LeanDa.End
public import Common.Probability

/-!
# LeanDA's binding statements in the statement's model

The end statements of `Statement/LeanDa.lean` take adversaries of the statement's model
(`Rpm.Comp`), run against its lazily sampled permutation (`Rpm.run`), with bounds in `Rat`;
`LeanDa.End` proves them in VCVio's form. The statement's game, read in VCVio (`Rpm.toOracleComp`),
is VCVio's game of the adversary read in VCVio (`toOracleComp_positionBindingGame`,
`toOracleComp_membershipGame`), since the verifier and the relation are written for any monad
(`verifyCellWith_natural`, `relationWith_natural`); the query bound and the probability are VCVio's
(`Rpm.queryCostAtMost_permutationCallCost_iff`, `Rpm.Pr_run_le_iff`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

namespace LeanDa

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (keccak256With_natural)

/-! ## The verifier and the relation through a monad morphism -/

section Map

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (P : KeccakState → m KeccakState)

include hpure hbind in
/-- Keccak-256 over `π`, as bytes, through a monad morphism. -/
theorem keccakDigestBytes_natural (a : List UInt8) :
    φ (keccakDigestBytes P a) = keccakDigestBytes (fun x ↦ φ (P x)) a := by
  simp only [keccakDigestBytes, map_eq_bind_pure_comp, hbind, Function.comp_apply, hpure,
    keccak256With_natural φ hpure hbind]
  rfl

include hpure hbind in
/-- **A cell's verification through a monad morphism.** -/
theorem verifyCellWith_natural (r : Nat) (com : LeanVM.Protocol.Digest256) (p : Fin (r * 128))
    (x : Cell) (τ : CellOpening) :
    φ (verifyCellWith P r com p x τ) = verifyCellWith (fun x ↦ φ (P x)) r com p x τ := by
  rw [verifyCellM_eq_withHash, verifyCellM_natural φ hpure hbind, verifyCellM_eq_withHash]
  simp only [keccakDigestBytes_natural φ hpure hbind]

include hpure hbind in
/-- **The relation's check through a monad morphism.** -/
theorem relationWith_natural {r : Nat} (root : LeanVM.Protocol.Digest256)
    (c : Fin (r * 128) → Cell) :
    φ (relationWith P root c) = relationWith (fun x ↦ φ (P x)) root c := by
  rw [relationM_eq_withHash, relationM_eq_withHash]
  simp only [relationMWithHash, hbind, hpure, membershipChallengeM_natural φ hpure hbind,
    commitCellsM_natural φ hpure hbind, keccakDigestBytes_natural φ hpure hbind]

end Map

/-! ## The games read in VCVio -/

theorem toOracleComp_verifyCellWith (r : Nat) (com : LeanVM.Protocol.Digest256) (p : Fin (r * 128))
    (x : Cell) (τ : CellOpening) :
    Rpm.toOracleComp (verifyCellWith Rpm.queryPermutation r com p x τ) =
      verifyCellWith queryPermutation r com p x τ := by
  rw [verifyCellWith_natural (fun x ↦ Rpm.toOracleComp x) Rpm.toOracleComp_pure
    Rpm.toOracleComp_bind]
  simp only [Rpm.toOracleComp_queryPermutation]

theorem toOracleComp_relationWith {r : Nat} (root : LeanVM.Protocol.Digest256)
    (c : Fin (r * 128) → Cell) :
    Rpm.toOracleComp (relationWith Rpm.queryPermutation root c) =
      relationWith queryPermutation root c := by
  rw [relationWith_natural (fun x ↦ Rpm.toOracleComp x) Rpm.toOracleComp_pure Rpm.toOracleComp_bind]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- **The statement's position-binding game, read in VCVio, is VCVio's game** of the adversary read
in VCVio. -/
theorem toOracleComp_positionBindingGame (r : Nat) (adversary : PositionBindingAdversary r) :
    Rpm.toOracleComp (positionBindingGame r adversary) =
      positionBindingGameVcv r (Rpm.toOracleComp adversary) := by
  unfold positionBindingGame positionBindingGameVcv
  rw [Rpm.toOracleComp_bind]
  refine bind_congr fun out ↦ ?_
  obtain ⟨commitment, position, cell, opening, cell', opening'⟩ := out
  -- The cells' equality is decided by the statement's instance on one side, Mathlib's on the other:
  -- each is rewritten to its value.
  by_cases h : cell = cell' <;>
    simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_pure, toOracleComp_verifyCellWith, h, ne_eq,
      not_true_eq_false, not_false_eq_true, decide_false, decide_true]

/-- **The statement's membership game, read in VCVio, is VCVio's game** of the adversary read in
VCVio. -/
theorem toOracleComp_membershipGame (r : Nat) (adversary : MembershipAdversary r) :
    Rpm.toOracleComp (membershipGame r adversary) =
      membershipGameVcv r (Rpm.toOracleComp adversary) := by
  unfold membershipGame membershipGameVcv
  rw [Rpm.toOracleComp_bind]
  refine bind_congr fun out ↦ ?_
  obtain ⟨root, cells⟩ := out
  simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_pure, toOracleComp_relationWith]

/-! ## The bounds in `Rat` -/

/-- The statement's position-binding bound `(Q + 1)² / 2^256` of `Rat` is VCVio's
`(Q + 1)² · 2^-256` of `ℝ≥0∞`. -/
theorem positionBindingBound_eq (Q : Nat) :
    ENNReal.ofReal ((((Q : Rat) + 1) ^ 2 / 2 ^ 256 : Rat) : ℝ) =
      ((Q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity),
    Rpm.ofReal_ratCast_add (by positivity) zero_le_one, Rpm.ofReal_ratCast_natCast,
    Rpm.ofReal_ratCast_one]

/-! ## The end theorems -/

/-- **LeanDA's position binding is its VCVio form** (`LeanDaPositionBindingVcv`), the same
statement in the two models: every adversary of VCVio's is one of the statement's read in VCVio. -/
theorem leanDaPositionBinding_iff_vcv : LeanDaPositionBinding ↔ LeanDaPositionBindingVcv := by
  refine forall_congr' fun r ↦ ?_
  rw [← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [← toOracleComp_positionBindingGame, Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (by positivity), positionBindingBound_eq]

/-- **LeanDA's membership soundness is its VCVio form** (`LeanDaMembershipSoundVcv`), the same
statement in the two models. -/
theorem leanDaMembershipSound_iff_vcv : LeanDaMembershipSound ↔ LeanDaMembershipSoundVcv := by
  refine forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_
  rw [← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [show ((Q : Rat) + 1) = Q + 2 ^ 0 by rw [pow_zero],
    Rpm.queryCostAtMost_permutationCallCost_iff, Rpm.Pr_run_le_iff _ _ (by positivity),
    toOracleComp_membershipGame, Rpm.ofReal_bound Q 0 19 179 247, pow_zero]

/-- **LeanDA is position binding in the random-permutation model** (`LeanDaPositionBinding`):
`leanDa_positionBinding_vcv` for the adversary read in VCVio. -/
theorem leanDa_positionBinding_rpm : LeanDaPositionBinding :=
  leanDaPositionBinding_iff_vcv.2 leanDa_positionBinding_vcv

/-- **LeanDA's membership test is sound in the random-permutation model** (`LeanDaMembershipSound`):
`leanDa_membershipSound_vcv` for the adversary read in VCVio. -/
theorem leanDa_membershipSound_rpm : LeanDaMembershipSound :=
  leanDaMembershipSound_iff_vcv.2 leanDa_membershipSound_vcv

end LeanDa
