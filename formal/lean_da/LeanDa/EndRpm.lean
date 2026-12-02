module

public import LeanDa.End
public import Common.Probability

/-!
# LeanDA's binding statements in the statement's model

The end statements of `Statement/LeanDa.lean` take adversaries of the statement's model
(`Rpm.RpmComp`), run against its lazily sampled permutation (`Rpm.run`), with bounds in `Rat`;
`LeanDa.End` proves them in VCVio's form. The statement's game, read in VCVio (`Rpm.toOracleComp`),
is VCVio's game of the adversary read in VCVio (`toOracleComp_positionBindingGame`,
`toOracleComp_membershipGame`), since the verifier and the relation are written for any monad
(`verifyCellWith_map`, `relationWith_map`); the query bound and the probability are VCVio's
(`Rpm.queryCostAtMost_permutationCallCost_iff`, `Rpm.Pr_run_le`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

namespace LeanDa

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (keccak256With_map)

/-! ## The verifier and the relation through a monad morphism -/

section Map

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (P : KeccakState → m KeccakState)

include hpure hbind in
/-- Keccak-256 over `π`, as bytes, through a monad morphism. -/
theorem keccakDigestBytes_map (a : List UInt8) :
    φ (keccakDigestBytes P a) = keccakDigestBytes (fun x ↦ φ (P x)) a := by
  simp only [keccakDigestBytes, map_eq_bind_pure_comp, hbind, Function.comp_apply, hpure,
    keccak256With_map φ hpure hbind]
  rfl

include hpure hbind in
/-- **A cell's verification through a monad morphism.** -/
theorem verifyCellWith_map (r : Nat) (com : LeanVM.Protocol.Digest256) (p : Fin (r * 128))
    (x : Cell) (τ : CellOpening) :
    φ (verifyCellWith P r com p x τ) = verifyCellWith (fun x ↦ φ (P x)) r com p x τ := by
  rw [verifyCellM_eq_withHash, verifyCellM_map φ hpure hbind, verifyCellM_eq_withHash]
  simp only [keccakDigestBytes_map φ hpure hbind]

include hpure hbind in
/-- **The relation's check through a monad morphism.** -/
theorem relationWith_map {r : Nat} (root : LeanVM.Protocol.Digest256) (c : Fin (r * 128) → Cell) :
    φ (relationWith P root c) = relationWith (fun x ↦ φ (P x)) root c := by
  rw [relationM_eq_withHash, relationM_eq_withHash]
  simp only [relationMWithHash, hbind, hpure, membershipChallengeM_map φ hpure hbind,
    commitCellsM_map φ hpure hbind, keccakDigestBytes_map φ hpure hbind]

end Map

/-! ## The games read in VCVio -/

theorem toOracleComp_verifyCellWith (r : Nat) (com : LeanVM.Protocol.Digest256) (p : Fin (r * 128))
    (x : Cell) (τ : CellOpening) :
    Rpm.toOracleComp (verifyCellWith Rpm.queryPermutation r com p x τ) =
      verifyCellWith queryPermutation r com p x τ := by
  rw [verifyCellWith_map (fun x ↦ Rpm.toOracleComp x) Rpm.toOracleComp_pure Rpm.toOracleComp_bind]
  simp only [Rpm.toOracleComp_queryPermutation]

theorem toOracleComp_relationWith {r : Nat} (root : LeanVM.Protocol.Digest256)
    (c : Fin (r * 128) → Cell) :
    Rpm.toOracleComp (relationWith Rpm.queryPermutation root c) =
      relationWith queryPermutation root c := by
  rw [relationWith_map (fun x ↦ Rpm.toOracleComp x) Rpm.toOracleComp_pure Rpm.toOracleComp_bind]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- **The statement's position-binding game, read in VCVio, is VCVio's game** of the adversary read
in VCVio. -/
theorem toOracleComp_positionBindingGame (r : Nat) (adversary : PositionBindingAdversary r) :
    Rpm.toOracleComp (positionBindingGame r adversary) =
      positionBindingGameVCVio r (Rpm.toOracleComp adversary) := by
  unfold positionBindingGame positionBindingGameVCVio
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
      membershipGameVCVio r (Rpm.toOracleComp adversary) := by
  unfold membershipGame membershipGameVCVio
  rw [Rpm.toOracleComp_bind]
  refine bind_congr fun out ↦ ?_
  obtain ⟨root, cells⟩ := out
  simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_pure, toOracleComp_relationWith]

/-! ## The bounds in `Rat` -/

/-- The bound `(Q + 1)² · 2^-256` of `ℝ≥0∞` is the statement's `(Q + 1)² / 2^256` of `Rat`. -/
theorem positionBindingBound_eq (Q : Nat) :
    ((Q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 =
      ENNReal.ofReal ((((Q : Rat) + 1) ^ 2 / 2 ^ 256 : Rat) : ℝ) := by
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- The bound `(Q + 2^10) · 2^-125 + (Q + 2^19)² · 2^-247` of `ℝ≥0∞` is the statement's
`(Q + 2^10) / 2^125 + (Q + 2^19)² / 2^247` of `Rat`. -/
theorem membershipBound_eq (Q : Nat) :
    ((Q : ℝ≥0∞) + 2 ^ 10) * (2 : ℝ≥0∞)⁻¹ ^ 125 + ((Q : ℝ≥0∞) + 2 ^ 19) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 247 =
      ENNReal.ofReal (((((Q : Rat) + 2 ^ 10) / 2 ^ 125 + ((Q : Rat) + 2 ^ 19) ^ 2 / 2 ^ 247 : Rat) :
        ℝ)) := by
  refine (ENNReal.ofReal_toReal (by finiteness)).symm.trans (congrArg ENNReal.ofReal ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ne_eq, ENNReal.natCast_ne_top,
    ENNReal.pow_eq_top_iff, ENNReal.ofNat_ne_top, false_and, not_false_eq_true]
  push_cast
  ring

/-! ## The end theorems -/

/-- **LeanDA's position binding is its VCVio form** (`LeanDaPositionBindingVCVio`), the same
statement in the two models: every adversary of VCVio's is one of the statement's read in VCVio. -/
theorem leanDaPositionBinding_iff_vcvio : LeanDaPositionBinding ↔ LeanDaPositionBindingVCVio := by
  refine ⟨fun h r B Q hQ ↦ ?_, fun h r adversary Q hQ ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := Rpm.exists_toOracleComp B
    rw [← toOracleComp_positionBindingGame, ← Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
    rw [← toOracleComp_positionBindingGame, ← Rpm.Pr_run, positionBindingBound_eq]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h r A Q hQ)
  · rw [Rpm.queryCostAtMost_permutationCallCost_iff, toOracleComp_positionBindingGame] at hQ
    refine Rpm.Pr_run_le _ _ (by positivity) ?_
    rw [toOracleComp_positionBindingGame, ← positionBindingBound_eq]
    exact h r _ Q hQ

/-- **LeanDA's membership soundness is its VCVio form** (`LeanDaMembershipSoundVCVio`), the same
statement in the two models. -/
theorem leanDaMembershipSound_iff_vcvio : LeanDaMembershipSound ↔ LeanDaMembershipSoundVCVio := by
  classical
  refine ⟨fun h r hr B Q hQ ↦ ?_, fun h r hr adversary Q hQ ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := Rpm.exists_toOracleComp B
    rw [← Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
    rw [← toOracleComp_membershipGame, ← Rpm.Pr_run, membershipBound_eq]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h r hr A Q hQ)
  · rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
    refine Rpm.Pr_run_le _ _ (by positivity) ?_
    rw [toOracleComp_membershipGame, ← membershipBound_eq]
    exact h r hr _ Q hQ

/-- **LeanDA is position binding in the random-permutation model** (`LeanDaPositionBinding`):
`leanDa_positionBinding_vcvio` for the adversary read in VCVio. -/
theorem leanDa_positionBinding_rpm : LeanDaPositionBinding :=
  leanDaPositionBinding_iff_vcvio.2 leanDa_positionBinding_vcvio

/-- **LeanDA's membership test is sound in the random-permutation model** (`LeanDaMembershipSound`):
`leanDa_membershipSound_vcvio` for the adversary read in VCVio. -/
theorem leanDa_membershipSound_rpm : LeanDaMembershipSound :=
  leanDaMembershipSound_iff_vcvio.2 leanDa_membershipSound_vcvio

end LeanDa
