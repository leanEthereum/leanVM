module

public import XmssSecurity.Natural
public import Common.PermutationCompletion
import XmssSecurity.SigningFailure.BadPermutations

/-!
# Signing after adaptive permutation queries

The chooser and signer share one permutation. Fixing its value lets the chooser depend on any
answers it has seen. Every choice succeeds outside the set of permutations with an exhausted
randomizer window.
-/

public section

open HashSig (Message)
open LeanVM.Semantics (KeccakState)
open Rpm Rpm.PermutationCompletion
open LeanXmss.KeyGenerationAndSigning

namespace LeanXmss.SigningFailure

private theorem sign_fixed (p : Equiv.Perm KeccakState) (sk : SecretKey) (i : LeafIndex)
    (m : Message) : (sign Rpm.queryPermutation sk i m).interp (withPermutation p) =
      pure (sign (m := Id) p sk i m) := by
  let run := fun {α} (c : Rpm.Comp α) ↦ c.interp (withPermutation p)
  have ret {α} (x : α) : run (pure x) = pure x := rfl
  have seq {α β} (c : Comp α) (k : α → Comp β) : run (c >>= k) = run c >>= fun x ↦ run (k x) :=
    Free.interp_bind (withPermutation p) c k
  have qry (x : KeccakState) : run (Rpm.queryPermutation x) = pure (p x) :=
    Free.interp_ask (withPermutation p) _
  change run _ = _
  rw [sign_natural (fun c ↦ run c) ret seq, funext qry]
  exact (sign_natural (m := Id) (n := Coins) (fun x ↦ pure x) (fun _ ↦ rfl)
    (fun x k ↦ (pure_bind (m := Coins) x (fun a ↦ pure (k a))).symm) (fun x ↦ p x) sk i m).symm

private theorem pr_bind_zero {α β : Type} (a : Coins α) (k : α → Coins β) (e : β → Prop)
    (h : ∀ x, Pr (k x) e = 0) : Pr (a >>= k) e = 0 := by
  induction a with
  | pure x => exact h x
  | query n next ih =>
    change Pr (.query n (fun r ↦ next r >>= k)) e = 0
    simp only [Pr_query, List.sum_ofFn, ih, Finset.sum_const_zero, zero_div]

/-- After an arbitrary computation queries the permutation and its inverse and chooses a secret
key, leaf and message, signing on that same permutation fails with probability at most `2^-46927`. -/
theorem pr_adaptive_sign_none_le (choose : Comp (SecretKey × LeafIndex × Message)) :
    Pr (run (do
      let (sk, i, m) ← choose
      sign queryPermutation sk i m)) (· = none) ≤ 1 / (2 : Rat) ^ 46927 := by
  apply le_trans (pr_run_le_bad_fraction _ _ badPermutations ?_) bad_fraction_le
  intro p hp
  rw [Free.bind_def, Free.interp_bind]
  apply pr_bind_zero
  rintro ⟨sk, i, m⟩
  rw [sign_fixed]
  change Pr (.pure _) _ = 0
  rw [Pr_pure, ite_eq_right (fun h ↦ hp (mem_bad_of_failed h))]

open OracleComp
open scoped ENNReal

/-- Equivalence of the core and VCVio adaptive signing-failure bounds, including all randomized
choosers in either representation. -/
theorem adaptive_sign_none_iff_vcv :
    (∀ choose : Comp (SecretKey × LeafIndex × Message),
      Pr (run (do let (sk, i, m) ← choose; sign queryPermutation sk i m)) (· = none) ≤
        1 / (2 : Rat) ^ 46927) ↔
    (∀ choose : OracleComp Common.RandomPermutationOracles (SecretKey × LeafIndex × Message),
      Pr{let a ← (Common.runWithRandomPermutation (do
          let (sk, i, m) ← choose
          sign Common.queryPermutation sk i m))}[a = none] ≤
          (2 : ℝ≥0∞)⁻¹ ^ 46927) := by
  rw [← forall_toOracleComp]
  apply forall_congr'
  intro choose
  rw [Pr_run_le_iff _ _ (by positivity), ofReal_ratCast_div_two_pow, ofReal_ratCast_one, one_mul,
    toOracleComp_bind]
  have h : (fun a : SecretKey × LeafIndex × Message ↦ toOracleComp
      (match a with | (sk, i, m) => sign queryPermutation sk i m)) =
      (fun a ↦ match a with | (sk, i, m) => sign Common.queryPermutation sk i m) := by
    funext ⟨sk, i, m⟩
    rw [sign_natural (fun c ↦ toOracleComp c) toOracleComp_pure toOracleComp_bind]
    simp only [toOracleComp_queryPermutation]
  rw [h]

/-- info: 'LeanXmss.SigningFailure.pr_adaptive_sign_none_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pr_adaptive_sign_none_le

end LeanXmss.SigningFailure
