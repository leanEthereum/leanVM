module

public import LeanVM.Pcs.Sound.Tables
public import LeanVM.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The round-by-round specification of leanPCS's verifier

The doom specification of the ghost program (`LeanVM.Pcs.Sound.Ghost`), in the calculus of
`LeanVM.Protocol.Compile.Spec`, following leanVM's `LeanVM.Protocol.Whir.Sound.Spec` step by step
with the weighted invariant `TViolW` (ZOOK, ePrint 2026/391, Theorem 9.8).

* **The fold rounds** (`RInv`, `foldRoundsSpecW`): for a weight table `Wt`, multiaffine in the
  lane bits, each round's `α` escapes with probability at most `(2 L + 2^(ℓ-1) exc)/|E|`.
* **The batching challenge** (`BInv`, `entrySpec`): from "every tuple of the list violates one
  of `J` claims", the mask sum and `ε` leave the invariant of the rounds for the batched table,
  with probability at most `J L/|E|` of escape.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd VerifierProgram
  Polynomial Finset

@[expose] public section

/-- The fold of an opened leaf at `α` is the dot product of its lanes with `eqKernel α`. -/
theorem dot_eqKernel_eq_foldsC (alphas vals : List E) (h : vals.length = 2 ^ alphas.length) :
    dot (eqKernel alphas) vals = foldsC alphas (laneFn vals) 0 := by
  rw [← foldRow_eq alphas vals h, foldRow,
    Complete.multilinearEval_eq_sum alphas.length vals alphas h rfl,
    Complete.dot_eq_sum _ _ (by rw [eqKernel_length, h]), eqKernel_length]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Complete.getD_eqKernel alphas j (Finset.mem_range.mp hj), mul_comm]

/-- A power batch whose first two coefficients are split off. -/
theorem sum_cons_cons {t : ℕ} (d0 d1 lam : E) (d : Fin t → E) :
    ∑ j : Fin (t + 2), (Fin.cons d0 (Fin.cons d1 d) : Fin (t + 2) → E) j * lam ^ j.val =
      d0 + lam * d1 + lam * lam * ∑ k : Fin t, lam ^ (k : ℕ) * d k := by
  rewrite [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
  rewrite [add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_))
  · ring
  · ring

/-! ## The fold rounds -/

section Rounds

variable {n κ : ℕ} (dom : Fin n ↪ E) (ℓ A d L exc : ℕ)
  (O : List (ℕ × ℕ × Word) → ℕ → Fin n → E) (Wt : List E → (Fin κ → Bool) → E)

/-- **The fold invariant** after the rounds `alphas` of a level with `ℓ` folds: every tuple of
degree at most `d` agreeing with the oracle folded by the rounds on at least `A` columns violates
the table at `alphas` and the running claim `σ`. -/
def RInv (alphas : List E) (σ : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  alphas.length ≤ ℓ ∧ TViolW κ dom (rowsOf (ℓ - alphas.length) (foldsA alphas (O cs)))
    (fun r c ↦ Wt (alphas ++ r) c) σ A d

/-- A fold round's escape, `(2 L + 2^(ℓ-1) exc)/|E|`. -/
noncomputable def eFoldW : ENNReal :=
  ((2 * L + 2 ^ (ℓ - 1) * exc : ℕ) : ENNReal) / Fintype.card E

/-- **What the fold rounds need**: a table multiaffine in the lane bits, the list bound `L`, exact
folding with `exc` exceptional challenges a lane, and a round's escape within `εmax`. -/
structure RoundOK (εmax : ENNReal) : Prop where
  hW : ∀ c, IsMultiaffine ℓ fun r ↦ Wt r c
  list : ∀ {m : ℕ} (Q : (Fin m → Bool) → Fin n → E), (tlist dom Q A d).card ≤ L
  fold : ∀ {m : ℕ} (f g : (Fin m → Bool) → Fin n → E), FoldExact dom (d + 1) A f g (2 ^ m * exc)
  eF : 1 ≤ ℓ → eFoldW ℓ L exc ≤ εmax

variable {dom ℓ A d L exc O Wt}

theorem rInv_nil {σ : E} {cs : List (ℕ × ℕ × Word)}
    (h : TViolW κ dom (rowsOf ℓ (O cs)) Wt σ A d) : RInv dom ℓ A d O Wt [] σ cs :=
  ⟨Nat.zero_le _, h⟩

open Classical in
/-- **A round's escapes**: at most `2 L + 2^(ℓ-1) exc` challenges leave the invariant. -/
theorem card_foldEsc_roundW_le {εmax : ENNReal} (R : RoundOK dom ℓ A d L exc Wt εmax)
    (alphas : List E) (hj : alphas.length < ℓ) (σ : E) (cs : List (ℕ × ℕ × Word))
    (hI : RInv dom ℓ A d O Wt alphas σ cs) {quad : List E} (hq : QuadOK quad σ) :
    (foldEscW κ dom (rowsOf (ℓ - (alphas.length + 1) + 1) (foldsA alphas (O cs)))
      (fun r c ↦ Wt (alphas ++ r) c) A d quad).card ≤ 2 * L + 2 ^ (ℓ - 1) * exc := by
  obtain ⟨-, hv⟩ := hI
  generalize hm : ℓ - (alphas.length + 1) = m
  have hℓ : ℓ = alphas.length + (m + 1) := by omega
  have hma : ∀ c, IsMultiaffine (m + 1) fun r ↦ Wt (alphas ++ r) c := fun c ↦ by
    have h := R.hW c
    rw [hℓ] at h
    exact h.append alphas rfl
  have hv' : TViolW κ dom (rowsOf (m + 1) (foldsA alphas (O cs)))
      (fun r c ↦ Wt (alphas ++ r) c) σ A d := by
    rwa [show ℓ - alphas.length = m + 1 by omega] at hv
  refine (card_foldEscW_le κ dom _ _ A d (R.fold _ _) hma hv' hq).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (R.list _))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))))

/-- After a challenge off the escapes, the invariant with one more round. -/
theorem rInv_step (alphas quad : List E) (α : E) (cs : List (ℕ × ℕ × Word))
    (hj : alphas.length < ℓ)
    (hT : α ∉ foldEscW κ dom (rowsOf (ℓ - (alphas.length + 1) + 1) (foldsA alphas (O cs)))
      (fun r c ↦ Wt (alphas ++ r) c) A d quad) :
    RInv dom ℓ A d O Wt (alphas ++ [α]) (polyEval quad α) cs := by
  classical
  simp only [foldEscW, mem_filter, mem_univ, true_and, not_not] at hT
  refine ⟨by simp; omega, ?_⟩
  have e : (fun r c ↦ Wt ((alphas ++ [α]) ++ r) c) =
      fun r ↦ (fun r c ↦ Wt (alphas ++ r) c) (α :: r) := by
    funext r c
    simp
  rw [List.length_append, List.length_singleton, rowsOf_foldsA_concat, e]
  exact hT

variable (dom ℓ A d L exc O Wt) in
open Classical in
/-- **The fold rounds' specification**: from the invariant after `alphas`, `k` more rounds keep it
and return it with their `α`s appended, each round's `α` escaping at most `eFoldW`. -/
noncomputable def foldRoundsSpecW {εmax : ENNReal} (X : CInv)
    (R : RoundOK dom ℓ A d L exc Wt εmax) :
    (k : ℕ) → (σ : E) → (alphas : List E) → alphas.length + k = ℓ →
      Spec (sumcheck σ 3 (List.replicate k none))
        (fun h ↦ RInv dom ℓ A d O Wt alphas σ (commits h) ∧ X (commits h))
        (fun r h ↦ (RInv dom ℓ A d O Wt (alphas ++ r.1) r.2 (commits h) ∧ X (commits h)) ∧
          r.1.length = k) εmax 0 0
  | 0, σ, alphas, _ => (Spec.ret ([], σ)).mono
      (fun _ h ↦ ⟨by simpa using h, rfl⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | k + 1, σ, alphas, hk =>
    let I : CInv := fun cs ↦ RInv dom ℓ A d O Wt alphas σ cs ∧ X cs
    have h1 : 1 ≤ ℓ := by omega
    Spec.congr (sumcheck_succ σ k).symm <|
    (roundPolyInv I σ (T := eFoldW ℓ L exc + 0) (by simpa using R.eF h1)).bind' fun quad ↦
    (Spec.sampleE (Pre := fun h ↦ QuadOK quad σ ∧ I (commits h))
        (Post := fun α h ↦ RInv dom ℓ A d O Wt (alphas ++ [α]) (polyEval quad α) (commits h) ∧
          X (commits h)) (εmax := εmax) (T := 0) (eFoldW ℓ L exc)
        fun h₀ hp ↦ by
          rw [eFoldW, ENNReal.div_eq_inv_mul]
          refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun α hα ↦ ?_).trans
            (card_foldEsc_roundW_le R alphas (by omega) σ _ hp.2.1 hp.1)))
          simp only [mem_filter, mem_univ, true_and, commits_append_sample] at hα
          by_contra hT
          exact hα ⟨rInv_step alphas quad α _ (by omega) hT, hp.2.2⟩).bind' fun α ↦
    ((foldRoundsSpecW X R k (polyEval quad α) (alphas ++ [α])
        (by simp; omega)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
      (Spec.ret (α :: r.1, r.2)).mono
        (fun _ h ↦ ⟨by simpa using h.1, by simp [h.2]⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl

/-! ## The batching challenge and the rounds -/

variable (dom ℓ A d O) in
/-- **The doom before the batching challenge**: every tuple of degree at most `d` agreeing with
the oracle on at least `A` columns violates one of the claims `(W j, μ j)`. -/
def BInv {J : ℕ} (W : Fin J → List E → (Fin κ → Bool) → E) (μ : Fin J → E)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ U : (Fin ℓ → Bool) → E[X], DegLE d U → A ≤ (agreeT dom U (rowsOf ℓ (O cs))).card →
    ∃ j, tclaimW κ (W j) U ≠ μ j

/-- The batching challenge's escape, `J L/|E|`. -/
noncomputable def eBatchW (J L : ℕ) : ENNReal := ((J * L : ℕ) : ENNReal) / Fintype.card E

variable (dom ℓ A d L exc O) in
open Classical in
/-- **Steps 1 to 3**: the mask sum, the batching challenge `ε` and the fold rounds. From the doom
before `ε` for the claims `(W j, μ j)`, the rounds return in their invariant for the batched table
`sl + Σ_j ε^(j+1) W_j`, with all `ℓ` challenges. -/
noncomputable def entrySpec {εmax : ENNReal} {J : ℕ} (X : CInv)
    (sl : List E → (Fin κ → Bool) → E) (W : Fin J → List E → (Fin κ → Bool) → E) (μ : Fin J → E)
    (claimOf : E → E) (hσ : ∀ ε, ε * claimOf ε = ∑ j, ε ^ (j.val + 1) * μ j)
    (R : ∀ ε, RoundOK dom ℓ A d L exc (batchW sl W ε) εmax) (hB : eBatchW J L ≤ εmax) :
    Spec (entryI ℓ claimOf)
      (fun h ↦ BInv dom ℓ A d O W μ (commits h) ∧ X (commits h))
      (fun x h ↦ (RInv dom ℓ A d O (batchW sl W x.1) x.2.1 x.2.2 (commits h) ∧ X (commits h)) ∧
        x.2.1.length = ℓ) εmax 0 0 :=
  (readInv (fun cs ↦ BInv dom ℓ A d O W μ cs ∧ X cs) (T := eBatchW J L + 0)
    (by simpa using hB)).bind' fun maskSum ↦
  (Spec.sampleE (Pre := fun h ↦ BInv dom ℓ A d O W μ (commits h) ∧ X (commits h))
      (Post := fun ε h ↦ RInv dom ℓ A d O (batchW sl W ε) [] (maskSum + ε * claimOf ε)
        (commits h) ∧ X (commits h)) (εmax := εmax) (T := 0) (eBatchW J L)
      fun h₀ hp ↦ by
        rw [eBatchW, ENNReal.div_eq_inv_mul]
        refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun ε hε ↦ ?_).trans
          ((card_batchEsc_le dom (rowsOf ℓ (O (commits h₀))) A d W μ sl maskSum hp.1).trans
            (Nat.mul_le_mul_left _ ((R 0).list _)))))
        simp only [mem_filter, mem_univ, true_and, commits_append_sample] at hε ⊢
        intro hT
        refine hε ⟨rInv_nil ?_, hp.2⟩
        rwa [batchT, ← hσ] at hT).bind' fun ε ↦
  (foldRoundsSpecW dom ℓ A d L exc O (batchW sl W ε) X (R ε) ℓ _ [] (by simp)).bind' fun r ↦
    (Spec.ret (ε, r)).mono (fun _ h ↦ by simpa using h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Rounds

end
end LeanPcs
