module

public import LeanVM.Privacy.Pencil
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Common probes for all the low rank combinations

For a bilinear map on probes and coefficients, read every response at each probe.
After each step test that the last probe has maximum rank modulo the earlier rows.
On success the row span contains every image of rank at most the number of probes.
See `doc/zk/recursion/narrow.md`, "Probing a space of maps".
A pre-existing row space can be divided out of the codomain first.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

variable {𝕜 A F H : Type*} [Field 𝕜] [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup H] [Module 𝕜 H]

/-- The span of all responses. The head of the tuple is the last probe read. -/
def responses (M : H →ₗ[𝕜] A →ₗ[𝕜] F) : {n : ℕ} → (Fin n → H) → Submodule 𝕜 F
  | 0, _ => ⊥
  | _ + 1, v => responses M (Fin.tail v) ⊔ range (M (v 0))

/-- Rank seen by a probe, after dropping the rows already in the current span. -/
def probeRank (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (S : Submodule 𝕜 F) (h : H) : ℕ :=
  finrank 𝕜 (range (M.compr₂ S.mkQ h))

/-- The head has maximum rank after the later entries of the tuple are read first. -/
def probeOK (M : H →ₗ[𝕜] A →ₗ[𝕜] F) : {n : ℕ} → (Fin n → H) → Prop
  | 0, _ => True
  | _ + 1, v =>
    let r := probeRank M (responses M (Fin.tail v))
    probeOK M (Fin.tail v) ∧ ∀ h, r h ≤ r (v 0)

variable [Fintype 𝕜] [FiniteDimensional 𝕜 A]

/-- A combination dependent at a maximum rank probe has all its responses in the new span. -/
theorem probe_step (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (S : Submodule 𝕜 F) (v : H)
    (hq : finrank 𝕜 A < Fintype.card 𝕜)
    (hmax : ∀ h, finrank 𝕜 (range (M.compr₂ S.mkQ h)) ≤
      finrank 𝕜 (range (M.compr₂ S.mkQ v))) {a : A} (ha : M v a ∈ S) :
    range (M.flip a) ≤ S ⊔ range (M v) := by
  rintro _ ⟨h, rfl⟩
  let N := M.compr₂ S.mkQ
  have hline (t : 𝕜) : finrank 𝕜 (range (N h - t • N v)) ≤ finrank 𝕜 (range (N v)) := by
    rw [← map_smul, ← map_sub]
    exact hmax _
  have hz : N v a = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr ha
  obtain ⟨b, hb⟩ := pencil_kernel (N v) (N h) ((N v).finrank_range_le.trans_lt hq) hline hz
  have he : M h a - M v b ∈ S := (Submodule.Quotient.eq S).mp hb.symm
  have ht := Submodule.add_mem_sup he ((M v).mem_range_self b)
  rw [sub_add_cancel] at ht
  exact ht

variable [FiniteDimensional 𝕜 F]

/-- Each probe adds a direction of any combination that is still missing a response. -/
theorem probe_growth (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (hq : finrank 𝕜 A < Fintype.card 𝕜)
    {n : ℕ} (v : Fin n → H) (hv : probeOK M v) (a : A)
    (ha : ¬ range (M.flip a) ≤ responses M v) :
    n ≤ finrank 𝕜 (range (M.flip a) ⊓ responses M v : Submodule 𝕜 F) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [responses] at ha ⊢
    rw [probeOK] at hv
    let S := responses M (Fin.tail v)
    have hx : M (v 0) a ∉ S := fun h ↦ ha (probe_step M S (v 0) hq hv.2 h)
    refine Nat.succ_le_of_lt (lt_of_le_of_lt
      (ih (Fin.tail v) hv.1 (fun h ↦ ha (h.trans le_sup_left))) ?_)
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (inf_le_inf_left _ le_sup_left) ?_
    intro he
    exact hx (he (show M (v 0) a ∈ range (M.flip a) ⊓ (S ⊔ range (M (v 0))) from
      ⟨⟨v 0, rfl⟩, Submodule.mem_sup_right ((M (v 0)).mem_range_self a)⟩)).2

/-- One successful tuple works simultaneously for every combination of rank at most its length. -/
theorem probe_covers (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (hq : finrank 𝕜 A < Fintype.card 𝕜)
    {n : ℕ} (v : Fin n → H) (hv : probeOK M v) (a : A)
    (ha : finrank 𝕜 (range (M.flip a)) ≤ n) :
    range (M.flip a) ≤ responses M v := by
  by_contra he
  have hlt : (range (M.flip a) ⊓ responses M v : Submodule 𝕜 F) < range (M.flip a) :=
    lt_of_le_not_ge inf_le_left (fun h ↦ he (h.trans inf_le_right))
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge (ha.trans (probe_growth M hq v hv a he))

open scoped Classical

variable [Fintype H]

omit [FiniteDimensional 𝕜 F] in
/-- The number of choices failing the next maximum rank test, scaled by field size. -/
theorem probe_loss (M : H →ₗ[𝕜] A →ₗ[𝕜] F) :
    (∑ v, if ∀ h, finrank 𝕜 (range (M h)) ≤ finrank 𝕜 (range (M v)) then 0 else 1) *
      Fintype.card 𝕜 ≤ Fintype.card H * finrank 𝕜 A := by
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ
    (fun h ↦ finrank 𝕜 (range (M h))) Finset.univ_nonempty
  refine le_trans ?_ ((pencil_loss M w).trans (Nat.mul_le_mul_left _ (M w).finrank_range_le))
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun v _ ↦ ?_)
  split
  · exact Nat.zero_le _
  · next hn =>
    rw [ite_eq_left (lt_of_not_ge fun he ↦ hn (fun h ↦ (hw h (Finset.mem_univ _)).trans he))]

omit [FiniteDimensional 𝕜 F] in
/-- For independent uniform probes the failure fraction is at most `n dim(A) / #𝕜`. -/
theorem probes_loss (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (n : ℕ) :
    (∑ v : Fin n → H, if probeOK M v then 0 else 1) * Fintype.card 𝕜 ≤
      Fintype.card (Fin n → H) * (n * finrank 𝕜 A) := by
  induction n with
  | zero => simp [probeOK]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ ↦ H)
    let loss (v : Fin (n+1) → H) : ℕ := if probeOK M v then 0 else 1
    let bad (v : Fin n → H) : ℕ := if probeOK M v then 0 else 1
    let q := Fintype.card 𝕜
    let m := finrank 𝕜 A
    let d := Fintype.card H
    have nextBound (v : Fin n → H) :
        (∑ h : H, loss (e (h, v))) * q ≤ d * m + d * (bad v * q) := by
      let P := M.compr₂ (responses M v).mkQ
      have one (u : H) : probeOK M (e (u, v)) ↔ probeOK M v ∧
          ∀ h, finrank 𝕜 (range (P h)) ≤ finrank 𝕜 (range (P u)) := by
        rw [probeOK]
        unfold e
        rw [Fin.consEquiv_apply, Fin.tail_cons, Fin.cons_zero]
        rfl
      by_cases hv : probeOK M v
      · have h := probe_loss (M.compr₂ (responses M v).mkQ)
        simpa only [loss, bad, one,
          hv, true_and, ite_true, zero_mul, mul_zero, add_zero] using h
      · simp only [loss, bad, one, hv, false_and,
          ite_false, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, one_mul]
        exact Nat.le_add_left _ _
    rw [← Equiv.sum_comp e loss, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
    refine (Finset.sum_le_sum fun v _ ↦ nextBound v).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Fintype.card_congr e, Fintype.card_prod]
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left d ih) _) ?_
    unfold m d
    exact le_of_eq (by ring)

/-- The bound holds for the event that any low rank image escapes the common rows. -/
theorem uncovered_count (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (hq : finrank 𝕜 A < Fintype.card 𝕜)
    (n : ℕ) :
    (Finset.univ.filter fun v : Fin n → H ↦ ∃ a : A, finrank 𝕜 (range (M.flip a)) ≤ n ∧
      ¬ range (M.flip a) ≤ responses M v).card * Fintype.card 𝕜 ≤
        Fintype.card (Fin n → H) * (n * finrank 𝕜 A) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (probes_loss M n)
  rw [← Nat.cast_id (Finset.card _), Finset.natCast_card_filter]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split
  · next ha =>
    obtain ⟨a, hr, hmiss⟩ := ha
    rw [ite_eq_right (fun hv ↦ hmiss (probe_covers M hq v hv a hr))]
  · exact Nat.zero_le _

end

end LeanVM.Privacy
