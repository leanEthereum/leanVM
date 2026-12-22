module

public import ProverAsm.Model.Table.Rel
import Mathlib.Tactic.Ring

/-!
# One round of the driver against the specification

`message_active`: an active table's message in the round binding `m` is its active polynomial's
endpoint and quadratic coefficient, its sum is added once, when it joins, and it leaves the round
with its state over its rows. `trel_step`: a table's relation survives the fold.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

theorem add_self_E (a : E) : a + a = 0 := by grind

/-- Table `t`'s active polynomial's coefficient `j` in the round binding `m`. -/
abbrev Setup.A (S : Setup) (st : TableState) (m t j : Nat) : E :=
  (activePoly (S.tm t) (st.cols.getD t #[]) (eqTable (S.zeta.take m)) (2 ^ m)).getD j 0

theorem list_getD_map {α β : Type} (l : List α) (g : α → β) {t : Nat} (ht : t < l.length) (d : β)
    (d' : α) : (l.map g).getD t d = g (l.getD t d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem polyEvalR_eq (coeffs : List E) (x : E) : polyEvalR coeffs x = polyEval coeffs x := by
  simp [polyEvalR, polyEval, List.foldl_reverse]

section

variable {S : Setup} (hS : S.Ok)
include hS

theorem message_active {m : Nat} {d : Driver} {st : TableState} (hR : Rel S (m + 1) d st)
    {t : Nat} (ht : t < 6) (hact : m < S.h t) :
    ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).1 =
        (if S.zeta.getD m 0 = 0 then S.A st m t 0 + S.A st m t 1 + S.A st m t 2 else S.A st m t 0,
          S.A st m t 2) ∧
      ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.2 =
        (if S.h t = m + 1 then S.sig0 t else 0) ∧
      ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.1.tau =
        (d.tables.getD t default).tau ∧
      ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.1.weight =
        (d.tables.getD t default).weight ∧
      ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.1.form =
        (d.tables.getD t default).form ∧
      ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.1.cols =
        (d.tables.getD t default).cols ∧
      ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.1.nextMessage = none ∧
      ∃ X, ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.1.state = some X ∧
        StateRep (S.summ t) (rowsOf (st.cols.getD t #[])) (2 ^ m) X := by
  have hT := hR.table t ht
  have hfold := hT.folded
  have hform := hT.form
  have hcols := hT.cols
  have heqr := hR.eqr (by omega)
  simp only [Nat.add_sub_cancel] at heqr
  have hzm : m < S.zeta.length := by have := hR.le; have := hS.n_le; omega
  have hlen : (S.zeta.take m).length = m := by simp; omega
  obtain ⟨hl3, hA0, hA1, hA2⟩ :=
    activePoly_coeffs (hS.rep t ht) (st.cols.getD t #[]) (eqTable (S.zeta.take m)) (2 ^ m)
  by_cases hj : S.h t = m + 1
  · -- the table joins: `expand`
    obtain ⟨hnone, -⟩ := hT.waiting (by omega)
    have hG : st.cols.getD t #[] = S.F t := by rw [hfold, hj, Nat.sub_self, map_foldDown_zero]
    have hsum : ∑ x ∈ Finset.range (2 ^ m), (eqTable (S.zeta.take m)).getD x 0 = 1 := by
      have := sum_eqTable (S.zeta.take m); rwa [hlen] at this
    obtain ⟨hrep, hmsg⟩ := expand_spec (S.summ t) (hS.used t ht) (S.mcols t) _ m hsum
    rw [rowK_eq hS ht, ← hG] at hrep hmsg
    unfold Table.message
    rw [hnone]
    simp only
    rw [hform, hcols, heqr]
    rw [show expand (S.summ t) (S.mcols t) (eqTable (S.zeta.take m)) (2 ^ m) =
      ((expand (S.summ t) (S.mcols t) (eqTable (S.zeta.take m)) (2 ^ m)).1,
        (expand (S.summ t) (S.mcols t) (eqTable (S.zeta.take m)) (2 ^ m)).2) from rfl, hmsg]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, _, rfl, hrep⟩
    · rw [← hA0, ← hA1, ← hA2]
    · simp only [hj, ite_true]
      rw [← hA0, ← hA1, zero_add]
      have h0 := polyEval_three (le_of_eq hl3) 0
      have h1 := polyEval_three (le_of_eq hl3) 1
      simp only [mul_zero, add_zero, mul_one] at h0 h1
      have := activePoly_split S.zeta (S.tm t) (st.cols.getD t #[]) hzm
      rw [h0, h1] at this
      rw [this, hG, ← hj]
  · -- the table was active before: its message was built by the last fold
    obtain ⟨X, hX, hrep, hnext⟩ := hT.joined (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hrep hnext
    unfold Table.message
    rw [hnext]
    simp only [hj, ite_false]
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, X, hX, hrep⟩
    by_cases hz : S.zeta.getD m 0 = 0
    · simp only [Setup.A, hz, decide_true, ite_true]
      rw [hA1, hA2]
      exact Prod.ext rfl rfl
    · simp only [Setup.A, hz, decide_false, ite_false]
      rw [hA0, hA2]

end

end ProverAsm.Model.Table

end
