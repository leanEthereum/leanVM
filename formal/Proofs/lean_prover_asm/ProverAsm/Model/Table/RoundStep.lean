module

public import ProverAsm.Model.Table.Step
import Mathlib.Tactic.Ring

/-!
# A whole round of the driver against the specification

`round_step`: from `Rel S (m + 1) d st`, the round binding `m` sends the specification's
coefficients (`wire none (tableRound …)`) and, at every challenge `rk`, leaves a driver related to
the specification's fold at `rk`.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- The round's messages. -/
abbrev roundMsg (zeta : List E) (m : Nat) (d : Driver) : (E × E) × List Table × E :=
  messages d.eqr m (zeta.getD m 0) d.tables d.waiting

/-- The round polynomial the driver builds. -/
abbrev roundPoly (zeta : List E) (m : Nat) (d : Driver) : List E :=
  roundPolynomial (roundMsg zeta m d).1 (zeta.getD m 0) d.claim (d.k * (roundMsg zeta m d).2.2)

/-- The driver after the round binding `m`, at the challenge `rk`. -/
def nextDriver (zeta : List E) (m : Nat) (d : Driver) (rk : E) : Driver :=
  ⟨(roundMsg zeta m d).2.1.map (bindAll zeta m rk (shrinkEqHigh d.eqr)), shrinkEqHigh d.eqr,
    d.chi.set m rk, d.k * rk, polyEvalR (roundPoly zeta m d) rk, (roundMsg zeta m d).2.2⟩

theorem round_eq (zeta : List E) (m : Nat) (d : Driver) :
    round zeta m d = (Script.sendList ((roundPoly zeta m d).eraseIdx 1)).bind fun _ ↦
      Script.sampleE.bind fun rk ↦ .ret (nextDriver zeta m d rk) := rfl

theorem bindAll_fields (zeta : List E) (m : Nat) (rk : E) (eqr : Array E) (T : Table) :
    (bindAll zeta m rk eqr T).tau = T.tau ∧ (bindAll zeta m rk eqr T).form = T.form ∧
      (bindAll zeta m rk eqr T).cols = T.cols ∧
      (bindAll zeta m rk eqr T).weight =
        T.weight * (if m < T.tau then 1 + zeta.getD m 0 + rk else rk) := by
  unfold bindAll
  split
  · split
    · unfold Table.bind
      simp only
      cases T.state <;> simp_all
    · simp_all
  · simp_all

theorem bindAll_waiting (zeta : List E) (m : Nat) (rk : E) (eqr : Array E) (T : Table)
    (h : ¬m < T.tau) : (bindAll zeta m rk eqr T).nextMessage = T.nextMessage := by
  simp [bindAll, h]

theorem bindAll_active (zeta : List E) (m : Nat) (rk : E) (eqr : Array E) (T : Table) (X : State)
    (s : Summand) (hs : T.form = s) (h : m < T.tau) (hm : 0 < m) (hX : T.state = some X) :
    (bindAll zeta m rk eqr T).state =
        some (foldAndMessage s X rk (2 ^ m) eqr (decide (zeta.getD (m - 1) 0 = 0))).1 ∧
      (bindAll zeta m rk eqr T).nextMessage =
        some (foldAndMessage s X rk (2 ^ m) eqr (decide (zeta.getD (m - 1) 0 = 0))).2 := by
  simp [bindAll, h, hm, Table.bind, hX, hs]

theorem length_roundMsg (zeta : List E) (m : Nat) (d : Driver) :
    (roundMsg zeta m d).2.1.length = d.tables.length := by
  rw [roundMsg, messages_eq, List.length_map]

theorem roundMsg_tables (zeta : List E) (m : Nat) (d : Driver) {t : Nat} (ht : t < d.tables.length) :
    (roundMsg zeta m d).2.1.getD t default =
      if m < (d.tables.getD t default).tau then
        ((d.tables.getD t default).message d.eqr m (zeta.getD m 0) 0).2.1
      else d.tables.getD t default := by
  rw [roundMsg, messages_eq]
  exact list_getD_map _ _ ht _ _

theorem getD_set_ne (l : List E) {m j : Nat} (x : E) (h : j ≠ m) : (l.set m x).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem getD_set_eq (l : List E) {m : Nat} (x : E) (h : m < l.length) : (l.set m x).getD m 0 = x := by
  simp [List.getD_eq_getElem?_getD, h]

section

variable {S : Setup} (hS : S.Ok)
include hS

theorem trel_step {m : Nat} {d : Driver} {st : TableState} (hR : Rel S (m + 1) d st) {t : Nat}
    (ht : t < 6) (rk : E) :
    TRel S m (nextDriver S.zeta m d rk) (tableFold S.zeta S.logs st rk) t := by
  have hT := hR.table t ht
  have hfree := hR.free
  have hlen := hR.length
  have hchi := hR.chi
  have hmn : m < S.n := by have := hR.le; omega
  have hzm : m < S.zeta.length := by have := hS.n_le; omega
  have hfold := hT.folded
  set T := d.tables.getD t default with hTdef
  set T1 := (roundMsg S.zeta m d).2.1.getD t default with hT1def
  have hget : (nextDriver S.zeta m d rk).tables.getD t default =
      bindAll S.zeta m rk (shrinkEqHigh d.eqr) T1 :=
    list_getD_map _ _ (by rw [length_roundMsg, hlen]; exact ht) _ _
  have hT1 : T1 = if m < S.h t then (T.message d.eqr m (S.zeta.getD m 0) 0).2.1 else T := by
    rw [hT1def, roundMsg_tables _ _ _ (by rw [hlen]; exact ht), ← hTdef, hT.tau]
  have hcolsF : (tableFold S.zeta S.logs st rk).cols.getD t #[] =
      if m < S.h t then (st.cols.getD t #[]).map (foldHigh rk) else st.cols.getD t #[] := by
    simp only [tableFold, hfree, Nat.add_sub_cancel]
    exact getD_ofFn6 _ ht _
  have hwF : (tableFold S.zeta S.logs st rk).weights.getD t 0 =
      st.weights.getD t 0 * tableFactor S.zeta (S.h t) m rk := by
    simp only [tableFold, hfree, Nat.add_sub_cancel]
    exact getD_ofFn6 _ ht _
  obtain ⟨btau, bform, bcols, bweight⟩ := bindAll_fields S.zeta m rk (shrinkEqHigh d.eqr) T1
  have h1 : T1.tau = S.h t ∧ T1.form = S.summ t ∧ T1.cols = S.mcols t ∧
      T1.weight = st.weights.getD t 0 := by
    rw [hT1]
    split
    · rename_i hact
      obtain ⟨-, -, mtau, mweight, mform, mcols, -⟩ := message_active hS hR ht hact
      exact ⟨mtau.trans hT.tau, mform.trans hT.form, mcols.trans hT.cols, mweight.trans hT.weight⟩
    · exact ⟨hT.tau, hT.form, hT.cols, hT.weight⟩
  -- the folded columns
  have hfold' : (tableFold S.zeta S.logs st rk).cols.getD t #[] =
      (S.F t).map (foldDown (d.chi.set m rk) m (S.h t - m)) := by
    rw [hcolsF, hfold]
    split
    · rename_i hact
      rw [Array.map_map]
      congr 1
      funext a
      simp only [Function.comp]
      rw [show S.h t - m = (S.h t - (m + 1)) + 1 by omega, foldDown_succ', getD_set_eq _ _ (by omega)]
      congr 1
      exact foldDown_congr (fun j hj _ ↦ (getD_set_ne d.chi rk (m := m) (j := j) (by omega)).symm) _
    · rw [show S.h t - (m + 1) = 0 by omega, show S.h t - m = 0 by omega, map_foldDown_zero,
        map_foldDown_zero]
  refine ⟨?_, ?_, ?_, ?_, hfold', ?_, ?_⟩
  · rw [hget, btau, h1.1]
  · rw [hget, bform, h1.2.1]
  · rw [hget, bcols, h1.2.2.1]
  · rw [hget, bweight, h1.2.2.2, hwF, h1.1]
    rfl
  · intro hle
    have hnact : ¬m < S.h t := by omega
    obtain ⟨hnone, hk⟩ := hT.waiting (by omega)
    have hT1' : T1 = T := by rw [hT1]; simp only [hnact, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [hget, bindAll_waiting _ _ _ _ _ (by rw [h1.1]; exact hnact), hT1', hnone]
    · rw [hwF, hk]
      simp only [tableFactor, hnact, ↓reduceIte, nextDriver]
  · intro hact hm
    have hact' : m < S.h t := by omega
    obtain ⟨-, -, -, -, -, -, -, X, hX, hrep⟩ := message_active hS hR ht hact'
    have hT1' : T1 = (T.message d.eqr m (S.zeta.getD m 0) 0).2.1 := by
      rw [hT1]; simp only [hact', ↓reduceIte]
    rw [← hT1'] at hX
    obtain ⟨bst, bnext⟩ := bindAll_active S.zeta m rk (shrinkEqHigh d.eqr) T1 X (S.summ t) h1.2.1
      (by rw [h1.1]; exact hact') hm hX
    have heqr : shrinkEqHigh d.eqr = eqTable (S.zeta.take (m - 1)) := by
      rw [hR.eqr (by omega), Nat.add_sub_cancel,
        show S.zeta.take m = S.zeta.take (m - 1) ++ [S.zeta.getD (m - 1) 0] by
          rw [← take_succ_eq (by omega), Nat.sub_add_cancel hm],
        shrinkEqHigh_eqTable]
    have hsum : ∑ x ∈ Finset.range (2 ^ (m - 1)), (eqTable (S.zeta.take (m - 1))).getD x 0 = 1 := by
      have := sum_eqTable (S.zeta.take (m - 1))
      rwa [show (S.zeta.take (m - 1)).length = m - 1 by simp; omega] at this
    obtain ⟨frep, fmsg⟩ := foldAndMessage_spec (S.summ t) (m := m) hm hrep rk
      (shrinkEqHigh d.eqr) (by rw [heqr]; exact hsum) (decide (S.zeta.getD (m - 1) 0 = 0))
    have hF := size_folded hS ht (f := m + 1) (by omega) d.chi
    rw [← hfold] at hF
    have hrows : ∀ y < 2 * 2 ^ (m - 1),
        rowsOf ((tableFold S.zeta S.logs st rk).cols.getD t #[]) y =
          foldRow (rowsOf (st.cols.getD t #[])) (2 ^ m) rk y := by
      intro y hy
      have hy' : y < 2 ^ m := by
        rw [show 2 * 2 ^ (m - 1) = 2 ^ m by rw [← pow_succ']; congr 1; omega] at hy; exact hy
      funext i
      rw [hcolsF]
      simp only [hact', ↓reduceIte]
      rw [rowsOf_map_foldHigh _ rk hF hy' i]
      rfl
    refine ⟨_, by rw [hget]; exact bst, frep.congr hrows, ?_⟩
    rw [hget, bnext, fmsg, msgSem_congr _ _ hrows, heqr]

end

section

variable {S : Setup} (hS : S.Ok)
include hS

theorem deg2_of_ok : Deg2 S.terms := fun t ht ↦ (hS.rep t ht).2

theorem eqr_step {m : Nat} {d : Driver} {st : TableState} (hR : Rel S (m + 1) d st) (hm : 1 ≤ m) :
    shrinkEqHigh d.eqr = eqTable (S.zeta.take (m - 1)) := by
  have hzm : m < S.zeta.length := by have := hR.le; have := hS.n_le; omega
  rw [hR.eqr (by omega), Nat.add_sub_cancel,
    show S.zeta.take m = S.zeta.take (m - 1) ++ [S.zeta.getD (m - 1) 0] by
      rw [← take_succ_eq (by omega), Nat.sub_add_cancel hm],
    shrinkEqHigh_eqTable]

/-- The round's sums: the cofactor's endpoint and quadratic coefficient, and the joined tables'
sums. -/
theorem roundMsg_spec {m : Nat} {d : Driver} {st : TableState} (hR : Rel S (m + 1) d st) :
    (roundMsg S.zeta m d).1 =
        (if S.zeta.getD m 0 = 0 then W S.zeta S.logs S.terms st 0 + W S.zeta S.logs S.terms st 1 +
          W S.zeta S.logs S.terms st 2 else W S.zeta S.logs S.terms st 0,
          W S.zeta S.logs S.terms st 2) ∧
      (roundMsg S.zeta m d).2.2 = ∑ t ∈ Finset.range 6, if m < S.h t then S.sig0 t else 0 := by
  have hfree := hR.free
  have hlen := hR.length
  have hW : ∀ j, W S.zeta S.logs S.terms st j =
      ∑ t ∈ Finset.range 6, if m < S.h t then st.weights.getD t 0 * S.A st m t j else 0 := by
    intro j; simp only [W, ap, Setup.A, Setup.h, Setup.tm, hfree, Nat.add_sub_cancel]
  rw [roundMsg, messages_eq]
  simp only [list_sum_getD, hlen]
  rw [hW, hW, hW]
  have hmsg1 : ∀ t ∈ Finset.range 6,
      (if m < (d.tables.getD t default).tau then (d.tables.getD t default).weight *
        ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).1.1 else 0) =
      if m < S.h t then st.weights.getD t 0 * (if S.zeta.getD m 0 = 0 then
        S.A st m t 0 + S.A st m t 1 + S.A st m t 2 else S.A st m t 0) else 0 := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    rw [(hR.table t ht).tau]
    split
    · rename_i hact
      rw [(message_active hS hR ht hact).1, (hR.table t ht).weight]
    · rfl
  have hmsg2 : ∀ t ∈ Finset.range 6,
      (if m < (d.tables.getD t default).tau then (d.tables.getD t default).weight *
        ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).1.2 else 0) =
      if m < S.h t then st.weights.getD t 0 * S.A st m t 2 else 0 := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    rw [(hR.table t ht).tau]
    split
    · rename_i hact
      rw [(message_active hS hR ht hact).1, (hR.table t ht).weight]
    · rfl
  have hwt : ∀ t ∈ Finset.range 6,
      (if m < (d.tables.getD t default).tau then
        ((d.tables.getD t default).message d.eqr m (S.zeta.getD m 0) 0).2.2 else 0) =
      if m < S.h t then (if S.h t = m + 1 then S.sig0 t else 0) else 0 := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    rw [(hR.table t ht).tau]
    split
    · rename_i hact
      rw [(message_active hS hR ht hact).2.1]
    · rfl
  rw [Finset.sum_congr rfl hmsg1, Finset.sum_congr rfl hmsg2, Finset.sum_congr rfl hwt]
  refine ⟨Prod.ext ?_ rfl, ?_⟩
  · simp only
    by_cases hz : S.zeta.getD m 0 = 0
    · simp only [hz, ite_true, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split <;> simp; ring
    · simp only [hz, ite_false]
  · rw [hR.waiting, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hact : m < S.h t
    · by_cases hj : S.h t = m + 1
      · simp only [eq_true hact, eq_true hj, show (m + 1 < S.h t) = False from eq_false (by omega),
          ↓reduceIte, zero_add]
      · simp only [eq_true hact, eq_false hj, show (m + 1 < S.h t) = True from eq_true (by omega),
          ↓reduceIte, add_zero]
    · simp only [eq_false hact, show (m + 1 < S.h t) = False from eq_false (by omega), ↓reduceIte,
        add_zero]

theorem W_three {st : TableState} : W S.zeta S.logs S.terms st 3 = 0 := by
  unfold W
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have := length_ap S.zeta S.terms (deg2_of_ok hS) st (Finset.mem_range.1 ht)
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  · rfl

theorem U_eq {m : Nat} {d : Driver} {st : TableState} (hR : Rel S (m + 1) d st) :
    U S.logs S.sigma st = d.k * ∑ t ∈ Finset.range 6, if m < S.h t then 0 else S.sig0 t := by
  unfold U
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht := Finset.mem_range.1 ht
  simp only [hR.free, Nat.add_sub_cancel]
  split
  · simp
  · rename_i hact
    have hact' : ¬m < S.h t := hact
    rw [((hR.table t ht).waiting (by omega)).2, hS.sigma t ht (by have := hR.le; omega)]

theorem round_step {m : Nat} {d : Driver} {st : TableState} (hR : Rel S (m + 1) d st) :
    (roundPoly S.zeta m d).eraseIdx 1 = wire none (S.R st) ∧
      ∀ rk, Rel S m (nextDriver S.zeta m d rk) (tableFold S.zeta S.logs st rk) := by
  have hfree := hR.free
  have hlen := hR.length
  have hmn : m < S.n := by have := hR.le; omega
  have hzm : m < S.zeta.length := by have := hS.n_le; omega
  obtain ⟨hmsg, hw⟩ := roundMsg_spec hS hR
  have hc : ∀ j, (S.R st).getD j 0 = (if j = 1 then U S.logs S.sigma st else 0) +
      (1 + S.zeta.getD m 0) * W S.zeta S.logs S.terms st j +
        (if j = 0 then 0 else W S.zeta S.logs S.terms st (j - 1)) := by
    intro j; rw [tableRound_coeffs, hfree, Nat.add_sub_cancel]
  have hc0 : (S.R st).getD 0 0 = (1 + S.zeta.getD m 0) * W S.zeta S.logs S.terms st 0 := by
    rw [hc]; simp only [show (0 : Nat) ≠ 1 by decide, ite_true, ite_false, zero_add, add_zero]
  have hc1 : (S.R st).getD 1 0 = U S.logs S.sigma st +
      (1 + S.zeta.getD m 0) * W S.zeta S.logs S.terms st 1 + W S.zeta S.logs S.terms st 0 := by
    rw [hc]; simp only [show (1 : Nat) ≠ 0 by decide, ite_true, ite_false, Nat.sub_self]
  have hc2 : (S.R st).getD 2 0 =
      (1 + S.zeta.getD m 0) * W S.zeta S.logs S.terms st 2 + W S.zeta S.logs S.terms st 1 := by
    rw [hc]; simp only [show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 0 by decide, ite_false,
      zero_add]
  have hc3 : (S.R st).getD 3 0 = W S.zeta S.logs S.terms st 2 := by
    rw [hc, W_three hS]; simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide,
      ite_false, zero_add, mul_zero]
  have hlen4 := length_tableRound S.zeta S.logs S.terms S.sigma (deg2_of_ok hS) st
  have hkU : d.k * S.tot + d.k * (roundMsg S.zeta m d).2.2 = U S.logs S.sigma st := by
    rw [U_eq hS hR, hw, Setup.tot, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split <;> simp [add_self_E]
  have hcl := hR.claim (by omega)
  have hcu : d.claim + d.k * (roundMsg S.zeta m d).2.2 =
      (1 + S.zeta.getD m 0) * W S.zeta S.logs S.terms st 0 + S.zeta.getD m 0 *
        (W S.zeta S.logs S.terms st 0 + W S.zeta S.logs S.terms st 1 + W S.zeta S.logs S.terms st 2) := by
    rw [hcl, add_assoc _ (d.k * S.tot), hkU, hc1, hc2, hc3]
    grind
  have hpoly : roundPoly S.zeta m d = [(S.R st).getD 0 0, d.claim + (S.R st).getD 2 0 + (S.R st).getD 3 0,
      (S.R st).getD 2 0, (S.R st).getD 3 0] := by
    unfold roundPoly
    rw [hmsg, roundPolynomial_eq _ _ _ _ _ _ hcu, hc0, hc2, hc3]
  refine ⟨?_, fun rk ↦ ?_⟩
  · rw [hpoly, wire_none_four hlen4]
    rfl
  have hsize : ∀ t < 6, st.free - 1 < S.logs.getD t 0 →
      ∀ i < (st.cols.getD t #[]).size, ((st.cols.getD t #[]).getD i #[]).size = 2 ^ st.free := by
    intro t ht hact
    rw [hfree, (hR.table t ht).folded]
    exact size_folded hS ht (by simp only [hfree, Nat.add_sub_cancel] at hact; exact hact) d.chi
  have hσ : ∀ t < 6, S.logs.getD t 0 = st.free - 1 →
      S.sigma.getD t 0 = sig S.zeta (S.terms.getD t []) (st.cols.getD t #[]) (S.logs.getD t 0) := by
    intro t ht hh
    rw [hfree, Nat.add_sub_cancel] at hh
    have hh' : S.h t = m := hh
    rw [(hR.table t ht).folded, show S.h t - (m + 1) = 0 by omega, map_foldDown_zero,
      hS.sigma t ht (by omega)]
  refine ⟨?_, by omega, ?_, ?_, fun t ht ↦ trel_step hS hR ht rk, hw, fun hm ↦ eqr_step hS hR hm, ?_⟩
  · simp [tableFold, hfree]
  · simp [nextDriver, length_roundMsg, hlen]
  · simp [nextDriver, hR.chi]
  · intro hm
    have hch := tableRound_chain S.zeta S.logs S.terms S.sigma st rk (by omega) (by omega) hsize hσ
    have hlen4' := length_tableRound S.zeta S.logs S.terms S.sigma (deg2_of_ok hS)
      (tableFold S.zeta S.logs st rk)
    rw [polyEval_four hlen4, polyEval_four hlen4', polyEval_four hlen4'] at hch
    show polyEvalR (roundPoly S.zeta m d) rk = _
    rw [polyEvalR_eq, hpoly]
    simp only [polyEval, List.foldr_cons, List.foldr_nil, zero_mul, zero_add]
    simp only [mul_zero, add_zero, mul_one, nextDriver] at hch ⊢
    grind

end

end ProverAsm.Model.Table

end
