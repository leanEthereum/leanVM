/-
  LeanVM.Guest.B1.LeanPcs.TreeC

  `lean_pcs_tree`, completely: its body holds at the honest valuation, on a memory that holds what its
  rows fold by and the root's cells, under a call relation that holds of its two calls.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Tree
public import LeanVM.Guest.B1.Place.LqProofP
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Core.Value.Bits

/-!
# `lean_pcs_tree`'s body at its honest valuation

The converse of `pt_unfold`, at the relation. What the level's rows fold by is `level_queries`'
(`lqTabT`), so its honest words and values are `level_queries`' (`lqTabW`, `lqTabVals`,
`lqTabA_complete`).

* `ptVal`: the body's honest valuation: the arguments and the table's buffer, the table's values,
  the range checks', then the calls' (`ptVal_head`, `ptVal_tab`, `ptVal_check`, `ptVal_call`);
* `ptCalls_vals`, `ptCalls_complete`: the calls' honest values by what holds them, and the calls
  and the loads hold at them;
* **`pt_body_complete`**: at that valuation the body holds, under any call relation that holds of
  the arm of `lean_pcs_cap_hints` and of the arm of `lean_pcs_queries` at the honest words, on a
  memory defined below `2^κ` (the two selectors' range checks) that holds the fold challenges, the
  table's words and the root's three cells.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Whir (lqTabT lqTabEnd lqTabOff lqTabLen eqwT gw AllOk)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-! ## The honest valuation -/

/-- The honest values of `lean_pcs_tree`'s arguments and of its table's buffer, its size and its
pointer. -/
noncomputable def ptHeadVals (base folds : ℕ) (queries alphas tabs tab : E) (nq jc jw : ℕ) :
    List E :=
  [queries, alphas, tabs, gen ^ nq, gen ^ jc, gen ^ jw, gw (lqTabLen base folds), tab]

/-- The honest values of the two selectors' range checks. -/
noncomputable def ptCheckVals (rd : Reader) (jc jw : ℕ) : List E :=
  [word 32 0, (rcLow rd jc leanPcsCaps).1, (rcLow rd jc leanPcsCaps).2.1, (rcLow rd jc leanPcsCaps).2.2,
    word 8 0, (rcLow rd jw leanPcsWindows).1, (rcLow rd jw leanPcsWindows).2.1,
    (rcLow rd jw leanPcsWindows).2.2]

/-- The honest values of the calls and the loads: the cap, the pointers to its leaves and to their
flags, the table's pointer `off` words on where it is materialized, the queries' return and the
root's cells. -/
noncomputable def ptCallVals (off : ℕ) (tab cap leaves reached r r0 r1 r2 : E) : List E :=
  [cap, leaves, reached] ++ (if off = 0 then [] else [gw off, tab * gw off]) ++ [r, r0, r1, r2]

/-- **The honest valuation of `lean_pcs_tree`'s body**: the arguments and the table's buffer, the
table's values on the challenges `as` (`lqTabVals`), the range checks', then the calls'. -/
noncomputable def ptVal (rd : Reader) (base folds : ℕ) (queries alphas tabs tab : E)
    (nq jc jw : ℕ) (as : List E) (cap leaves reached r r0 r1 r2 : E) : Val :=
  setl (setl (setl (Val.ofArgs (ptHeadVals base folds queries alphas tabs tab nq jc jw)) 8
    (lqTabVals base as folds)) (lqTabEnd base folds) (ptCheckVals rd jc jw)) (ptCap base folds)
    (ptCallVals (lqTabOff base folds) tab cap leaves reached r r0 r1 r2)

section PtVal

variable {rd : Reader} {base folds : ℕ} {queries alphas tabs tab : E} {nq jc jw : ℕ}
  {as : List E} {cap leaves reached r r0 r1 r2 : E}

theorem ptVal_head {j : ℕ} (hj : j < 8) :
    ptVal rd base folds queries alphas tabs tab nq jc jw as cap leaves reached r r0 r1 r2 (.n j) =
      (ptHeadVals base folds queries alphas tabs tab nq jc jw).getD j 0 := by
  have hE := lqTabVals_length base as folds
  unfold ptVal setl
  rw [set_n_lt (by unfold ptCap; omega), set_n_lt (by omega), set_n_lt hj]
  rfl

theorem ptVal_tab {j : ℕ} (hj : j < (lqTabVals base as folds).length) :
    ptVal rd base folds queries alphas tabs tab nq jc jw as cap leaves reached r r0 r1 r2
        (.n (8 + j)) = (lqTabVals base as folds).getD j 0 := by
  have hE := lqTabVals_length base as folds
  unfold ptVal setl
  rw [set_n_lt (by unfold ptCap; omega), set_n_lt (by omega),
    set_n_in (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]

theorem ptVal_check {j : ℕ} (hj : j < 8) :
    ptVal rd base folds queries alphas tabs tab nq jc jw as cap leaves reached r r0 r1 r2
        (.n (lqTabEnd base folds + j)) = (ptCheckVals rd jc jw).getD j 0 := by
  unfold ptVal setl
  rw [set_n_lt (by unfold ptCap; omega),
    set_n_in (Nat.le_add_right _ _) (by show _ < _ + 8; omega), Nat.add_sub_cancel_left]

theorem ptVal_call {j : ℕ}
    (hj : j < (ptCallVals (lqTabOff base folds) tab cap leaves reached r r0 r1 r2).length) :
    ptVal rd base folds queries alphas tabs tab nq jc jw as cap leaves reached r r0 r1 r2
        (.n (ptCap base folds + j)) =
      (ptCallVals (lqTabOff base folds) tab cap leaves reached r r0 r1 r2).getD j 0 := by
  unfold ptVal setl
  rw [set_n_in (Nat.le_add_right _ _) (Nat.add_lt_add_left hj _), Nat.add_sub_cancel_left]

end PtVal

/-! ## The calls -/

/-- **The honest values of the calls and the loads, by what holds them**, from the cap's value
`k`, the table's pointer `off` words on: the cap and its two pointers, the pointer materialized
(`EqwOk`), the queries' return and the root's cells after it. -/
theorem ptCalls_vals {σ : Val} {k off : ℕ} {tab cap leaves reached r r0 r1 r2 : E}
    (hσ : ∀ j < (ptCallVals off tab cap leaves reached r r0 r1 r2).length,
      σ (.n (k + j)) = (ptCallVals off tab cap leaves reached r r0 r1 r2).getD j 0)
    (h7 : σ (.n 7) = tab) :
    σ (.n k) = cap ∧ σ (.n (k + 1)) = leaves ∧ σ (.n (k + 2)) = reached ∧ EqwOk σ off (k + 3) ∧
      σ (.n (eqwT off (k + 3)).2.2) = r ∧ σ (.n ((eqwT off (k + 3)).2.2 + 1)) = r0 ∧
      σ (.n ((eqwT off (k + 3)).2.2 + 2)) = r1 ∧ σ (.n ((eqwT off (k + 3)).2.2 + 3)) = r2 := by
  by_cases h0 : off = 0
  · subst h0
    have e : ptCallVals 0 tab cap leaves reached r r0 r1 r2 =
        [cap, leaves, reached, r, r0, r1, r2] := rfl
    rw [e] at hσ
    simp only [eqwT_zero]
    exact ⟨hσ 0 (by simp), hσ 1 (by simp), hσ 2 (by simp), fun h ↦ absurd rfl h,
      hσ 3 (by simp), hσ 4 (by simp), hσ 5 (by simp), hσ 6 (by simp)⟩
  · have e : ptCallVals off tab cap leaves reached r r0 r1 r2 =
        [cap, leaves, reached, gw off, tab * gw off, r, r0, r1, r2] := by
      rw [ptCallVals, ite_eq_right h0]
      rfl
    rw [e] at hσ
    have e3 : σ (.n (k + 3)) = gw off := hσ 3 (by simp)
    have e4 : σ (.n (k + 3 + 1)) = tab * gw off := hσ 4 (by simp)
    simp only [eqwT_pos h0]
    exact ⟨hσ 0 (by simp), hσ 1 (by simp), hσ 2 (by simp),
      fun _ ↦ ⟨e3, by rw [e4, h7, e3]⟩, hσ 5 (by simp), hσ 6 (by simp), hσ 7 (by simp),
      hσ 8 (by simp)⟩

/-- **`lean_pcs_tree`'s calls and loads hold at their honest values**, from the cap's value `k`, the
table's pointer `off` words on: under a call relation that holds of the two arms, on a memory that
holds the root's three cells. The returned values hold those cells. -/
theorem ptCalls_complete {C : CallRel} {rd : Reader} {σ : Val} {k off : ℕ} {queries : List FnId}
    (hoff : off < u128Bound) {tab cap leaves reached r r0 r1 r2 : E}
    (hσ : ∀ j < (ptCallVals off tab cap leaves reached r r0 r1 r2).length,
      σ (.n (k + j)) = (ptCallVals off tab cap leaves reached r r0 r1 r2).getD j 0)
    (h7 : σ (.n 7) = tab)
    (hcap : ∃ (j : ℕ) (hj : j < capHintsFns.length), σ (.n 4) = ofK (addressOfIndex j) ∧
      C capHintsFns[j] [] [cap, leaves, reached])
    (hq : ∃ (j : ℕ) (hj : j < queries.length), σ (.n 5) = ofK (addressOfIndex j) ∧
      C queries[j] [leaves, reached, tab * gen ^ off, σ (.n 0), σ (.n 2), σ (.n 3)] [r])
    (l0 : LoadHolds rd cap 3 r0) (l1 : LoadHolds rd cap 4 r1) (l2 : LoadHolds rd cap 5 r2) :
    (∀ (next : Prop) (kret : List E → Prop), next →
        Stmt.HoldsList C rd σ (ptCalls k off queries).1 next kret) ∧
      (ptRets (ptCalls k off queries).2.2).map σ = [r0, r1, r2] := by
  obtain ⟨e0, e1, e2, hw, er, er0, er1, er2⟩ := ptCalls_vals hσ h7
  refine ⟨fun next kret hn ↦ ?_, ?_⟩
  · rw [holdsList_ptCalls, e0, e1, e2, hw.val hoff, h7, er, er0, er1, er2]
    exact ⟨hcap, hw, hq, l0, l1, l2, hn⟩
  · show [σ (.n ((eqwT off (k + 3)).2.2 + 1)), σ (.n ((eqwT off (k + 3)).2.2 + 2)),
      σ (.n ((eqwT off (k + 3)).2.2 + 3))] = _
    rw [er0, er1, er2]

/-! ## The body -/

/-- **`lean_pcs_tree`'s body holds at its honest valuation**, under a call relation that holds of its
two calls: on a memory defined below `2^κ`, `3 ≤ κ`, that holds the `folds` challenges at
`alphas`, what the rows fold by at `tab` (`lqTabW`) and the root's three cells at the cells `3` to
`5` of `cap`, for the cap's selector `g^jc` and the windows' `g^jw`, where the arm `jc` of
`lean_pcs_cap_hints` returns the cap and the pointers `leaves` and `reached`, and the arm `jw` of
`lean_pcs_queries` holds on those pointers, the table where the rows read it, the query records, the
tables and `n_g`. It returns the root's cells. -/
theorem pt_body_complete {κ : ℕ} (hκ : 3 ≤ κ) {rd : Reader} (hlow : LowDef κ rd) {C : CallRel}
    {base folds : ℕ} (hf : 1 ≤ folds) (hb6 : base = 1 → folds = 6) (hfl : 2 ^ folds - 2 < 64)
    {queries alphas tabs tab cap leaves reached r r0 r1 r2 : E} {nq jc jw : ℕ} {as : List E}
    (has : as.length = folds) (hal : ReadsAt rd alphas as)
    (htab : ReadsAt rd tab (lqTabW base as folds))
    (hjc : jc < leanPcsCaps) (hjw : jw < leanPcsWindows)
    (hhint : C (capHintsFns.getD jc 0) [] [cap, leaves, reached])
    (hq : C ((leanPcsQueriesFns base).getD jw 0)
      [leaves, reached, tab * gen ^ lqTabOff base folds, queries, tabs, gen ^ nq] [r])
    (l0 : LoadHolds rd cap 3 r0) (l1 : LoadHolds rd cap 4 r1) (l2 : LoadHolds rd cap 5 r2) :
    Stmt.HoldsList C rd
      (ptVal rd base folds queries alphas tabs tab nq jc jw as cap leaves reached r r0 r1 r2)
      (ptBody base folds) False (· = [r0, r1, r2]) := by
  set σ := ptVal rd base folds queries alphas tabs tab nq jc jw as cap leaves reached r r0 r1 r2
    with hσ
  have H : ∀ j, j < 8 →
      σ (.n j) = (ptHeadVals base folds queries alphas tabs tab nq jc jw).getD j 0 :=
    fun j hj ↦ ptVal_head hj
  have K : ∀ j, j < 8 → σ (.n (lqTabEnd base folds + j)) = (ptCheckVals rd jc jw).getD j 0 :=
    fun j hj ↦ ptVal_check hj
  have a0 : σ (.n 0) = queries := H 0 (by omega)
  have a1 : σ (.n 1) = alphas := H 1 (by omega)
  have a2 : σ (.n 2) = tabs := H 2 (by omega)
  have a3 : σ (.n 3) = gen ^ nq := H 3 (by omega)
  have a4 : σ (.n 4) = gen ^ jc := H 4 (by omega)
  have a5 : σ (.n 5) = gen ^ jw := H 5 (by omega)
  have a7 : σ (.n 7) = tab := H 7 (by omega)
  have hK : (8 : ℕ) ≤ 2 ^ κ := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hκ)
  have h32 : word 32 0 = ofK (addressOfIndex 5) :=
    (word_two_pow (a := 5) (by decide)).trans (gen_pow_eq_ofK 5)
  have h8 : word 8 0 = ofK (addressOfIndex 3) :=
    (word_two_pow (a := 3) (by decide)).trans (gen_pow_eq_ofK 3)
  have hl4 : jw < (leanPcsQueriesFns base).length := by cases base <;> exact hjw
  have hl6 : jc < capHintsFns.length := hjc
  rw [List.getD_eq_getElem capHintsFns 0 hl6] at hhint
  rw [List.getD_eq_getElem (leanPcsQueriesFns base) 0 hl4] at hq
  obtain ⟨hC, hR⟩ := ptCalls_complete (C := C) (rd := rd) (σ := σ) (k := ptCap base folds)
    (queries := leanPcsQueriesFns base) (lqTabOff_lt hfl) (fun j hj ↦ ptVal_call hj) a7
    ⟨jc, hl6, a4.trans (gen_pow_eq_ofK jc), hhint⟩
    ⟨jw, hl4, a5.trans (gen_pow_eq_ofK jw), by rw [a0, a2, a3]; exact hq⟩ l0 l1 l2
  unfold ptBody ptPre ptC
  rw [holdsList_append, holdsList_append, holdsList_append, holdsList_atoms (lqTabT_atoms _ _),
    holdsList_atoms (ptChecks_atoms _)]
  refine ⟨?_, ?_, hC _ _ (by simp only [Stmt.HoldsList, Stmt.Holds]; exact hR)⟩
  · -- what the rows fold by
    have hok : AllOk C rd σ (lqTabT base folds) := by
      rw [lqTabT_eq, Whir.allOk_append]
      refine ⟨fun s hs ↦ ?_, lqTabA_complete hf hb6 has (by rw [a1]; exact hal)
        (by rw [a7]; exact htab) fun j hj ↦ ptVal_tab hj⟩
      simp only [Whir.osHeap, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact H 6 (by omega)
      · trivial
    exact fun a ha ↦ Whir.allOk_atom hok a ha
  · -- the two selectors' range checks
    intro a ha
    simp only [ptChecks, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    have k0 : σ (.n (lqTabEnd base folds)) = word 32 0 := K 0 (by omega)
    rcases ha with rfl | rfl | rfl | rfl
    · exact k0
    · show LoadHolds rd (σ (.n 4)) 0 (σ (.n (lqTabEnd base folds + 2))) ∧
        σ (.n (lqTabEnd base folds)) = σ (.n 4) * σ (.n (lqTabEnd base folds + 1)) ∧
        LoadHolds rd (σ (.n (lqTabEnd base folds + 1))) 0 (σ (.n (lqTabEnd base folds + 3)))
      rw [a4, k0, K 1 (by omega), K 2 (by omega), K 3 (by omega)]
      show LoadHolds rd (gen ^ jc) 0 _ ∧ word 32 0 = gen ^ jc * _ ∧ _
      rw [gen_pow_eq_ofK, h32]
      exact rc_complete_low hlow (K := leanPcsCaps) (le_trans (by decide) hK) hjc
    · exact K 4 (by omega)
    · show LoadHolds rd (σ (.n 5)) 0 (σ (.n (lqTabEnd base folds + 4 + 2))) ∧
        σ (.n (lqTabEnd base folds + 4)) = σ (.n 5) * σ (.n (lqTabEnd base folds + 4 + 1)) ∧
        LoadHolds rd (σ (.n (lqTabEnd base folds + 4 + 1))) 0
          (σ (.n (lqTabEnd base folds + 4 + 3)))
      rw [a5, K 4 (by omega), show lqTabEnd base folds + 4 + 2 = lqTabEnd base folds + 6 from rfl,
        show lqTabEnd base folds + 4 + 1 = lqTabEnd base folds + 5 from rfl,
        show lqTabEnd base folds + 4 + 3 = lqTabEnd base folds + 7 from rfl, K 5 (by omega),
        K 6 (by omega), K 7 (by omega)]
      show LoadHolds rd (gen ^ jw) 0 _ ∧ word 8 0 = gen ^ jw * _ ∧ _
      rw [gen_pow_eq_ofK, h8]
      exact rc_complete_low hlow (K := leanPcsWindows) (le_trans (by decide) hK) hjw

end
end LeanVM.Guest.B1.LeanPcs
