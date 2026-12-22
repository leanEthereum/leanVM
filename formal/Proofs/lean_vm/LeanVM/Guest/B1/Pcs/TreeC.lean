/-
  LeanVM.Guest.B1.Pcs.TreeC

  `pcs_tree`, completely: its body holds at the honest valuation, on a memory that holds the eq
  table and the root's cells, under a call relation that holds of its three calls.
-/

module

public import LeanVM.Guest.B1.Pcs.Tree
public import LeanVM.Guest.B1.Pcs.CapPushes
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Tactic.Ring

/-!
# `pcs_tree`'s body at its honest valuation

The converse of `pt_unfold`, at the relation.

* `eqTable`: the words `eqtree` writes, its levels one after another, with `eqTable_level` and
  `eqTable_last`, where each level lies in memory;
* `eqtreeAt`: `eqtree`'s honest values by their offset from its first one (`eqtreeAt_head`,
  `eqtreeAt_level`);
* `ptVal`: the body's honest valuation: the head's values, `eqtree`'s, then the tail's
  (`ptVal_head`, `ptVal_eqtree`, `ptVal_tail`);
* **`pt_body_complete`**: at that valuation the body holds, under any call relation that holds of
  the arm of `pcs_cap_hints`, of `pcs_cap` and of the arm of `pcs_queries` at the honest words, on a
  memory defined below `2^κ` (the two selectors' range checks) that holds the fold challenges, the
  eq table and the root's three cells.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

/-! ## The eq table -/

/-- **The eq table of the challenges `as`**, as `eqtree` writes it: its levels one after another,
the level of the first `t + 1` challenges `2^(t + 1)` words. -/
def eqTable (as : List E) : List E :=
  (List.range as.length).flatMap fun t ↦ eqKernel (as.take (t + 1))

private theorem eqOff_succ (as : List E) (c : ℕ) (hc : c < as.length) :
    2 ^ (c + 1 + 1) - 2 = 2 ^ (c + 1) - 2 + (eqKernel (as.take (c + 1))).length := by
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  rw [eqKernel_length, List.length_take, Nat.min_eq_left (by omega), pow_succ 2 (c + 1), pow_succ]
  omega

/-- The eq table of `n` challenges has `2^(n + 1) - 2` words. -/
theorem length_eqTable (as : List E) : (eqTable as).length = 2 ^ (as.length + 1) - 2 :=
  length_flatMap_range_off (off := fun t ↦ 2 ^ (t + 1) - 2) rfl _ (eqOff_succ as)

/-- The level of the first `t + 1` challenges, in the eq table at `p`. -/
theorem eqTable_block {rd : Reader} {p : E} {as : List E} (h : ReadsAt rd p (eqTable as)) {t : ℕ}
    (ht : t < as.length) :
    ReadsAt rd (p * gen ^ (2 ^ (t + 1) - 2)) (eqKernel (as.take (t + 1))) :=
  readsAt_flatMap_range (off := fun t ↦ 2 ^ (t + 1) - 2) rfl (eqOff_succ as) h t ht

/-- **A word of a level of the eq table at `p`**, as `eqtree` reads and writes it. -/
theorem eqTable_level {rd : Reader} {p : E} {as : List E} (h : ReadsAt rd p (eqTable as)) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ as.length) {i : ℕ} (hi : i < 2 ^ t) :
    LoadHolds rd p (2 ^ t - 2 + i) ((eqKernel (as.take t)).getD i 0) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hl : i < (eqKernel (as.take (t + 1))).length := by
    rw [eqKernel_length, List.length_take, Nat.min_eq_left (by omega)]
    exact hi
  have hb := eqTable_block h (t := t) (by omega) i hl
  rw [← List.getD_eq_getElem _ 0 hl] at hb
  exact (loadHolds_mul_gen_pow rd p _ i _).mp hb

/-- **The eq table's last level**, the challenges' own, where the queries' rows read it. -/
theorem eqTable_last {rd : Reader} {p : E} {as : List E} (h : ReadsAt rd p (eqTable as))
    (hn : 1 ≤ as.length) : ReadsAt rd (p * gen ^ (2 ^ as.length - 2)) (eqKernel as) := by
  have hb := eqTable_block h (t := as.length - 1) (by omega)
  rwa [Nat.sub_add_cancel hn, List.take_length] at hb

/-! ## `eqtree`'s honest values -/

/-- The offset of level `t ≥ 1`'s values from `eqtree`'s first value. -/
def eqtreeOff (t : ℕ) : ℕ := 3 * t + 3 * 2 ^ t - 6

theorem eqtreeS_eq (b : ℕ) {t : ℕ} (ht : 1 ≤ t) : eqtreeS b t = b + eqtreeOff t := by
  have h2 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  unfold eqtreeS eqtreeOff
  omega

theorem eqtreeOff_succ {t : ℕ} (ht : 1 ≤ t) : eqtreeOff (t + 1) = eqtreeOff t + (3 + 3 * 2 ^ t) := by
  have h2 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  unfold eqtreeOff
  rw [pow_succ]
  omega

theorem eqtreeOff_mono {s t : ℕ} (h : s ≤ t) : eqtreeOff s ≤ eqtreeOff t := by
  have h2 : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h
  unfold eqtreeOff
  omega

theorem eqtreeOff_ge {t : ℕ} (ht : 1 ≤ t) : 3 ≤ eqtreeOff t := by
  have h2 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  unfold eqtreeOff
  omega

/-- **`eqtree`'s honest value at the offset `j`** from its first one, of the challenges `rs`, for
levels up to `T`: the head's three values, then each level's (`eqtreeLvlVal`). -/
def eqtreeAt (rs : List E) : ℕ → ℕ → E
  | 0, j => [rs.getD 0 0, 1, 1 + rs.getD 0 0].getD j 0
  | T + 1, j =>
    if eqtreeOff (T + 1) ≤ j then eqtreeLvlVal rs (T + 1) (j - eqtreeOff (T + 1))
    else eqtreeAt rs T j

theorem eqtreeAt_head (rs : List E) : ∀ (T : ℕ) {j : ℕ}, j < 3 →
    eqtreeAt rs T j = [rs.getD 0 0, 1, 1 + rs.getD 0 0].getD j 0
  | 0, _, _ => rfl
  | T + 1, j, hj => by
    have := eqtreeOff_ge (t := T + 1) (by omega)
    rw [eqtreeAt, ite_eq_right (by omega), eqtreeAt_head rs T hj]

theorem eqtreeAt_level (rs : List E) : ∀ (T : ℕ) {t : ℕ}, 1 ≤ t → t ≤ T → ∀ {k : ℕ},
    k < 3 + 3 * 2 ^ t → eqtreeAt rs T (eqtreeOff t + k) = eqtreeLvlVal rs t k
  | 0, t, h1, h2, _, _ => by omega
  | T + 1, t, h1, h2, k, hk => by
    rw [eqtreeAt]
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · have hs := eqtreeOff_succ h1
      have hm := eqtreeOff_mono (s := t + 1) (t := T + 1) (by omega)
      rw [ite_eq_right (by omega), eqtreeAt_level rs T h1 (by omega) hk]

/-! ## The honest valuation -/

/-- The honest values of `pcs_tree`'s body before the eq table: its six arguments, the eq table's
size and buffer, and the two selectors' range checks. -/
noncomputable def ptHeadVals (rd : Reader) (folds : ℕ) (queries alphas tabs eqs : E)
    (nq jc jw : ℕ) : List E :=
  [queries, alphas, tabs, gen ^ nq, gen ^ jc, gen ^ jw, ptEqsG folds, eqs,
    word 32 0, (rcLow rd jc pcsCaps).1, (rcLow rd jc pcsCaps).2.1, (rcLow rd jc pcsCaps).2.2,
    word 8 0, (rcLow rd jw pcsWindows).1, (rcLow rd jw pcsWindows).2.1,
    (rcLow rd jw pcsWindows).2.2]

/-- The honest values of the body after the eq table: the cap, its flags and the count of its
leaves, the leaves' and their flags' pointers, the eq table's last level, the queries' return and
the root's cells. -/
def ptTailVals (folds : ℕ) (eqs cap flags nodes r r0 r1 r2 : E) : List E :=
  [cap, flags, nodes, nodes * nodes, nodes * nodes * nodes, cap * (nodes * nodes * nodes),
    flags * nodes, word (2 ^ (2 ^ folds - 2)) 0, eqs * word (2 ^ (2 ^ folds - 2)) 0, r, r0, r1,
    r2]

/-- **The honest valuation of `pcs_tree`'s body**: the head's values, `eqtree`'s on the
challenges `as`, then the tail's. -/
noncomputable def ptVal (rd : Reader) (folds : ℕ) (queries alphas tabs eqs : E) (nq jc jw : ℕ)
    (as : List E) (cap flags nodes r r0 r1 r2 : E) : Val :=
  setl (setv (Val.ofArgs (ptHeadVals rd folds queries alphas tabs eqs nq jc jw)) 16
    (ptCap folds - 16) (eqtreeAt as (folds - 1))) (ptCap folds)
    (ptTailVals folds eqs cap flags nodes r r0 r1 r2)

theorem ptCap_eq {folds : ℕ} (hf : 1 ≤ folds) : ptCap folds = 16 + eqtreeOff folds :=
  eqtreeS_eq 16 hf

section PtVal

variable {rd : Reader} {folds : ℕ} {queries alphas tabs eqs : E} {nq jc jw : ℕ} {as : List E}
  {cap flags nodes r r0 r1 r2 : E}

theorem ptVal_head (hf : 1 ≤ folds) {j : ℕ} (hj : j < 16) :
    ptVal rd folds queries alphas tabs eqs nq jc jw as cap flags nodes r r0 r1 r2 (.n j) =
      (ptHeadVals rd folds queries alphas tabs eqs nq jc jw).getD j 0 := by
  have hk := ptCap_eq hf
  unfold ptVal setl
  rw [set_n_lt (by omega), set_n_lt hj]
  rfl

theorem ptVal_eqtree {j : ℕ} (hj : 16 + j < ptCap folds) :
    ptVal rd folds queries alphas tabs eqs nq jc jw as cap flags nodes r r0 r1 r2
        (.n (16 + j)) = eqtreeAt as (folds - 1) j := by
  unfold ptVal setl
  rw [set_n_lt hj, set_n_in (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]

theorem ptVal_tail {j : ℕ} (hj : j < 13) :
    ptVal rd folds queries alphas tabs eqs nq jc jw as cap flags nodes r r0 r1 r2
        (.n (ptCap folds + j)) = (ptTailVals folds eqs cap flags nodes r r0 r1 r2).getD j 0 := by
  unfold ptVal setl
  rw [set_n_in (Nat.le_add_right _ _) (by show _ < _ + 13; omega), Nat.add_sub_cancel_left]

end PtVal

/-! ## The body -/

/-- **`pcs_tree`'s body holds at its honest valuation**, under a call relation that holds of its
three calls: on a memory defined below `2^κ`, `3 ≤ κ`, that holds the `folds` challenges at
`alphas`, their eq table at `eqs` and the root's three cells at the cells `3` to `5` of `cap`, for
the cap's selector `g^jc` and the windows' `g^jw`, where the arm `jc` of `pcs_cap_hints` returns
the cap, its flags and `g^(2^(jc + PCS_CAP_MIN))`, `pcs_cap` holds on them and the arm `jw` of
`pcs_queries` on the cap's leaves, their flags, the eq table's last level, the query records, the
tables and `n_g`. It returns the root's cells. -/
theorem pt_body_complete {κ : ℕ} (hκ : 3 ≤ κ) {rd : Reader} (hlow : LowDef κ rd) {C : CallRel}
    {base folds : ℕ} (hf : 1 ≤ folds) (hfl : 2 ^ folds - 2 < 64)
    {queries alphas tabs eqs cap flags r r0 r1 r2 : E} {nq jc jw : ℕ} {as : List E}
    (has : as.length = folds) (hal : ReadsAt rd alphas as) (heq : ReadsAt rd eqs (eqTable as))
    (hjc : jc < pcsCaps) (hjw : jw < pcsWindows)
    (hhint : C (capHintsFns.getD jc 0) [] [cap, flags, gen ^ 2 ^ (jc + pcsCapMin)])
    (hcap : C fn_idx% «pcs_cap» [cap, flags, gen ^ 2 ^ (jc + pcsCapMin)] [])
    (hq : C ((pcsQueriesFns base).getD jw 0)
      [cap * gen ^ (3 * 2 ^ (jc + pcsCapMin)), flags * gen ^ 2 ^ (jc + pcsCapMin),
        eqs * gen ^ (2 ^ folds - 2), queries, tabs, gen ^ nq] [r])
    (l0 : LoadHolds rd cap 3 r0) (l1 : LoadHolds rd cap 4 r1) (l2 : LoadHolds rd cap 5 r2) :
    Stmt.HoldsList C rd
      (ptVal rd folds queries alphas tabs eqs nq jc jw as cap flags
        (gen ^ 2 ^ (jc + pcsCapMin)) r r0 r1 r2)
      (ptBody base folds) False (· = [r0, r1, r2]) := by
  set N : E := gen ^ 2 ^ (jc + pcsCapMin) with hN
  set σ := ptVal rd folds queries alphas tabs eqs nq jc jw as cap flags N r r0 r1 r2 with hσ
  have H : ∀ j, j < 16 → σ (.n j) = (ptHeadVals rd folds queries alphas tabs eqs nq jc jw).getD j 0 :=
    fun j hj ↦ ptVal_head hf hj
  have T : ∀ j, j < 13 → σ (.n (ptCap folds + j)) =
      (ptTailVals folds eqs cap flags N r r0 r1 r2).getD j 0 := fun j hj ↦ ptVal_tail hj
  have T0 : σ (.n (ptCap folds)) = cap := T 0 (by omega)
  have hK : (8 : ℕ) ≤ 2 ^ κ := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hκ)
  have h32 : word 32 0 = ofK (addressOfIndex 5) :=
    (word_two_pow (a := 5) (by decide)).trans (gen_pow_eq_ofK 5)
  have h8 : word 8 0 = ofK (addressOfIndex 3) :=
    (word_two_pow (a := 3) (by decide)).trans (gen_pow_eq_ofK 3)
  unfold ptBody
  rw [holdsList_append, holdsList_append, holdsList_atoms (ptHead_atoms _),
    holdsList_atoms (eqtreeT_atoms _ _ _ _ _)]
  refine ⟨?_, ?_, ?_⟩
  · -- the eq table's buffer and the two selectors' range checks
    intro a ha
    simp only [ptHead, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H 6 (by omega)
    · trivial
    · exact H 8 (by omega)
    · show LoadHolds rd (σ (.n 4)) 0 (σ (.n 10)) ∧ σ (.n 8) = σ (.n 4) * σ (.n 9) ∧
        LoadHolds rd (σ (.n 9)) 0 (σ (.n 11))
      rw [H 4 (by omega), H 8 (by omega), H 9 (by omega), H 10 (by omega), H 11 (by omega)]
      show LoadHolds rd (gen ^ jc) 0 _ ∧ word 32 0 = gen ^ jc * _ ∧ _
      rw [gen_pow_eq_ofK, h32]
      exact rc_complete_low hlow (K := pcsCaps) (le_trans (by decide) hK) hjc
    · exact H 12 (by omega)
    · show LoadHolds rd (σ (.n 5)) 0 (σ (.n 14)) ∧ σ (.n 12) = σ (.n 5) * σ (.n 13) ∧
        LoadHolds rd (σ (.n 13)) 0 (σ (.n 15))
      rw [H 5 (by omega), H 12 (by omega), H 13 (by omega), H 14 (by omega), H 15 (by omega)]
      show LoadHolds rd (gen ^ jw) 0 _ ∧ word 8 0 = gen ^ jw * _ ∧ _
      rw [gen_pow_eq_ofK, h8]
      exact rc_complete_low hlow (K := pcsWindows) (le_trans (by decide) hK) hjw
  · -- the eq table
    have hk := ptCap_eq hf
    refine eqtreeT_complete hf has (fun t ht ↦ ?_) (fun t ht1 ht i hi ↦ ?_) (fun k hk3 ↦ ?_)
      (fun t ht1 ht k hk' ↦ ?_)
    · have hta : t < as.length := by omega
      rw [H 1 (by omega), Nat.zero_add, List.getD_eq_getElem as 0 hta]
      exact hal t hta
    · rw [H 7 (by omega)]
      exact eqTable_level heq ht1 (by omega) hi
    · have := eqtreeOff_ge hf
      rw [hσ, ptVal_eqtree (by omega), eqtreeAt_head as _ hk3]
    · have hs := eqtreeOff_succ ht1
      have hm := eqtreeOff_mono (s := t + 1) (t := folds) (by omega)
      rw [eqtreeS_eq 16 ht1, Nat.add_assoc, hσ, ptVal_eqtree (by omega),
        eqtreeAt_level as _ ht1 (by omega) hk']
  · -- the cap, the queries and the root
    simp only [ptTail, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
    have hl4 : jw < (pcsQueriesFns base).length := by cases base <;> exact hjw
    have hl6 : jc < capHintsFns.length := hjc
    have e1 : σ (.n (ptCap folds + 1)) = flags := T 1 (by omega)
    have e2 : σ (.n (ptCap folds + 2)) = N := T 2 (by omega)
    have e3 : σ (.n (ptCap folds + 3)) = N * N := T 3 (by omega)
    have e4 : σ (.n (ptCap folds + 4)) = N * N * N := T 4 (by omega)
    have e5 : σ (.n (ptCap folds + 5)) = cap * (N * N * N) := T 5 (by omega)
    have e6 : σ (.n (ptCap folds + 6)) = flags * N := T 6 (by omega)
    have e7 : σ (.n (ptCap folds + 7)) = word (2 ^ (2 ^ folds - 2)) 0 := T 7 (by omega)
    have e8 : σ (.n (ptCap folds + 8)) = eqs * word (2 ^ (2 ^ folds - 2)) 0 := T 8 (by omega)
    have e9 : σ (.n (ptCap folds + 9)) = r := T 9 (by omega)
    have e10 : σ (.n (ptCap folds + 10)) = r0 := T 10 (by omega)
    have e11 : σ (.n (ptCap folds + 11)) = r1 := T 11 (by omega)
    have e12 : σ (.n (ptCap folds + 12)) = r2 := T 12 (by omega)
    have a0 : σ (.n 0) = queries := H 0 (by omega)
    have a2 : σ (.n 2) = tabs := H 2 (by omega)
    have a3 : σ (.n 3) = gen ^ nq := H 3 (by omega)
    have a4 : σ (.n 4) = gen ^ jc := H 4 (by omega)
    have a5 : σ (.n 5) = gen ^ jw := H 5 (by omega)
    have a7 : σ (.n 7) = eqs := H 7 (by omega)
    have hcube : N * N * N = gen ^ (3 * 2 ^ (jc + pcsCapMin)) := by
      show gen ^ _ * gen ^ _ * gen ^ _ = _
      ring
    rw [T0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, a0, a2, a3, a4, a5, a7]
    rw [List.getD_eq_getElem capHintsFns 0 hl6] at hhint
    rw [List.getD_eq_getElem (pcsQueriesFns base) 0 hl4] at hq
    refine ⟨⟨jc, hl6, gen_pow_eq_ofK jc, hhint⟩, hcap, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨jw, hl4, gen_pow_eq_ofK jw, ?_⟩, l0, l1, l2, rfl⟩
    rw [hcube, word_two_pow hfl]
    exact hq

end
end LeanVM.Guest.B1.Pcs
