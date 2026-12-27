/-
  LeanVM.Guest.B1.LeanPcs.Glued

  B1 for `lean_pcs_glued`: a level's glued weights at the closing point, soundly.
-/

module

public import LeanVM.Guest.B1.LeanPcs.GluedParts
public import LeanVM.Guest.B1.LeanPcs.Roles
public import LeanVM.Guest.B1.Whir.Finish
public import LeanVM.Guest.B1.Eq.EqPrefix
public import LeanVM.Protocol.LeanPcs.Ladder
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Whir.Vanish
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.Core.Value.Bits
public import LeanVM.Guest.Memory.LowDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# `lean_pcs_glued`

`lean_pcs_glued(lv, ls, pts, pts1, acc)` (`LeanVM/Guest/Program/`) adds a level's two glued claims'
weights at the closing point to the running weight, and the level's query batch to the running
claim. It reads the level's glued part from its record and its counts from its shape, and
dispatches on the count `mu` of variables the level leaves:

* `lean_pcs_vanish_invs` and `lean_pcs_basis_row` build the row `dZN` of the closing point's `mu` coordinates
  and the scale `λ² λ^Q Π_t (x_t · inv_t)`;
* `level_residual` returns the two chains over the level's `Q` queries (`resAllN`), and
  `lean_pcs_residual_slow` the unfactored sum where a coordinate is zero (`slowVal`);
* `eq_prefix_chain` gives `λ Π_t (ood_t + 1 + x_t)`, the out-of-domain claim's weight.

`glued_terms` (`Whir/Finish.lean`) is the identity that makes these the Spec's weights
(`glued_values`): **`lean_pcs_glued_sound`**, `MeaningLeanPcsGlued` from the function's relation, at every
level before the final one of every size.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir
open _root_.LeanPcs

@[expose] public section

/-! ## The pieces -/

/-- Each `level_residual` of the dispatch is in the residual family's table, at its columns. -/
private theorem lr_mem : (List.range 21).all (fun i ↦ lrTable.any fun e ↦
    e.1 == lrNames.getD i 0 && e.2.1 == i + 6) = true := by
  decide +kernel

/-- `level_residual__L{m + 6}`, in the residual family's table. -/
theorem lr_table {m : ℕ} (hm : m < 21) : ∃ e ∈ lrTable, e.1 = lrNames.getD m 0 ∧ e.2.1 = m + 6 := by
  obtain ⟨e, he, hE⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp lr_mem m (List.mem_range.mpr hm))
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  exact ⟨e, he, hE.1, hE.2⟩

/-- **`level_residual__L{m + 6}`, soundly**, at `Q` queries: `MeaningLevelResidual`. -/
theorem levelResidual_sound {m : ℕ} (hm : m < 21) {rd : Reader} {Q : ℕ} (hQ8 : resBatch ≤ Q)
    (hQo : Q < ordG) {args rets : List E} (h3 : args.getD 3 0 = gen ^ (Q / resBatch))
    (h4 : args.getD 4 0 = gen ^ (Q % resBatch))
    (h : coreProgram.Rel rd (lrNames.getD m 0) args rets) :
    MeaningLevelResidual Q (m + 6) rd args rets := by
  obtain ⟨e, he, e1, e2⟩ := lr_table hm
  obtain ⟨hf, hl1, hl2⟩ := lrTable_ok e he
  rw [e2] at hl1 hl2
  rw [← e1] at h
  exact lr_sound (P := coreProgram) hf hl1 hl2 (by omega) hQ8 hQo h3 h4 h

/-- A prefix chain's value, as a product over its coordinates. -/
theorem prefixProd_eq_prod (seed : E) (as bs : List E) :
    ∀ n, n ≤ as.length → n ≤ bs.length →
      prefixProd seed as bs n = seed * ∏ t ∈ Finset.range n, (as.getD t 0 + bs.getD t 0)
  | 0, _, _ => by rw [prefixProd_zero, Finset.prod_range_zero, mul_one]
  | n + 1, ha, hb => by
    rw [prefixProd_succ _ _ _ _ (by omega) (by omega), prefixProd_eq_prod seed as bs n (by omega)
      (by omega), Finset.prod_range_succ, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega), mul_assoc]

/-- **A level's query batch** as `Σ_k λ^k fold_k`. -/
theorem batched_eq (d : LevelData) (i : ℕ) (hl : (d.folds i).length = d.queries.length) :
    d.batched i = ∑ k ∈ Finset.range d.queries.length, d.lam ^ k * (d.folds i).getD k 0 := by
  have h := sumE_zipWith_powers (fun a : E ↦ a) d.lam (d.folds i) 1
  rw [hl] at h
  refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk' : k < (d.folds i).length := by rw [hl]; exact Finset.mem_range.mp hk
  rw [one_mul, List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk']

/-- **A level's two cells**: the weights and the batch `GluedOut` states are the sums `lean_pcs_glued`
forms, of the scale `λ² λ^Q`, the two chains (`resAllN`), the slow sum and the out-of-domain chain.
-/
theorem glued_values {Q m : ℕ} (hm : m < 21) (d : LevelData) (i : ℕ) {li : E} {x : List E}
    (hli : d.lam ≠ 0 → li = d.lam⁻¹) (hql : d.queries.length = Q)
    (hfl : (d.folds i).length = d.queries.length) (hzl : d.oodPoint.length = m + 6)
    (hxl : x.length = m + 6) (a0 a1 : E) :
    a0 + d.lam * eqEval d.oodPoint x +
        d.lam * d.lam * inducedWeight (m + 6) d.queries (powers d.lam Q) x =
      a0 + (d.lam * d.lam * d.lam ^ Q * ∏ t ∈ Finset.range (m + 6),
            (x.getD t 0 * word (vanishInv (lrVo (m + 6) + t)) 0)) *
          (resAllN Q (m + 6) (lrVo (m + 6)) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)
            (fun k ↦ eOfNat (d.queries.getD k 0)) (fun k ↦ (d.folds i).getD k 0) li).1 +
          slowVal Q (m + 6) (lrVo (m + 6)) (fun k ↦ eOfNat (d.queries.getD k 0))
            (fun t ↦ x.getD t 0) d.lam (zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0)) +
          prefixProd d.lam d.oodPoint (x.map (1 + ·)) (m + 6) ∧
    a1 + d.lam * d.lam * d.batched i * x.prod =
      a1 + d.lam * d.lam * d.lam ^ Q * (∏ t ∈ Finset.range (m + 6), x.getD t 0) *
        (resAllN Q (m + 6) (lrVo (m + 6)) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)
          (fun k ↦ eOfNat (d.queries.getD k 0)) (fun k ↦ (d.folds i).getD k 0) li).2 := by
  have hO : prefixProd d.lam d.oodPoint (x.map (1 + ·)) (m + 6) =
      d.lam * ∏ t ∈ Finset.range (m + 6), (1 + d.oodPoint.getD t 0 + x.getD t 0) := by
    rw [prefixProd_eq_prod _ _ _ _ (by omega) (by rw [List.length_map]; omega)]
    refine congrArg (d.lam * ·) (Finset.prod_congr rfl fun t ht ↦ ?_)
    rw [List.getD_eq_getElem (x.map (1 + ·)) 0 (by
      rw [List.length_map]; have := Finset.mem_range.mp ht; omega), List.getElem_map,
      List.getD_eq_getElem x 0 (by have := Finset.mem_range.mp ht; omega)]
    ring
  obtain ⟨T1, T2, T3⟩ := glued_terms (Q := Q) (mu := m + 6) (vo := lrVo (m + 6)) (by omega)
    (vanish_val (vanish_cols (m + 6) (by omega))) (vanish_inv (vanish_cols (m + 6) (by omega)))
    (lam := d.lam) (li := li) (fun h0 ↦ by rw [hli h0, mul_inv_cancel₀ h0]) hql
    (d.folds i) hzl hxl
  have hB := batched_eq d i hfl
  rw [hql] at hB T1
  rw [hO]
  exact ⟨by linear_combination -T1 - T3, by linear_combination (d.lam * d.lam * x.prod) * hB - T2⟩

/-- **A range check on a memory defined below `2^κ`**: `g^e` is below `g·g^K`, `e ≤ K < 2^κ`. -/
theorem low_rangeChecked {κ : ℕ} {rd : Reader} (hl : LowDef κ rd) {e K : ℕ} (he : e ≤ K)
    (hK : K < 2 ^ κ) : RangeChecked rd (gen ^ e) (gen ^ K) := by
  have a : ∀ a, (gen ^ a).limb 0 * addressOfIndex 0 = addressOfIndex a := fun a ↦ by
    rw [gen_pow_eq_ofK, Main.addr_ofK, Nat.add_zero]
  obtain ⟨t1, h1⟩ := Option.isSome_iff_exists.mp (hl e (by omega))
  obtain ⟨t2, h2⟩ := Option.isSome_iff_exists.mp (hl (K - e) (by omega))
  exact ⟨gen ^ (K - e), t1, t2, ⟨gen_pow_isInK e, by rw [a]; exact h1⟩,
    by rw [← pow_add, Nat.add_sub_cancel' he], ⟨gen_pow_isInK _, by rw [a]; exact h2⟩⟩

/-! ## `lean_pcs_glued` -/

/-- **`lean_pcs_glued` is sound**, at every level `i` before the final one of `2^n` words,
`16 ≤ n ≤ 32`: its relation gives `MeaningLeanPcsGlued`. -/
theorem lean_pcs_glued_sound {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_glued» args rets → MeaningLeanPcsGlued n i rd args rets := by
  rw [rel_iff_fnSem (find% «lean_pcs_glued»)]
  rcases args with _ | ⟨lv, _ | ⟨ls, _ | ⟨pts, _ | ⟨pts1, _ | ⟨acc, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> vc [] <;>
    try exact False.elim
  rintro ⟨q, hq, lam, hlam, li, hli, scale, hscale, ood, hood, musel, hmusel, mug, hmug, qb, hqb,
    qr, hqr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    invs, _, ⟨j1, hj1, hlt1, hvan⟩, row, scaled, after, zero, hbr, h, hfold,
    ⟨j2, hj2, hlt2, hlr⟩, slow, ⟨j3, hj3, hlt3, hslow⟩, oc, hep, a0', ha0, ocmu, hocmu, hacc2,
    a1', ha1, hacc3, rfl⟩
  refine ⟨rfl, ?_⟩
  intro d g x hg hgl hgli hgs hgood hqa hzl hql hsh hxl hpts hpts1 a0 a1 ha0' ha1'
  -- the record's glued part and the shape's counts
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  obtain rfl := loadHolds_unique hq g1
  obtain rfl := loadHolds_unique hlam g2
  obtain rfl := loadHolds_unique hli g3
  obtain rfl := loadHolds_unique hscale g4
  obtain rfl := loadHolds_unique hood g5
  obtain rfl := loadHolds_unique ha0 ha0'
  obtain rfl := loadHolds_unique ha1 ha1'
  obtain ⟨-, sQb, sQr, -, -, -, -, -, sMu⟩ := hsh
  obtain ⟨sMusel, sMug⟩ := sMu hi
  obtain rfl := loadHolds_unique hmusel sMusel
  obtain rfl := loadHolds_unique hmug sMug
  obtain rfl := loadHolds_unique hqb sQb
  obtain rfl := loadHolds_unique hqr sQr
  have hT := levelTables h16 h32 (show i < levelCount n by omega)
  have hQlt := hT.queries_lt
  have hmu := hT.vars_bounds
  obtain ⟨hmu6, hmu27⟩ := hmu hi
  have hQ14 := (level_bounds h16 h32 (show i < levelCount n by omega)).1
  generalize levelVars n i = mu at *
  generalize levelQueries n i = Q at *
  have hQ8 : resBatch ≤ Q := le_trans (by decide) hQ14
  have hQo : Q < ordG := lt_of_lt_of_le hQlt (by decide)
  obtain ⟨m, rfl⟩ : ∃ m, mu = m + 6 := ⟨mu - 6, (Nat.sub_add_cancel hmu6).symm⟩
  have hm : m < 21 := by
    have : m + 6 < 6 + 21 := hmu27
    omega
  have hmo : m + 6 < ordG := lt_of_lt_of_le (show m + 6 < 27 by omega) (by decide)
  have hmm : m + 6 - leanPcsMuMin = m := Nat.add_sub_cancel (n := m) (m := 6)
  rw [hmm] at hj1 hj2 hj3
  have hjm : ∀ j < 21, gen ^ m = ofK (addressOfIndex j) → m = j := fun j hj h ↦ by
    rw [← gen_pow_eq_ofK] at h
    exact gen_pow_inj (by omega) (by omega) h
  obtain rfl := hjm j1 hlt1 hj1
  obtain rfl := hjm j2 hlt2 hj2
  obtain rfl := hjm j3 hlt3 hj3
  rw [hql] at hgs
  -- the coordinates, the inverses, the positions and the folds
  have hX : ∀ t < m + 6, LoadHolds rd pts t (x.getD t 0) := fun t ht ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hpts t (by omega)
  have hI : ∀ t < m + 6, LoadHolds rd invs t (word (vanishInv (lrVo (m + 6) + t)) 0) :=
    vanishInvs_sound hlt1 (by rw [List.getD_eq_getElem _ _ hlt1]; exact hvan)
  have hPos : ∀ k < Q, LoadHolds rd g.queries k (eOfNat (d.queries.getD k 0)) := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (hqa.2 k (by omega)).1
  have hFold : ∀ k < Q, LoadHolds rd g.queries (qFold + k) ((d.folds i).getD k 0) :=
    fun k hk ↦ (hqa.2 k (by omega)).2
  -- the basis row
  obtain ⟨hrow, hbrets⟩ := basisRow_sound (by omega) hmo rfl hbr hX hI
  obtain ⟨rfl, rfl, rfl⟩ :
      scaled = g.scale * ∏ t ∈ Finset.range (m + 6),
        (x.getD t 0 * word (vanishInv (lrVo (m + 6) + t)) 0) ∧
      after = ∏ t ∈ Finset.range (m + 6), x.getD t 0 ∧
      zero = zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0) := by
    simpa using hbrets
  -- the two chains
  have hres := levelResidual_sound hlt2 hQ8 hQo rfl rfl
    (by rw [List.getD_eq_getElem _ _ hlt2]; exact hlr)
    (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0) (fun k ↦ eOfNat (d.queries.getD k 0))
    (fun k ↦ (d.folds i).getD k 0) hrow hPos hFold
  obtain ⟨rfl, rfl⟩ :
      h = (resAllN Q (m + 6) (lrVo (m + 6)) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)
        (fun k ↦ eOfNat (d.queries.getD k 0)) (fun k ↦ (d.folds i).getD k 0) g.lamInv).1 ∧
      hfold = (resAllN Q (m + 6) (lrVo (m + 6))
        (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)
        (fun k ↦ eOfNat (d.queries.getD k 0)) (fun k ↦ (d.folds i).getD k 0) g.lamInv).2 := by
    have e := List.cons.inj hres
    exact ⟨e.1, (List.cons.inj e.2).1⟩
  -- the slow sum
  have hsl := residualSlow_sound hlt3 (by rw [List.getD_eq_getElem _ _ hlt3]; exact hslow) hQ8 hQo
    rfl rfl hPos hX
  obtain rfl : slow = slowVal Q (m + 6) (lrVo (m + 6)) (fun k ↦ eOfNat (d.queries.getD k 0))
      (fun t ↦ x.getD t 0) g.lam (zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0)) := by
    simpa using hsl
  -- the out-of-domain claim's chain
  obtain ⟨-, -, n', hn', hmug', as, bs, hal, hbl, hA, hB, hc⟩ :=
      (eq_prefix_chain_holds rd _ _).mp hep
  obtain rfl : m + 6 = n' := gen_pow_inj (by omega) (by omega) hmug'
  obtain rfl := readsAt_unique hA hgood (by rw [hal, hzl])
  obtain rfl := readsAt_unique hB hpts1 (by rw [hbl, List.length_map, hxl])
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hocmu
  obtain rfl := loadHolds_unique hocmu (hc (m + 6) le_rfl)
  obtain ⟨e2, e3⟩ := glued_values hlt1 d i hgli hql hqa.1 hzl hxl a0' a1'
  rw [hgl] at hacc2
  rw [hgs] at hacc2 hacc3
  rw [hql, e2, e3]
  exact ⟨hacc2, hacc3⟩

end
end LeanVM.Guest.B1.LeanPcs
