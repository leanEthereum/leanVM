module

public import Zkvm.Cost.Price.Extractor.LinkDescent
public import Zkvm.Cost.Price.Extractor.LinkLevels
public import Zkvm.Cost.Extractor.CompiledEntry
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices within the models: the descent across levels, the stack, the totals

* `pdecE_le`: the erasure decoder as the extractor passes it (`finishFC`) within `pdE` at every
  round's threshold (`numSubsets_le_four`);
* `descTraceF_le`: `descTraceFC.price … tr i ≤ descTraceFM pdE μ R wd tr i` on a trace of the
  shape's levels (`Shaped`) and words of rows at most `wd i`;
* **`descTraceF_total`**: with rows of at most `2^ℓ_i` entries, `≤ 1740000·μ·2^μ` on the deployed
  table (every admissible shape, `μ ≤ 30`, `R ≤ 4`; `descTraceFM_le`, `descentPriceOK_all`);
* **`stackA_le`**: `stackAC.price μ v ≤ stackLanesM μ ≤ 2500·μ·2^μ`;
* **`tables_le`**: `hatTableC.price + derivConstsC.price ≤ 260325629`.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto Cost.Ram.Auto.Pcs.Whir.Fast _root_.Pcs.Whir.Fast
  _root_.LeanVM.Parameters _root_.Pcs.Parameters Common.Parameters
open _root_.Pcs.Whir.Sound (AV WhirTrace lvC)
open _root_.Pcs.Whir.Params (levelsOf codesOf)
open _root_.Pcs.Prover (hatTable)

public section

/-- The decoder's price as the extractor (`finishFC`) passes it to the descent. -/
noncomputable abbrev pdecE (ht : Array (Array K)) (dc : Array K) :
    (n : ℕ) → ℕ → ℕ → AV → List (Fin n) → ℕ :=
  fun n d m a a₁ ↦ LeanVM.Ram.Extractor.finishFC.lam0.price ht dc n d m a a₁ + capture 2

theorem lvC_bounds {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (lvC μ R i).1 + (lvC μ R i).2.1 ≤ 40 ∧ (lvC μ R i).2.2.1 ≤ 40 ∧ (lvC μ R i).2.2.2 < 2 ^ 40 := by
  obtain ⟨-, h1, h2, h3⟩ := lvC_small h i
  unfold lvC
  dsimp only
  split
  · exact ⟨h1, h2, h3⟩
  · decide

/-- **The decoder at level `i`'s rounds**: within `pdE` wherever the descent calls it. -/
theorem pdecE_le {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (i : ℕ) {m : ℕ} (hm : m < 61)
    (QA : AV) (cols : List (Fin (2 ^ NOf μ R i)))
    (h1 : 1 ≤ ℓOf μ R i) (hthr : (lvC μ R i).2.2.2 - (ℓOf μ R i - 1) ≤ cols.length)
    (hlen : cols.length ≤ 2 ^ NOf μ R i) :
    pdecE hatTable dc (2 ^ NOf μ R i) (dOf μ R i) m QA cols ≤ pdE (NOf μ R i) (dOf μ R i) m := by
  obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
  simp only [NOf, κOf, ROf, ℓOf, dOf] at *
  have h2N : 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) ≤ 2 ^ 40 :=
    Nat.pow_le_pow_right (by omega) hN
  have h2κ : 2 ^ (lvC μ R i).1 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨eκ, eℓ, eA⟩ : (lvC μ R i).1 = (codesOf μ R i).κ ∧
      (lvC μ R i).2.2.1 = (codesOf μ R i).ℓ ∧ (lvC μ R i).2.2.2 = (codesOf μ R i).A := by
    rw [Pcs.Whir.Sound.lvC_eq]; exact ⟨rfl, rfl, rfl⟩
  have hr : numSubsets cols.length (2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) ≤ 4 := by
    rw [eκ, eℓ]
    exact Pcs.Whir.Params.numSubsets_le_four h i 1 le_rfl (by omega)
      (s := cols.length) (by simp only [Pcs.Whir.Sound.LevelCode.thr]; omega)
  have := erasureDecWith_le dc (N := (lvC μ R i).1 + (lvC μ R i).2.1)
    (d := 2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) (m := m) (by omega) hm QA cols (by omega)
    (by omega) hr
  have := (erasureDecWithM_le ((lvC μ R i).1 + (lvC μ R i).2.1)
    (2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) m cols.length).trans
    (erasureDecB_mono (N := (lvC μ R i).1 + (lvC μ R i).2.1) (m := m)
      (z := 2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1 + 1) hlen hr)
  simp only [pdecE]
  rw [LeanVM.Ram.Extractor.finishFC.lam0.price_eq]
  unfold pdE
  link_norm
  link_omega

theorem length_foldsRev (n : ℕ) (OA : AV) :
    ∀ rs : List Pcs.Verifier.FoldRound, (foldsRev n OA rs).length = rs.length + 1
  | [] => rfl
  | r :: rs => by simp [foldsRev, length_foldsRev n OA rs]

theorem descRevF_fst (dec : Decoder) (n d A ℓ : ℕ) :
    ∀ (Ps : List AV) (m : ℕ) (VA : AV) (r : ℕ × AV), descRevF dec n d A ℓ Ps m VA = some r →
      r.1 ≤ m + Ps.length
  | P :: QA :: Ps, m, VA, r, h => by
    rw [descRevF] at h
    split at h
    · obtain ⟨TA, -, hT⟩ := Option.bind_eq_some_iff.mp h
      have := descRevF_fst dec n d A ℓ (QA :: Ps) (m + 1) TA r hT
      simp only [List.length_cons] at this ⊢
      omega
    · simp at h
  | [P], m, VA, r, h => by
    rw [descRevF] at h
    · cases h; simp
    · simp
  | [], m, VA, r, h => by
    rw [descRevF] at h
    · cases h; simp
    · simp

theorem descTraceF_fst {μ R : ℕ} (h : Whir.Admissible μ R) (dec : Decoder)
    (ht : Array (Array K)) (OAs : List AV) (wd : ℕ → ℕ) :
    ∀ (tr : WhirTrace) (i : ℕ) (T : ℕ × AV), Shaped μ R wd tr i →
      descTraceF dec ht μ R OAs tr i = some T → T.1 ≤ 41
  | .final rounds folded, i, T, ⟨_, hk, _, _⟩, hT => by
    rw [descTraceF] at hT
    have := descRevF_fst dec _ _ _ _ _ _ _ T hT
    rw [length_foldsRev, List.length_reverse] at this
    have := (lvC_bounds h i).2.1
    simp only [ℓOf] at hk
    omega
  | .mid rounds high rest, i, T, ⟨_, hk, _, _, _⟩, hT => by
    rw [descTraceF] at hT
    obtain ⟨T', -, hT⟩ := Option.bind_eq_some_iff.mp hT
    dsimp only at hT
    split at hT
    · have := descRevF_fst dec _ _ _ _ _ _ _ T hT
      rw [length_foldsRev, List.length_reverse] at this
      have := (lvC_bounds h i).2.1
      simp only [ℓOf] at hk
      omega
    · simp at hT

/-- A level's rounds with the erasure decoder, as `descTraceF` runs them. -/
theorem descRevE_le {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (i : ℕ) (Ps : List AV)
    {k : ℕ} (hk : k ≤ ℓOf μ R i) (hl : Ps.length = k + 1) (VA : AV) :
    descRevF.c0.price (erasureDecWith hatTable dc) (pdecE hatTable dc) (2 ^ NOf μ R i) (dOf μ R i)
      (lvC μ R i).2.2.2 (ℓOf μ R i) Ps 0 VA ≤
      descRevFM (pdE (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) k 0 := by
  obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
  have h2N : 2 ^ NOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hN
  exact descRevF_le _ _ _ (by omega) (by omega) (by simp only [ℓOf]; omega)
    (fun j QA cols hj h1 hthr hlen ↦ pdecE_le h dc i hj QA cols h1 hthr hlen) k Ps 0 VA hl hk
    (by simp only [ℓOf] at hk; omega)

/-- **The descent across levels**, at an admissible shape, on a trace of the shape's levels and
words of rows at most `wd i`. -/
theorem descTraceF_le {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (OAs : List AV)
    (wd : ℕ → ℕ) (hw : ∀ i x, ((OAs.getD i #[]).getD x #[]).size ≤ wd i) :
    ∀ (tr : WhirTrace) (i : ℕ), Shaped μ R wd tr i →
      LeanVM.Ram.Extractor.descTraceFC.price (erasureDecWith hatTable dc) (pdecE hatTable dc)
        hatTable μ R OAs tr i ≤ descTraceFM pdE μ R wd tr i
  | .final rounds folded, i, ⟨hi, hk, hL, hwd⟩ => by
    obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
    have hN' : NOf μ R i ≤ 40 := hN
    have hℓ' : ℓOf μ R i ≤ 40 := hℓ
    have hκ' : κOf μ R i ≤ 40 := by unfold κOf; omega
    have h16 := (lvC_small h i).1
    have h2N : 2 ^ NOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hN
    have h2ℓ : 2 ^ ℓOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hℓ
    have h2κ : 2 ^ κOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ (lvC μ R i).1 ≤ 2 ^ 40 := h2κ
    have : 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) ≤ 2 ^ 40 := h2N
    rw [LeanVM.Ram.Extractor.descTraceFC.price_final, descTraceFM, length_ofFnFrom, lvCM_eq]
    grw [lvC_price_le (i := i) ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ (by omega),
      polyDom_le hatTable (N := NOf μ R i) (by omega) folded hL,
      foldsRev_le (n := 2 ^ NOf μ R i) (w := wd i) (by omega) _ (hw i) (by omega),
      descRevE_le h dc i _ (k := rounds.length) hk
        (by rw [length_foldsRev, List.length_reverse]),
      Sharp.ofFnFrom_le_const (n := 2 ^ NOf μ R i) (c := arrGet + 2 * ctor 2 + arrOfList 1)
        (by omega) _ _ (fun x ↦ by
          rw [LeanVM.Ram.Extractor.descTraceFC.lam0.price_eq]; link_norm; link_omega)]
    have := Sharp.getD_le OAs (i := i) (by omega) #[]
    have := reverseAux_le rounds []
    rw [List.length_reverse]
    bound_ops
    simp only [NOf, κOf, ROf, ℓOf, dOf] at *
    link_norm
    link_omega
  | .mid rounds high rest, i, ⟨hi, hk, hL, hwd, hr⟩ => by
    have ih := descTraceF_le h dc OAs wd hw rest (i + 1) hr
    have hi1 : i + 1 < (levelsOf μ R).length := by cases rest <;> exact hr.1
    obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
    obtain ⟨hN1, hℓ1, hA1⟩ := lvC_bounds h (i + 1)
    have hN' : NOf μ R i ≤ 40 := hN
    have hℓ' : ℓOf μ R i ≤ 40 := hℓ
    have hκ' : κOf μ R i ≤ 40 := by unfold κOf; omega
    have h16 := (lvC_small h i).1
    have h2N : 2 ^ NOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hN
    have h2κ : 2 ^ κOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2ℓ : 2 ^ ℓOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hℓ
    have : 2 ^ (lvC μ R i).1 ≤ 2 ^ 40 := h2κ
    have : 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) ≤ 2 ^ 40 := h2N
    have hfst := descTraceF_fst h (erasureDecWith hatTable dc) hatTable OAs wd rest (i + 1)
    rw [LeanVM.Ram.Extractor.descTraceFC.price_mid, descTraceFM, lvCM_eq,
      Cost.Ram.Auto.Option.bind.c0.price_eq]
    generalize descTraceF (erasureDecWith hatTable dc) hatTable μ R OAs rest (i + 1) = o at *
    cases o with
    | none =>
      dsimp only
      bound_ops
      link_norm
      link_omega
    | some T =>
      have hT := hfst T hr rfl
      dsimp only
      rw [LeanVM.Ram.Extractor.descTraceFC.lam1.price_eq]
      grw [lvC_price_le (i := i) ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ (by omega),
        lvC_price_le (i := i + 1) ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ (by omega)]
      have := Sharp.getD_le OAs (i := i) (by omega) #[]
      have := reverseAux_le rounds []
      have := foldsRev_le (n := 2 ^ NOf μ R i) (w := wd i) (by omega) _ (hw i) (by omega)
        rounds.reverse
      have := descRevE_le h dc i
        (foldsRev (2 ^ NOf μ R i) (OAs.getD i #[]) rounds.reverse) (k := rounds.length) hk
        (by rw [length_foldsRev, List.length_reverse])
        (upAtF hatTable (lvC μ R i).1 (lvC μ R (i + 1)).1 (lvC μ R (i + 1)).2.2.1 (lvC μ R i).2.1
          T.2 high)
      have := upAtF_le hatTable (κ := κOf μ R i) (κ' := κOf μ R (i + 1)) (m := ℓOf μ R (i + 1))
        (R := ROf μ R i) (by unfold κOf ROf; omega) (by unfold κOf; omega) (by unfold ℓOf; omega)
        T.2 high hL
      rw [List.length_reverse] at *
      bound_ops
      simp only [NOf, κOf, ROf, ℓOf, dOf] at *
      split <;> split <;> link_norm <;> link_omega

/-! ## The stack -/

/-- **The stack's lanes**, on `2^μ` rows, `16 ≤ μ ≤ 40`. -/
theorem stackA_le {μ : ℕ} (h1 : 16 ≤ μ) (h2 : μ ≤ 40) (VA : AV) :
    LeanVM.Ram.Extractor.stackAC.price μ VA ≤ stackLanesM μ := by
  obtain ⟨k, rfl⟩ : ∃ k, μ = k + 6 := ⟨μ - 6, by omega⟩
  have hk : 2 ^ k ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add]; ring
  rw [LeanVM.Ram.Extractor.stackAC.price_eq, stackLanesM, length_ofFnFrom, length_ofFnFrom]
  simp only [Pcs.laneBits, Nat.add_sub_cancel]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ 6) (c := stackLaneM k) (by omega) _ _ (fun u ↦ by
      rw [LeanVM.Ram.Extractor.stackAC.lam0.price_eq, length_ofFnFrom]
      simp only [List.length_map, Array.length_toList, Array.size_ofFn]
      grw [Sharp.ofFnFrom_le_const (n := 2 ^ k) (c := arrOfList 0 + 2 * arrGet + ctor 2)
          (by omega) _ _
          (fun v ↦ by
            rw [LeanVM.Ram.Extractor.stackAC.lam0.lam1.price_eq]; link_norm; link_omega),
        Sharp.map_le (c := Cost.Ram.Price.field) _ _ _ (fun x _ ↦ by
          rw [LeanVM.Ram.Extractor.stackAC.lam0.lam0.price_eq]; link_norm; link_omega)]
      have := invStages_le (m := k) (by omega) (Pcs.Whir.Sound.limbArr 0
        (Array.ofFn fun v : Fin (2 ^ k) ↦ (VA.getD v #[]).getD u 0))
      simp only [Array.length_toList, Array.size_ofFn]
      bound_ops
      unfold stackLaneM novelInvM loopF mapArr
      link_norm
      link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ (k + 6)) (c := 4 * word + arrOfList 0 + 2 * arrGet)
        (by omega) _ _
      (fun i ↦ by
        have := i.isLt
        have := Nat.div_le_self (i : ℕ) (2 ^ k)
        have := Nat.mod_le (i : ℕ) (2 ^ k)
        rw [LeanVM.Ram.Extractor.stackAC.lam1.price_eq]
        bound_ops
        link_norm
        link_omega)]
  bound_ops
  link_norm
  link_omega

/-! ## Totals -/

/-- **The descent's price** at an admissible shape, on a trace of the shape's levels and words
whose level-`i` rows have at most `2^ℓ_i` entries: at most `1740000·μ·2^μ`. -/
theorem descTraceF_total {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (OAs : List AV)
    (tr : WhirTrace)
    (hs : Shaped μ R (fun i ↦ 2 ^ ℓOf μ R i) tr 0)
    (hw : ∀ i x, ((OAs.getD i #[]).getD x #[]).size ≤ 2 ^ ℓOf μ R i) :
    LeanVM.Ram.Extractor.descTraceFC.price (erasureDecWith hatTable dc) (pdecE hatTable dc)
      hatTable μ R OAs tr 0 ≤ 1740000 * μ * 2 ^ μ := by
  have h1 := descTraceF_le h dc OAs _ hw tr 0 hs
  have h2 := descTraceFM_le tr 0 hs
  have hok := descentPriceOK_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
  simp only [descentPriceOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  simp only [sumTo, Nat.add_zero] at h2
  omega

/-- **The tables**, built once. -/
theorem tables_le : LeanVM.Ram.Extractor.hatTableC.price + LeanVM.Ram.Extractor.derivConstsC.price ≤
    260325629 := by
  have := hatTable_le
  have := derivConsts_le
  rw [hatTableM_eq] at *
  rw [derivConstsM_eq] at *
  omega

end

end LeanVM.Ram.Price.Ext
