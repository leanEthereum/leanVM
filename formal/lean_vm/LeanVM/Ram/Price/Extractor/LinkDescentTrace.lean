module

import LeanVM.Ram.Price.Extractor.LinkDescent
import LeanVM.Ram.Price.Extractor.LinkLevels
public import LeanVM.Ram.Extractor.CompiledEntry
public import LeanVM.Ram.Price.Extractor.Descent
import LeanVM.Ram.Price.Extractor.LinkErasure
import LeanVM.Ram.Price.Extractor.LinkTransforms
import LeanVM.Protocol.Whir.Fast.SubsetsCheck

/-!
# Compiled prices within the models: the descent's decoder, the stack, the tables

* `pdecE_le`: the erasure decoder as the extractor passes it (`finishFLC`) within `pdE` at every
  round's threshold (`numSubsets_le_four`);
* `descRevF_fst`: a level's descent ends within its prefix folds' count;
* **`stackA_le`**: `stackAC.price μ v ≤ stackLanesM μ ≤ 2500·μ·2^μ`;
* **`tables_le`**: `hatTableC.price + derivConstsC.price ≤ 260325629`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Protocol.Whir.Fast LeanVM.Parameters
open LeanVM.Protocol.Whir.Sound (AV WhirTrace lvC)
open LeanVM.Protocol.Whir.Params (levelsOf codesOf)
open LeanVM.Prover (hatTable)

public section

/-- The decoder's price as the extractor (`finishFLC`) passes it to the descent. -/
noncomputable abbrev pdecE (ht : Array (Array K)) (dc : Array K) :
    (n : ℕ) → ℕ → ℕ → AV → List (Fin n) → ℕ :=
  fun n d m a a₁ ↦ LeanVM.Ram.Extractor.finishFLC.lam0.price ht dc n d m a a₁ + capture 2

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
    rw [LeanVM.Protocol.Whir.Sound.lvC_eq]; exact ⟨rfl, rfl, rfl⟩
  have hr : numSubsets cols.length (2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) ≤ 4 := by
    rw [eκ, eℓ]
    exact LeanVM.Protocol.Whir.Params.numSubsets_le_four h i 1 le_rfl (by omega)
      (s := cols.length) (by simp only [LeanVM.Protocol.Whir.Sound.LevelCode.thr]; omega)
  have := erasureDecWith_le dc (N := (lvC μ R i).1 + (lvC μ R i).2.1)
    (d := 2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) (m := m) (by omega) hm QA cols (by omega)
    (by omega) hr
  have := (erasureDecWithM_le ((lvC μ R i).1 + (lvC μ R i).2.1)
    (2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) m cols.length).trans
    (erasureDecB_mono (N := (lvC μ R i).1 + (lvC μ R i).2.1) (m := m)
      (z := 2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1 + 1) hlen hr)
  simp only [pdecE]
  rw [LeanVM.Ram.Extractor.finishFLC.lam0.price_eq]
  unfold pdE
  link_norm
  link_omega

theorem length_foldsRev (n : ℕ) (OA : AV) :
    ∀ rs : List LeanVM.Protocol.Verifier.FoldRound, (foldsRev n OA rs).length = rs.length + 1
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

/-! ## The stack -/

/-- **The stack's lanes**, on `2^μ` rows, `16 ≤ μ ≤ 40`. -/
theorem stackA_le {μ : ℕ} (h1 : 16 ≤ μ) (h2 : μ ≤ 40) (VA : AV) :
    LeanVM.Ram.Extractor.stackAC.price μ VA ≤ stackLanesM μ := by
  obtain ⟨k, rfl⟩ : ∃ k, μ = k + 6 := ⟨μ - 6, by omega⟩
  have hk : 2 ^ k ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add]; ring
  rw [LeanVM.Ram.Extractor.stackAC.price_eq, stackLanesM, length_ofFnFrom, length_ofFnFrom]
  simp only [LeanVM.Protocol.EndToEnd.laneBits, Nat.add_sub_cancel]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ 6) (c := stackLaneM k) (by omega) _ _ (fun u ↦ by
      rw [LeanVM.Ram.Extractor.stackAC.lam0.price_eq, length_ofFnFrom]
      simp only [List.length_map, Array.length_toList, Array.size_ofFn]
      grw [Sharp.ofFnFrom_le_const (n := 2 ^ k) (c := arrOfList 0 + 2 * arrGet + ctor 2)
          (by omega) _ _
          (fun v ↦ by
            rw [LeanVM.Ram.Extractor.stackAC.lam0.lam1.price_eq]; link_norm; link_omega),
        Sharp.map_le (c := field) _ _ _ (fun x _ ↦ by
          rw [LeanVM.Ram.Extractor.stackAC.lam0.lam0.price_eq]; link_norm; link_omega)]
      have := invStages_le (m := k) (by omega) (LeanVM.Protocol.Whir.Sound.limbArr 0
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

/-! ## The tables -/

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
