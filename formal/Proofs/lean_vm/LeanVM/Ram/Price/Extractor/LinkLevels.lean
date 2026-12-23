module

import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Extractor.LinkLadder
public import LeanVM.Ram.Price.Extractor.Descent
public import LeanVM.Ram.Extractor.CompiledWords

/-!
# Compiled prices within the models: the levels

`lvC μ R i`, level `i`'s shape from its certificate (`certOf`) and the ladder's folds (`foldOf`),
compiled as `lvCC`, at an admissible shape: its certificates are few and small and their
thresholds cheap (`certsSmall_all`, a kernel check over the deployed table), the ladder's folds at
most `8` (`ladder_facts`), so **`lvC_price_le`**: at most `lvCM`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Parameters
open LeanVM.Protocol.Whir.Params (Cert certsOf certOf foldOf junkCert)

@[expose] public section

/-- A shape's certificates: at most `16`, each on at most `2^40` points, a threshold below `2^40`
of price at most `2000`. -/
noncomputable def certsSmall (μ R : ℕ) : Bool :=
  decide ((certsOf μ R).length ≤ 16) &&
    (certsOf μ R).all fun c ↦ decide (c.κ + c.R ≤ 40) && decide (c.thrHi < 2 ^ 40) &&
      decide (LeanVM.Protocol.Whir.Params.Cert.thrHi.c0.price c ≤ 2000)

/-- **Every admissible shape's certificates are small.** -/
theorem certsSmall_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    certsSmall μ R = true := by
  native_decide

/-- A level's certificate, as `lvC` reads it, at an admissible shape. -/
theorem certOf_small {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (certsOf μ R).length ≤ 16 ∧ (certOf μ R i).κ + (certOf μ R i).R ≤ 40 ∧
      (certOf μ R i).thrHi < 2 ^ 40 ∧
      LeanVM.Protocol.Whir.Params.Cert.thrHi.c0.price (certOf μ R i) ≤ 2000 := by
  have hok := certsSmall_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
  simp only [certsSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  refine ⟨hok.1, ?_⟩
  unfold certOf
  rcases lt_or_ge i (certsOf μ R).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨⟨a, b⟩, c⟩ := hok.2 _ (List.getElem_mem hi)
    exact ⟨a, b, c⟩
  · rw [List.getD_eq_default _ _ hi]
    exact ⟨by native_decide, by native_decide, by native_decide⟩

/-- A level's folds: at most `8`. -/
theorem foldOf_le {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) : foldOf μ R i ≤ 8 := by
  obtain ⟨-, -, cfg, hcfg, -, -, hsm, -, -⟩ := ladder_facts h
  unfold foldOf
  rw [hcfg, Option.getD_some]
  rcases lt_or_ge i (cfg.map (·.fold)).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
    exact (hsm _ (List.getElem_mem _)).1
  · rw [List.getD_eq_default _ _ hi]; omega

/-- A level's shape at an admissible shape: at most `16` levels, on at most `2^40` points, of at
most `8` rounds and a threshold below `2^40`. -/
theorem lvC_small {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (certsOf μ R).length ≤ 16 ∧
    (LeanVM.Protocol.Whir.Sound.lvC μ R i).1 + (LeanVM.Protocol.Whir.Sound.lvC μ R i).2.1 ≤ 40 ∧
    (LeanVM.Protocol.Whir.Sound.lvC μ R i).2.2.1 ≤ 8 ∧
    (LeanVM.Protocol.Whir.Sound.lvC μ R i).2.2.2 < 2 ^ 40 := by
  obtain ⟨h16, h40, hA, -⟩ := certOf_small h i
  have hf := foldOf_le h i
  refine ⟨h16, ?_⟩
  rw [LeanVM.Ram.Extractor.lvC_eq_lvCC, LeanVM.Ram.Extractor.lvCC]
  split
  · split
    · exact ⟨h40, hf, hA⟩
    · exact ⟨by simp, hf, by simp⟩
  · exact ⟨by simp, hf, by simp⟩

/-- The certificates' table. -/
theorem certTable_price_le : LeanVM.Protocol.Whir.Params.certTable.c0.price ≤ 42000 := by
  native_decide

/-- **`certsOf μ R`**: the table built, two walks, the certificates rebuilt. -/
theorem certsOf_price_le {μ R : ℕ} (h : Whir.Admissible μ R) :
    LeanVM.Protocol.Whir.Params.certsOf.c0.price μ R ≤ 100000 := by
  have h16 := (certOf_small h 0).1
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Whir.minLogStack at h1
  unfold Whir.maxLogStack at h2
  have := certTable_price_le
  have := Sharp.getD_le LeanVM.Protocol.Whir.Params.certTable (i := R - 1) (by omega) []
  have := Sharp.getD_le (LeanVM.Protocol.Whir.Params.certTable.getD (R - 1) []) (i := μ - 16)
    (by omega) []
  have := op_le_word (o := .truncatedSubtract) (a := R) (b := 1) (by omega) (by native_decide)
  have := op_le_word (o := .truncatedSubtract) (a := μ) (b := 16) (by omega) (by native_decide)
  have := map_le (c := 4 * field + ctor 4) (fun c : ℕ × ℕ × ℕ × ℕ ↦
      ({ κ := c.1, R := c.2.1, e := c.2.2.1, s := c.2.2.2 } : Cert))
    (fun c ↦ LeanVM.Protocol.Whir.Params.certsOf.c0.lam0.price c + capture 0)
    ((LeanVM.Protocol.Whir.Params.certTable.getD (R - 1) []).getD (μ - 16) []) (fun c _ ↦ by
      rw [LeanVM.Protocol.Whir.Params.certsOf.c0.lam0.price_eq]; link_norm; link_omega)
  have hl : ((LeanVM.Protocol.Whir.Params.certTable.getD (R - 1) []).getD (μ - 16) []).length ≤
      16 := by
    simpa [certsOf] using h16
  have := loop_mono (n' := 16) (c := 4 * field + ctor 4) (c' := 4 * field + ctor 4) hl le_rfl
  rw [LeanVM.Protocol.Whir.Params.certsOf.c0.price_eq]
  link_norm
  link_omega

/-- **`foldOf μ R i`**: the ladder, its folds, a walk. -/
theorem foldOf_price_le {μ R i : ℕ} (h : Whir.Admissible μ R) (hi : i ≤ 63) :
    LeanVM.Protocol.Whir.Params.foldOf.c0.price μ R i ≤ 150000 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -⟩ := ladder_facts h
  have := ladder_le h
  have := Sharp.getD_le (cfg.map (·.fold)) (i := i) (by omega) 0
  have := map_le (c := field) (fun x : Whir.Level ↦ x.fold)
    (fun x ↦ LeanVM.Protocol.Whir.Params.foldOf.c0.lam0.price x + capture 0) cfg (fun c _ ↦ by
      rw [LeanVM.Protocol.Whir.Params.foldOf.c0.lam0.price_eq]; link_norm; link_omega)
  have := loop_mono (n' := 6) (c := field) (c' := field) hlen le_rfl
  rw [LeanVM.Protocol.Whir.Params.foldOf.c0.price_eq, hcfg]
  simp only [Option.getD_some] at *
  link_norm
  link_omega

theorem lvCM_eq : lvCM = 300000 := rfl

/-- **`lvC μ R i`**: the certificate and the folds read, the tests, the threshold. -/
theorem lvC_price_le {μ R i : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hR : 1 ≤ R ∧ R ≤ 4) (hi : i ≤ 63) :
    LeanVM.Ram.Extractor.lvCC.c0.price μ R i ≤ 300000 := by
  have h : Whir.Admissible μ R := ⟨hμ.1, hμ.2, hR.1, hR.2⟩
  obtain ⟨-, h40, -, hth⟩ := certOf_small h i
  have := certsOf_price_le h
  have := foldOf_price_le h hi
  have : LeanVM.Protocol.Whir.Params.junkCert.c0.price ≤ 1000 := by native_decide
  have := Sharp.getD_le (certsOf μ R) (i := i) (by omega) junkCert
  have := op_le_word (o := .add) (a := (certOf μ R i).κ) (b := (certOf μ R i).R) (by omega)
    (by omega)
  have := op_le_word (o := .lessThan) (a := 64) (b := (certOf μ R i).κ + (certOf μ R i).R)
    (by native_decide) (by omega)
  have := op_le_word (o := .lessThan) (a := (certOf μ R i).R) (b := 1) (by omega) (by native_decide)
  rw [LeanVM.Ram.Extractor.lvCC.c0.price_eq]
  split
  · split <;> (link_norm; link_omega)
  · link_norm
    link_omega

end

end LeanVM.Ram.Price.Ext
