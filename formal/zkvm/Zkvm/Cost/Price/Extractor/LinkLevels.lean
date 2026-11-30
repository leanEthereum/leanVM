module

public import Zkvm.Cost.Price.Extractor.LinkKit
public import Zkvm.Cost.Price.Extractor.Descent
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices within the models: the levels

`lvC μ R i`, level `i`'s shape read from the fold table, at an admissible shape: its levels are
small (`levelsSmall_all`, a kernel check over the deployed table), the table's literal costs
`4·2496·ctor 2` (`foldTable_price_le`, a kernel check), so **`lvC_price_le`**: at most
`lvCM = 455177`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Parameters

@[expose] public section

/-- The levels of a shape: at most `16`, each on at most `2^40` points, of at most `40` rounds
and a threshold below `2^40`. -/
def levelsSmall (μ R : ℕ) : Bool :=
  decide ((LeanVM.Protocol.Whir.Params.levelsOf μ R).length ≤ 16) &&
    (LeanVM.Protocol.Whir.Params.levelsOf μ R).all fun lv ↦
      decide (lv.1 + lv.2.1 ≤ 40) && decide (lv.2.2.1 ≤ 40) && decide (lv.2.2.2.1 < 2 ^ 40)

/-- **Every admissible shape's levels are small.** -/
theorem levelsSmall_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    levelsSmall μ R = true := by
  decide +kernel

/-- The fold table's literal: `2496` cells of `ctor 2`. -/
theorem foldTable_price_le :
    LeanVM.Protocol.Whir.AffineCombiner.foldTable.c0.price ≤ 4 * 2496 * ctor 2 := by
  decide +kernel

/-- A level's shape, as `lvC` reads it, at an admissible shape. -/
theorem lvC_small {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (LeanVM.Protocol.Whir.Params.levelsOf μ R).length ≤ 16 ∧
    ((LeanVM.Protocol.Whir.Params.levelsOf μ R).getD i LeanVM.Protocol.Whir.Params.junkLv).1 +
      ((LeanVM.Protocol.Whir.Params.levelsOf μ R).getD i
        LeanVM.Protocol.Whir.Params.junkLv).2.1 ≤ 40 ∧
    ((LeanVM.Protocol.Whir.Params.levelsOf μ R).getD i
      LeanVM.Protocol.Whir.Params.junkLv).2.2.1 ≤ 40 ∧
    ((LeanVM.Protocol.Whir.Params.levelsOf μ R).getD i
      LeanVM.Protocol.Whir.Params.junkLv).2.2.2.1 < 2 ^ 40 := by
  have hok := levelsSmall_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
  simp only [levelsSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  refine ⟨hok.1, ?_⟩
  rcases lt_or_ge i (LeanVM.Protocol.Whir.Params.levelsOf μ R).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨⟨a, b⟩, c⟩ := hok.2 _ (List.getElem_mem hi)
    exact ⟨a, b, c⟩
  · rw [List.getD_eq_default _ _ hi]
    decide

theorem lvCM_eq : lvCM = 455177 := rfl

/-- **`lvC μ R i`**: the fold table built, three walks, the tests. -/
theorem lvC_price_le {μ R i : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hR : 1 ≤ R ∧ R ≤ 4) (hi : i ≤ 63) :
    LeanVM.Protocol.Whir.Sound.lvC.c0.price μ R i ≤ 455177 := by
  have h : Whir.Admissible μ R := ⟨hμ.1, hμ.2, hR.1, hR.2⟩
  obtain ⟨-, h1, h2, h3⟩ := lvC_small h i
  have := foldTable_price_le
  rw [LeanVM.Protocol.Whir.Sound.lvC.c0.price_eq,
    LeanVM.Protocol.Whir.Params.levelsOf.c0.price_eq,
    LeanVM.Protocol.Whir.Params.junkLv.c0.price_eq]
  have := Sharp.getD_le (LeanVM.Protocol.Whir.Params.levelsOf μ R) (i := i) (by omega)
    LeanVM.Protocol.Whir.Params.junkLv
  have := Sharp.getD_le LeanVM.Protocol.Whir.AffineCombiner.foldTable (i := R - 1) (by omega) []
  have := Sharp.getD_le (LeanVM.Protocol.Whir.AffineCombiner.foldTable.getD (R - 1) [])
    (i := μ - 16) (by omega) []
  bound_ops
  split <;> split <;> link_norm <;> link_omega

end

end LeanVM.Ram.Price.Ext
