module

public import LeanVM.Ram.Price.Extractor.LinkAsmShapes

/-!
# The descent's shapes over the deployed shapes

A kernel check over the `60` admissible shapes (`shapes_check`): the body's roots' rows fit
their levels (`rowsOK`) and the ladder fits the levels (`ladderOK`). Hence, wherever the sizes
decode, the words the extractor reads are shaped (**`wordsGoD_shaped`**) and so is the body's
trace (**`decBodyL_shaped`**), as the descent's bound (`LinkParts.desc`) needs.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters LeanVM.Protocol LeanVM.Extraction LeanVM.Extraction.AS.Direct
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-- **The deployed shapes' rows and ladders.** -/
theorem shapes_check : ((List.range 15).all fun m ↦ (List.range 4).all fun r ↦
    rowsOK (m + 16) (r + 1) 0 (bodyShapes (m + 16) (r + 1)) &&
      (Whir.ladder (m + 16) (r + 1)).all (ladderOK (m + 16) (r + 1) 0 0)) = true := by
  decide +kernel

theorem shapes_of_admissible {μ ρ : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    rowsOK μ ρ 0 (bodyShapes μ ρ) = true ∧ (Whir.ladder μ ρ).all (ladderOK μ ρ 0 0) = true := by
  have h := shapes_check
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have := h (μ - 16) (by omega) (ρ - 1) (by omega)
  rwa [Nat.sub_add_cancel hμ.1, Nat.sub_add_cancel hρ.1] at this

/-- **The words the extractor reads are shaped**: on the roots the body's replay appends. -/
theorem wordsGoD_shaped {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ)}
    (hr : roots.map Prod.snd = commitShapes (AS.skBodyL lay ρ)) (d : LeanVM.Ram.Dict) :
    WordsShaped lay.stackLog ρ (wordsGoD d lay.stackLog ρ 0 roots) := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  have hok := (shapes_of_admissible hμ hρ).1
  rw [bodyShapes, ← commitShapes_skBodyL lay ρ, ← hr] at hok
  intro j x
  simpa using wordsGoD_rows_le d lay.stackLog ρ 0 roots hok j x

/-- **The body's trace is shaped.** -/
theorem decBodyL_shaped {bc : List K} {h h' : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    {tr : Whir.Sound.WhirTrace} (hd : AS.decSizesL bc h = some (lay, ρ))
    (hb : AS.decBodyL lay ρ h' = some tr) : TraceShaped lay.stackLog ρ tr 0 := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  have hok := (shapes_of_admissible hμ hρ).2
  unfold AS.decBodyL decWhirCutP at hb
  obtain ⟨cfg, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
  rw [hc] at hok
  exact decLevelsP_shaped lay.stackLog ρ 0 0 cfg _ (by simpa using hok) hb

end

end LeanVM.Ram.Price.Ext
