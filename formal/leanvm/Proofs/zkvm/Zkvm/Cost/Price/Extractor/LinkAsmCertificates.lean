module

public import Zkvm.Cost.Price.Extractor.LinkAsmShapes
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Cost.Price.Extractor.LinkAsmWords

/-!
# The deployed shapes' certificate

The body's commitments are a function of `(μ, ρ)` (`commitShapes_skBodyL`). One kernel check
over the `60` admissible shapes (`16 ≤ μ ≤ 30`, `1 ≤ ρ ≤ 4`, **`shapes_check`**) gives what the
extractor's bounds read of them (`shapeOK`): the body's roots' rows fit their levels (`rowsOK`),
their widths and the words' price model fit (`shapesOK`, `wordsCostM ≤ 2^21·2^μ`), the ladder
fits the levels (`ladderOK`), and the commitments are at most `28` high (`bodyShapes_height_le`).
Hence, wherever the sizes decode:

* **`wordsGoD_total_le`**: the compiled words cost at most `2^21·2^μ` on the roots the body's
  replay appends; their widths are at most `64` (`commitShapes_width_le`), so their longest
  lookup is at most `512` (`capOf_body_le`) and costs at most `22838` (`capOf_total_le`);
* the words the extractor reads are shaped (**`wordsGoD_shaped`**) and so is the body's trace
  (**`decBodyL_shaped`**), as the descent's bound (`LinkParts.desc`) needs.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto LeanVM.Ram.Extractor
open _root_.LeanVM.Parameters _root_.Pcs.Parameters _root_.LeanVM.Protocol
  Cost.Ram.Auto.LeanVM.Protocol _root_.Pcs _root_.LeanVM.Extraction Cost.Ram.Auto.LeanVM.Extraction
  LeanVM.Extraction.AgreementSet.Direct Common Common.Parameters
open _root_.LeanVM.Protocol.EndToEnd.Sound Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-- The body's commitments' shapes at `(μ, ρ)`. -/
def bodyShapes (μ ρ : ℕ) : List (ℕ × ℕ) := commitShapes (skCommitStack μ ρ 0 ++ skWhir μ ρ)

/-- What the extractor's bounds read of the shape `(μ, ρ)`, its body's shapes computed once. -/
def shapeOK (μ ρ : ℕ) : Bool :=
  let s := bodyShapes μ ρ
  rowsOK μ ρ 0 s && shapesOK μ ρ 0 s && decide (wordsCostM μ ρ 0 s ≤ 2 ^ 21 * 2 ^ μ) &&
    (s.all fun p ↦ decide (p.1 ≤ 28)) &&
    (Whir.ladder μ ρ).all fun cfg ↦ ladderOK μ ρ 0 0 cfg

/-- **The deployed shapes' certificate.** -/
theorem shapes_check : ((List.range 15).all fun m ↦ (List.range 4).all fun r ↦
    shapeOK (m + 16) (r + 1)) = true := by
  decide +kernel

private theorem shapeOK_at {μ ρ : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) : shapeOK μ ρ = true := by
  have h := shapes_check
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (μ - 16) (by omega) (ρ - 1) (by omega)
  rwa [Nat.sub_add_cancel hμ.1, Nat.sub_add_cancel hρ.1] at this

theorem shapeOK_of_admissible {μ ρ : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    rowsOK μ ρ 0 (bodyShapes μ ρ) = true ∧ shapesOK μ ρ 0 (bodyShapes μ ρ) = true ∧
      wordsCostM μ ρ 0 (bodyShapes μ ρ) ≤ 2 ^ 21 * 2 ^ μ ∧
      ∀ cfg, Whir.ladder μ ρ = some cfg → ladderOK μ ρ 0 0 cfg = true := by
  have := shapeOK_at hμ hρ
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h4⟩ := this
  refine ⟨h1, h2, h3, fun cfg hc ↦ ?_⟩
  rw [hc] at h4
  simpa [List.all_eq_true] using h4

/-- **The body's commitments' heights**: at most `28`. -/
theorem bodyShapes_height_le {μ ρ : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    ∀ s ∈ bodyShapes μ ρ, s.1 ≤ 28 := by
  have := shapeOK_at hμ hρ
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.1.2

/-- The sizes' decoder admits only the deployed shapes. -/
theorem admissible_bounds {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AgreementSet.decSizesL bc h = some (lay, ρ)) :
    (16 ≤ lay.stackLog ∧ lay.stackLog ≤ 30) ∧ 1 ≤ ρ ∧ ρ ≤ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := admissible_of_decSizesL hd
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- **The words on the body's roots**: at most `2^21·2^μ`, the preimage lookups on `d` within
their model. -/
theorem wordsGoD_total_le {d : Cost.Ram.Dict}
    (hpre : ∀ dg len, preimageInDC.price d dg len ≤ preimageInM len) {bc : List K}
    {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ} (hd : AgreementSet.decSizesL bc h = some (lay, ρ))
    {roots : List (Digest256 × ℕ × ℕ × ℕ)} (hr : roots.map rootShape = commitShapes (AgreementSet.skBodyL lay ρ)) :
    wordsGoDC.price d lay.stackLog ρ 0 roots ≤ 2 ^ 21 * 2 ^ lay.stackLog := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  obtain ⟨-, hok, hc, -⟩ := shapeOK_of_admissible hμ hρ
  rw [commitShapes_skBodyL, ← bodyShapes, ← hr] at *
  exact (wordsGoD_le_cost hpre hμ hρ 0 roots hok).trans hc

/-- **Every width the body commits is at most `64`.** -/
theorem commitShapes_width_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AgreementSet.decSizesL bc h = some (lay, ρ)) : ∀ s ∈ commitShapes (AgreementSet.skBodyL lay ρ), s.2 ≤ 64 := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  obtain ⟨-, hok, -⟩ := shapeOK_of_admissible hμ hρ
  rw [commitShapes_skBodyL]
  exact (shapesOK_spec 0 _ hok).2

/-- **Every height the body commits is below `64`.** -/
theorem commitShapes_height_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AgreementSet.decSizesL bc h = some (lay, ρ)) : ∀ s ∈ commitShapes (AgreementSet.skBodyL lay ρ), s.1 < 64 := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  obtain ⟨-, hok, -⟩ := shapeOK_of_admissible hμ hρ
  rw [commitShapes_skBodyL]
  exact shapesOK_height 0 _ hok

/-- **The body's roots' longest lookup is at most `512`.** -/
theorem capOf_body_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AgreementSet.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ × ℕ)}
    (hr : roots.map rootShape = commitShapes (AgreementSet.skBodyL lay ρ)) : AgreementSet.capOf roots ≤ 512 := by
  have hw := commitShapes_width_le hd
  rw [← hr] at hw
  exact (capOf_le (w := 64) roots fun x hx ↦ hw (rootShape x) (List.mem_map_of_mem hx)).trans (by decide)

/-- **The body's roots' longest lookup** (`capOf`): its price. -/
theorem capOf_total_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AgreementSet.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ × ℕ)}
    (hr : roots.map rootShape = commitShapes (AgreementSet.skBodyL lay ρ)) :
    AgreementSet.capOf.c0.price roots ≤ 22838 := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  obtain ⟨-, hok, -⟩ := shapeOK_of_admissible hμ hρ
  rw [commitShapes_skBodyL, ← bodyShapes, ← hr] at *
  obtain ⟨hl, hw⟩ := shapesOK_spec 0 _ hok
  have := capOf_price_le roots fun x hx ↦ by
    have : x.2.2.1 ≤ 64 := hw (rootShape x) (List.mem_map_of_mem hx)
    omega
  simp only [List.length_map] at hl
  rcases hl with hl | hl
  · simp only [List.map_eq_nil_iff] at hl; subst hl; simp at this; omega
  · omega

/-- **The words the extractor reads are shaped**: on the roots the body's replay appends. -/
theorem wordsGoD_shaped {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AgreementSet.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ × ℕ)}
    (hr : roots.map rootShape = commitShapes (AgreementSet.skBodyL lay ρ)) (d : Cost.Ram.Dict) :
    WordsShaped lay.stackLog ρ (wordsGoD d lay.stackLog ρ 0 roots) := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  have hok := (shapeOK_of_admissible hμ hρ).1
  rw [bodyShapes, ← commitShapes_skBodyL lay ρ, ← hr] at hok
  intro j x
  simpa using wordsGoD_rows_le d lay.stackLog ρ 0 roots hok j x

/-- **The body's trace is shaped.** -/
theorem decBodyL_shaped {bc : List K} {h h' : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    {tr : Whir.Sound.WhirTrace} (hd : AgreementSet.decSizesL bc h = some (lay, ρ))
    (hb : AgreementSet.decBodyL lay ρ h' = some tr) : TraceShaped lay.stackLog ρ tr 0 := by
  obtain ⟨hμ, hρ⟩ := admissible_bounds hd
  unfold AgreementSet.decBodyL decWhirCutP at hb
  obtain ⟨cfg, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
  exact decLevelsP_shaped lay.stackLog ρ 0 0 cfg _
    ((shapeOK_of_admissible hμ hρ).2.2.2 cfg hc) hb

end

end LeanVM.Ram.Price.Ext
