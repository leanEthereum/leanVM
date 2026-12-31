module

public import LeanVM.Ram.Price.Extractor.LinkAsmShapes
public import LeanVM.Ram.Price.Extractor.LinkAsmWords
import LeanVM.Ram.Price.Extractor.LinkAsmDecode

/-!
# The deployed shapes' certificate

The body's commitments are a function of `(μ, ρ)` and the stack's lanes (`commitShapes_skBodyL`),
at most as wide as at `64` lanes (`bodyShapes_le`). One kernel check over the admissible shapes at
`64` lanes (`Whir.Admissible`, **`shapes_check`**) gives what the extractor's bounds read of them
(`shapeOK`), and so at fewer lanes: the body's roots' rows fit their levels (`rowsOK`),
their widths and the words' price model fit (`shapesOK`, `wordsCostM ≤ 2^21·2^μ`), the ladder
fits the levels (`ladderOK`), and the commitments are at most `30` high (`bodyShapes_height_le`).
Hence, wherever the sizes decode:

* **`wordsGoD_total_le`**: the compiled words cost at most `2^21·2^μ` on the roots the body's
  replay appends; their widths are at most `64` (`commitShapes_width_le`), so their longest
  lookup is at most `512` (`capOf_body_le`) and costs at most `22838` (`capOf_total_le`);
* the words the extractor reads are shaped (**`wordsGoD_shaped`**) and so is the body's trace
  (**`decBodyL_shaped`**), as the descent's bound (`LinkParts.desc`) needs.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Parameters LeanVM.Protocol LeanVM.Extraction LeanVM.Extraction.AS.Direct
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-- The body's commitments' shapes at `(μ, ρ)`, the stack `lanes` wide. -/
def bodyShapes (μ ρ lanes : ℕ) : List (ℕ × ℕ) :=
  commitShapes (skCommitStack μ ρ lanes ++ skWhir μ ρ)

/-- The body's commitments at most `64` lanes wide are at most as wide as at `64`. -/
theorem bodyShapes_le (μ ρ : ℕ) {lanes : ℕ} (hl : lanes ≤ 64) :
    ShapesLE (bodyShapes μ ρ lanes) (bodyShapes μ ρ 64) := by
  unfold bodyShapes
  rw [commitShapes_append, commitShapes_append]
  exact (commitShapes_skCommitStack_le μ ρ hl).append (.refl _)

/-- What the extractor's bounds read of the shape `(μ, ρ)` at `64` lanes, its body's shapes
computed once. -/
def shapeOK (μ ρ : ℕ) : Bool :=
  let s := bodyShapes μ ρ 64
  rowsOK μ ρ 0 s && shapesOK μ ρ 0 s && decide (wordsCostM μ ρ 0 s ≤ 2 ^ 21 * 2 ^ μ) &&
    (s.all fun p ↦ decide (p.1 ≤ 30)) &&
    (Whir.ladder μ ρ).all fun cfg ↦ ladderOK μ ρ 0 0 cfg

/-- **The deployed shapes' certificate.** -/
theorem shapes_check : ((List.range 17).all fun m ↦ (List.range 4).all fun r ↦
    shapeOK (m + 16) (r + 1)) = true := by
  decide +kernel

private theorem shapeOK_at {μ ρ : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 32) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) : shapeOK μ ρ = true := by
  have h := shapes_check
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (μ - 16) (by omega) (ρ - 1) (by omega)
  rwa [Nat.sub_add_cancel hμ.1, Nat.sub_add_cancel hρ.1] at this

theorem shapeOK_of_admissible {μ ρ lanes : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 32) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hl : lanes ≤ 64) :
    rowsOK μ ρ 0 (bodyShapes μ ρ lanes) = true ∧ shapesOK μ ρ 0 (bodyShapes μ ρ lanes) = true ∧
      wordsCostM μ ρ 0 (bodyShapes μ ρ lanes) ≤ 2 ^ 21 * 2 ^ μ ∧
      ∀ cfg, Whir.ladder μ ρ = some cfg → ladderOK μ ρ 0 0 cfg = true := by
  have := shapeOK_at hμ hρ
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h4⟩ := this
  have hs := bodyShapes_le μ ρ hl
  refine ⟨rowsOK_mono hs h1, shapesOK_mono hs h2, (wordsCostM_mono hs).trans h3, fun cfg hc ↦ ?_⟩
  rw [hc] at h4
  simpa [List.all_eq_true] using h4

/-- **The body's commitments' heights**: at most `30`. -/
theorem bodyShapes_height_le {μ ρ lanes : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 32) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hl : lanes ≤ 64) : ∀ s ∈ bodyShapes μ ρ lanes, s.1 ≤ 30 := by
  have := shapeOK_at hμ hρ
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  intro s hs
  obtain ⟨s', hs', e, -⟩ := (bodyShapes_le μ ρ hl).exists_of_mem s hs
  exact e ▸ this.1.2 s' hs'

/-- The sizes' decoder admits only the deployed shapes, the stack at most `64` lanes wide. -/
theorem admissible_bounds {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) :
    (16 ≤ lay.stackLog ∧ lay.stackLog ≤ 32) ∧ (1 ≤ ρ ∧ ρ ≤ 4) ∧ lay.stackLanes ≤ 64 := by
  obtain ⟨h1, h2, h3, h4⟩ := admissible_of_decSizesL hd
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, (layOK_of_decSizesL hd).lanes⟩

/-- **The words on the body's roots**: at most `2^21·2^μ`, the preimage lookups on `d` within
their model. -/
theorem wordsGoD_total_le {d : LeanVM.Ram.Dict}
    (hpre : ∀ dg len, preimageInDC.price d dg len ≤ preimageInM len) {bc : List K}
    {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ} (hd : AS.decSizesL bc h = some (lay, ρ))
    {roots : List (Digest256 × ℕ × ℕ)} (hr : roots.map rootShape = commitShapes (AS.skBodyL lay ρ)) :
    wordsGoDC.price d lay.stackLog ρ 0 roots ≤ 2 ^ 21 * 2 ^ lay.stackLog := by
  obtain ⟨hμ, hρ, hl⟩ := admissible_bounds hd
  obtain ⟨-, hok, hc, -⟩ := shapeOK_of_admissible hμ hρ hl
  rw [commitShapes_skBodyL, ← bodyShapes, ← hr] at *
  exact (wordsGoD_le_cost hpre hμ hρ 0 roots hok).trans hc

/-- **Every width the body commits is at most `64`.** -/
theorem commitShapes_width_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) : ∀ s ∈ commitShapes (AS.skBodyL lay ρ), s.2 ≤ 64 := by
  obtain ⟨hμ, hρ, hl⟩ := admissible_bounds hd
  obtain ⟨-, hok, -⟩ := shapeOK_of_admissible hμ hρ hl
  rw [commitShapes_skBodyL]
  exact (shapesOK_spec 0 _ hok).2

/-- **Every height the body commits is below `64`.** -/
theorem commitShapes_height_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) : ∀ s ∈ commitShapes (AS.skBodyL lay ρ), s.1 < 64 := by
  obtain ⟨hμ, hρ, hl⟩ := admissible_bounds hd
  obtain ⟨-, hok, -⟩ := shapeOK_of_admissible hμ hρ hl
  rw [commitShapes_skBodyL]
  exact shapesOK_height 0 _ hok

/-- **The body's roots' longest lookup is at most `512`.** -/
theorem capOf_body_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ)}
    (hr : roots.map rootShape = commitShapes (AS.skBodyL lay ρ)) : AS.capOf roots ≤ 512 := by
  have hw := commitShapes_width_le hd
  rw [← hr] at hw
  exact (capOf_le (w := 64) roots fun x hx ↦ hw (rootShape x) (List.mem_map_of_mem hx)).trans (by decide)

/-- **The body's roots' longest lookup** (`capOf`): its price. -/
theorem capOf_total_le {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ)}
    (hr : roots.map rootShape = commitShapes (AS.skBodyL lay ρ)) :
    AS.capOf.c0.price roots ≤ 22838 := by
  obtain ⟨hμ, hρ, hl⟩ := admissible_bounds hd
  obtain ⟨-, hok, -⟩ := shapeOK_of_admissible hμ hρ hl
  rw [commitShapes_skBodyL, ← bodyShapes, ← hr] at *
  obtain ⟨hl, hw⟩ := shapesOK_spec 0 _ hok
  have := capOf_price_le roots fun x hx ↦ by
    have : x.2.2 ≤ 64 := hw (rootShape x) (List.mem_map_of_mem hx)
    omega
  simp only [List.length_map] at hl
  rcases hl with hl | hl
  · simp only [List.map_eq_nil_iff] at hl; subst hl; simp at this; omega
  · omega

/-- **The words the extractor reads are shaped**: on the roots the body's replay appends. -/
theorem wordsGoD_shaped {bc : List K} {h : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    (hd : AS.decSizesL bc h = some (lay, ρ)) {roots : List (Digest256 × ℕ × ℕ)}
    (hr : roots.map rootShape = commitShapes (AS.skBodyL lay ρ)) (d : LeanVM.Ram.Dict) :
    WordsShaped lay.stackLog ρ (wordsGoD d lay.stackLog ρ 0 roots) := by
  obtain ⟨hμ, hρ, hl⟩ := admissible_bounds hd
  have hok := (shapeOK_of_admissible hμ hρ hl).1
  rw [bodyShapes, ← commitShapes_skBodyL lay ρ, ← hr] at hok
  intro j x
  simpa using wordsGoD_rows_le d lay.stackLog ρ 0 roots hok j x

/-- **The body's trace is shaped.** -/
theorem decBodyL_shaped {bc : List K} {h h' : List EvP} {lay : Fast.LayoutLite} {ρ : ℕ}
    {tr : Whir.Sound.WhirTrace} (hd : AS.decSizesL bc h = some (lay, ρ))
    (hb : AS.decBodyL lay ρ h' = some tr) : TraceShaped lay.stackLog ρ tr 0 := by
  obtain ⟨hμ, hρ, hl⟩ := admissible_bounds hd
  unfold AS.decBodyL decWhirCutP at hb
  obtain ⟨cfg, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
  exact decLevelsP_shaped lay.stackLog ρ 0 0 cfg _
    ((shapeOK_of_admissible hμ hρ hl).2.2.2 cfg hc) hb

end

end LeanVM.Ram.Price.Ext
