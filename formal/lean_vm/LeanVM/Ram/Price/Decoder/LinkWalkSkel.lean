module

public import LeanVM.Ram.Price.Decoder.LinkWalkOpen
public import LeanVM.Ram.Price.Extractor.LinkAsmCertificates

/-!
# The decoder compiled: the deferring verifier's skeleton

`decoderSkelN` (`Ram/Decoder/Walk.lean`) within its bounds, from the extractor's
(`Ram/Price/Extractor/LinkAsmDecode.lean`): the announced sizes from the bytecode's length, the
extractor's own compiled `sizesOfN` (`sizesOfN_le`), the final level's operations
(`finalExtraFrom_le`), the whole body (`skBodyFullL_price_le`). **`decoderSkelN_price_le`**, and
what the walk reads of the skeleton (`SkelFit`, **`decoderSkelN_fit`**): at most `2^15 + 2^12`
operations, `64` commitments and `7` openings, each commitment of height at most `28` and row at
most `64`, each opening of a commitment among the first `65`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Extraction.AS
open LeanVM.Extraction.Fast

@[expose] public section

/-! ## The final level's operations -/

/-- **The final level's operations after its folded polynomial.** -/
theorem finalExtra_le {logN index A : ℕ} {level : Whir.Level} (hN : logN ≤ 64) (hA : A ≤ 64)
    (hr : level.logInvRate ≤ 64) (hq : level.queries ≤ 256) (h5 : logN - A ≤ 5) :
    Auto.LeanVM.Ram.Decoder.finalExtra.c0.price logN index A level ≤ 460000 ∧
      (finalExtra logN index A level).length ≤ 300 := by
  have e1 := skGrind_le (b := Whir.queryGrindingBits) (by decide)
  have e2 := skGrind_length Whir.queryGrindingBits
  have e3 := sqSamples_le (d := logN - A + level.logInvRate) (by omega) level.queries
    level.queries (by omega) (by omega)
  have e4 : sqFinalSamples (logN - A + level.logInvRate) level.queries ≤ level.queries :=
    sqSamples_le_fuel _ _ _
  have e5 := replicate_le_closed Op.sample
    (n := sqFinalSamples (logN - A + level.logInvRate) level.queries) (by omega)
  have e6 := replicate_le_closed false (n := logN - A) (by omega)
  have e7 := skSum_le (c := 3) (by decide) (List.replicate (logN - A) false)
  have e8 := skSum_length 3 (List.replicate (logN - A) false)
  simp only [List.length_replicate] at e7 e8
  refine ⟨?_, by simp only [finalExtra]; len_simp; omega⟩
  rw [Auto.LeanVM.Ram.Decoder.finalExtra.c0.price_eq]
  len_simp
  generalize (skGrind Whir.queryGrindingBits).length = g at *
  generalize sqFinalSamples (logN - A + level.logInvRate) level.queries = q at *
  generalize (skSum 3 (List.replicate (logN - A) false)).length = t at *
  dl_ops
  link_norm
  omega

/-- **The final level's operations, of the levels from `index`.** -/
theorem finalExtraFrom_le {logN : ℕ} (hN : logN ≤ 64) : ∀ (index A : ℕ)
    (levels : List Whir.Level), LevelsSmall levels → index + levels.length ≤ 64 →
      A + (levels.map (·.fold)).sum ≤ 64 → logN - (A + (levels.map (·.fold)).sum) ≤ 5 →
      finalExtraFromC.price logN index A levels ≤ 460000 + 400 * levels.length + 100 ∧
        (finalExtraFrom logN index A levels).length ≤ 300
  | _, _, [], _, _, _, _ => by
    refine ⟨?_, by simp [finalExtraFrom]⟩
    rw [finalExtraFromC.price_eq]
    link_norm
    omega
  | index, A, [l], h, _, hA, hr => by
    have hl := h l List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hA hr
    obtain ⟨e1, e2⟩ := finalExtra_le (index := index) (A := A + l.fold) (level := l) hN hA
      hl.2.1 hl.2.2 hr
    refine ⟨?_, by simpa [finalExtraFrom] using e2⟩
    rw [finalExtraFromC.price_eq]
    simp only [List.length_cons, List.length_nil]
    dl_ops
    link_norm
    omega
  | index, A, l :: n :: rest, h, hI, hA, hr => by
    have hl := h l List.mem_cons_self
    simp only [List.length_cons] at hI
    obtain ⟨ih1, ih2⟩ := finalExtraFrom_le hN (index + 1) (A + l.fold) (n :: rest) h.tail
      (by simp only [List.length_cons]; omega)
      (by simp only [List.map_cons, List.sum_cons] at hA ⊢; omega)
      (by simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    simp only [List.map_cons, List.sum_cons] at hA
    refine ⟨?_, by simpa [finalExtraFrom] using ih2⟩
    rw [finalExtraFromC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte] at ih1 ⊢
    dl_ops
    link_norm
    omega

theorem cs_finalExtraFrom (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    commitShapes (finalExtraFrom logN index A levels) = []
  | _, _, [] => rfl
  | _, _, [l] => by simp [finalExtraFrom, finalExtra]
  | index, A, l :: n :: rest => by
    rw [finalExtraFrom, cs_finalExtraFrom logN (index + 1) (A + l.fold) (n :: rest)]

theorem qs_finalExtraFrom (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    ∀ q ∈ queryShapes (finalExtraFrom logN index A levels), q.1 < index + levels.length
  | _, _, [], q, hq => by simp [finalExtraFrom] at hq
  | index, A, [l], q, hq => by
    simp only [finalExtraFrom, finalExtra, qs_append, qs_skGrind, qs_rep_sample, qs_skSum,
      queryShapes_read, queryShapes_query, queryShapes_nil, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp
  | index, A, l :: n :: rest, q, hq => by
    rw [finalExtraFrom] at hq
    have := qs_finalExtraFrom logN (index + 1) (A + l.fold) (n :: rest) q hq
    simp only [List.length_cons] at this ⊢
    omega

theorem length_qs_finalExtraFrom (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    (queryShapes (finalExtraFrom logN index A levels)).length ≤ 1
  | _, _, [] => by simp [finalExtraFrom]
  | _, _, [l] => by simp [finalExtraFrom, finalExtra]
  | index, A, l :: n :: rest => by
    rw [finalExtraFrom]
    exact length_qs_finalExtraFrom logN (index + 1) (A + l.fold) (n :: rest)

/-- **The opening's whole skeleton**, at an admissible stack and rate. -/
theorem skWhirFullK_le {μ ρ : ℕ} (h : Whir.Admissible μ ρ) :
    skWhirFullKC.price μ ρ ≤ 6700000 ∧ (skWhirFullK μ ρ).length ≤ 2700 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, hsum, hres⟩ := ladder_facts h
  have hμ : μ ≤ 30 := h.2.1
  have e1 := skWhir_le h
  have e2 := skWhir_length h
  have e3 := ladder_le h
  obtain ⟨e4, e5⟩ := finalExtraFrom_le (logN := μ) (by omega) 0 0 cfg hsm (by omega) (by omega)
    (by omega)
  refine ⟨?_, by rw [skWhirFullK, hcfg]; simp only [List.length_append]; omega⟩
  have e6 := append_c0_le (skWhir μ ρ) (finalExtraFrom μ 0 0 cfg)
  rw [skWhirFullKC.price_eq, hcfg]
  simp only []
  link_norm
  omega

/-! ## The body -/

theorem skBodyL_eq (lay : LayoutLite) (ρ : ℕ) :
    skBodyL lay ρ = skBodyHeadL lay ρ ++ skWhir lay.stackLog ρ := by
  simp only [skBodyL, skBodyHeadL, List.append_assoc]

/-- **The whole body's skeleton, built.** -/
theorem skBodyFullL_price_le {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    Auto.LeanVM.Ram.Decoder.skBodyFullL.c0.price lay ρ ≤ 332000000 ∧
      (skBodyFullL lay ρ).length ≤ 2 ^ 15 + 2700 := by
  have e1 := skBodyHeadL_price_le h
  have e2 := skBodyHeadL_length_le h
  obtain ⟨e3, e4⟩ := skWhirFullK_le h.adm
  have e5 := append_c0_le (skBodyHeadL lay ρ) (skWhirFullK lay.stackLog ρ)
  refine ⟨?_, by rw [skBodyFullL, List.length_append]; omega⟩
  rw [Auto.LeanVM.Ram.Decoder.skBodyFullL.c0.price_eq]
  link_norm
  omega

/-- The commitments' heights, at every stack and rate: at most `28`. -/
theorem heights_check : ((List.range 15).all fun m ↦ (List.range 4).all fun r ↦
    (bodyShapes (m + 16) (r + 1)).all fun s ↦ decide (s.1 ≤ 28)) = true := by
  decide +kernel

/-- What the walk reads of an operation: a commitment's height at most `28` and its row at most
`64`; an opening's commitment at most the `64`th. -/
def OpFit : Op → Prop
  | .commit h _ r => h ≤ 28 ∧ r ≤ 64
  | .query i _ _ => i ≤ 64
  | _ => True

/-- What the walk reads of a skeleton: its length, its commitments, each operation. -/
structure SkelFit (sk : List Op) : Prop where
  len : sk.length ≤ 2 ^ 15 + 2 ^ 12
  commits : (commitShapes sk).length ≤ 64
  queries : (queryShapes sk).length ≤ 7
  ops : ∀ op ∈ sk, OpFit op

theorem opFit_skBodyL {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    ∀ op ∈ skBodyL lay ρ, OpFit op := by
  intro op hop
  cases op with
  | commit ht w r =>
    have hs := mem_commitShapes_of_mem hop
    rw [commitShapes_skBodyL] at hs
    obtain ⟨-, hok, -⟩ := shapeOK_of_admissible ⟨h.adm.1, h.adm.2.1⟩ ⟨h.adm.2.2.1, h.adm.2.2.2⟩
    have hw := (shapesOK_spec 0 _ hok).2 _ hs
    have hc := heights_check
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
    have hh := hc (lay.stackLog - 16) (by have := h.adm.1; have := h.adm.2.1
                                          unfold Whir.minLogStack Whir.maxLogStack at *; omega)
      (ρ - 1) (by have := h.adm.2.2; omega) _ (by
        have e1 : lay.stackLog - 16 + 16 = lay.stackLog := by
          have := h.adm.1; unfold Whir.minLogStack at this; omega
        have e2 : ρ - 1 + 1 = ρ := by have := h.adm.2.2.1; omega
        rw [e1, e2]
        exact hs)
    refine ⟨hh, ?_⟩
    rcases commit_row_skBodyL hop with rfl | rfl
    · exact h.lanes
    · exact hw
  | query i dp c =>
    exact ((queryShapes_skBodyL h).2 _ (mem_queryShapes_of_mem hop)).1
  | _ => trivial

/-- **The whole body's skeleton fits.** -/
theorem opFit_skBodyFullL {lay : LayoutLite} {ρ : ℕ} (h : LayOK lay ρ) :
    (∀ op ∈ skBodyFullL lay ρ, OpFit op) ∧ (commitShapes (skBodyFullL lay ρ)).length ≤ 64 ∧
      (queryShapes (skBodyFullL lay ρ)).length ≤ 7 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, -, -⟩ := ladder_facts h.adm
  have hx : skBodyFullL lay ρ = skBodyL lay ρ ++ finalExtraFrom lay.stackLog 0 0 cfg := by
    rw [skBodyFullL, skWhirFullK, hcfg, skBodyL_eq, List.append_assoc]
  refine ⟨fun op hop ↦ ?_, ?_, ?_⟩
  · rw [hx] at hop
    rcases List.mem_append.1 hop with hop | hop
    · exact opFit_skBodyL h op hop
    · cases op with
      | commit ht w r =>
        have := mem_commitShapes_of_mem hop
        rw [cs_finalExtraFrom] at this
        cases this
      | query i dp c =>
        have := qs_finalExtraFrom lay.stackLog 0 0 cfg _ (mem_queryShapes_of_mem hop)
        show i ≤ 64
        simp only [] at this
        omega
      | _ => trivial
  · rw [hx, cs_append, cs_finalExtraFrom, List.append_nil]
    exact commitShapes_skBodyL_le h
  · have := (queryShapes_skBodyL h).1
    have := length_qs_finalExtraFrom lay.stackLog 0 0 cfg
    rw [hx, qs_append, List.length_append]
    omega

/-! ## The skeleton -/

/-- **The deferring verifier's skeleton fits**, whatever the scalars announce. -/
theorem decoderSkelN_fit (n : ℕ) (xs : List E) : SkelFit (decoderSkelN n xs) := by
  unfold decoderSkelN
  rcases hs : sizesOfN n (xs.take skSizes.length) with _ | ⟨lay, ρ⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · have hok := layOK_of_sizesOfN hs
    obtain ⟨h1, h2, h4⟩ := opFit_skBodyFullL hok
    have h3 := (skBodyFullL_price_le hok).2
    refine ⟨?_, ?_, ?_, fun op hop ↦ ?_⟩
    · simp only [List.length_append, show skSizes.length = 8 from rfl]
      omega
    · simp only [cs_append, skSizes, cs_rep_read, List.nil_append]
      exact h2
    · simp only [qs_append, skSizes, qs_rep_read, List.nil_append]
      exact h4
    · rcases List.mem_append.1 hop with hop | hop
      · rw [skSizes, List.mem_replicate] at hop
        rw [hop.2]
        trivial
      · exact h1 op hop

/-- **The deferring verifier's skeleton, built** from the bytecode's length. -/
theorem decoderSkelN_price_le {n : ℕ} (hn : n < 2 ^ 64) (xs : List E) :
    decoderSkelNC.price n xs ≤ 681000000 := by
  have e1 := sizesOfN_le (n := n) (ann := xs.take skSizes.length) hn (by
    rw [List.length_take]; exact Nat.min_le_left _ _)
  have e2 := take_le skSizes.length xs (by decide)
  have e3 := replicate_le_closed Op.read (n := 2 + tables.length) (by decide)
  have e4 := length_le skSizes (by decide)
  have ht : tables.length = 6 := rfl
  have hk : skSizes.length = 8 := rfl
  rw [decoderSkelNC.price_eq]
  rcases hs : sizesOfN n (xs.take skSizes.length) with _ | ⟨lay, ρ⟩
  · simp only [hk, ht, loop_eq] at *
    dl_ops
    link_norm
    omega
  · have hok := layOK_of_sizesOfN hs
    obtain ⟨e5, e6⟩ := skBodyFullL_price_le hok
    have e7 := append_c0_le skSizes (skBodyFullL lay ρ)
    simp only [hk, ht, loop_eq] at *
    dl_ops
    link_norm
    omega

end

end LeanVM.Ram.Price.Dec
