module

public import ProverAsm.Model.Bus.Leaves.Serial

/-!
# What `build_leaves` returns

`buildLeaves_target`: on sides laid out by `layout`, a tree's `values` are its cells' targets (the
leaf of the block holding the cell, `1` past every block), its `fours` and `sixteens` the products
of four and sixteen of the cells padded with ones, and its `ones` runs of cells whose leaf is `1`,
sorted by start.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier

section

variable {blocks : List LeafBlock} {lens : Nat → Nat} {cols : Array (Array K)}

/-- The parallel pass's cells: below the first small block, every cell its target. -/
theorem pre_values (ht : Tiling blocks lens) (lv0 : Levels) {s A : Nat}
    (hsz : (lv0.values s).size = lens s) (hAl : A ≤ lens s)
    (hsmall : ∀ a ∈ blocks, a.side = s → a.kappa < chunked → A ≤ a.offset)
    (hne : ∃ a ∈ blocks, a.side = s) {p : Nat} (hp : p < A) :
    ((afterTasks blocks cols lv0).values s)[p]? = some (some (target blocks cols s p)) := by
  have tc := tasks_cover (cols := cols) ht lv0
  obtain ⟨a, ha, hh⟩ := ht.cover s p (by omega) hne
  rw [LeafBlock.holds_iff] at hh
  obtain ⟨rfl, h1, h2⟩ := hh
  have hk : chunked ≤ a.kappa := by
    by_contra hc; have := hsmall a ha rfl (by omega); omega
  obtain ⟨z0, len, hlo, hhi, -, -, -, hd⟩ := tc.2 a ha hk (p - a.offset) (by omega)
  have := hd.1 (p - a.offset - z0) (by omega) (by rw [(tc.1.1 a.side).1, hsz]; omega)
  rwa [show a.offset + z0 + (p - a.offset - z0) = p by omega] at this

theorem pre_fours (ht : Tiling blocks lens) (lv0 : Levels) {s A : Nat}
    (hsz : (lv0.fours s).size = (lens s + 3) / 4) (hAl : A ≤ lens s)
    (hsmall : ∀ a ∈ blocks, a.side = s → a.kappa < chunked → A ≤ a.offset)
    (hne : ∃ a ∈ blocks, a.side = s) {q : Nat} (hq : 4 * q < A) :
    ((afterTasks blocks cols lv0).fours s)[q]? = some (some (F4 (target blocks cols) s q)) := by
  have tc := tasks_cover (cols := cols) ht lv0
  obtain ⟨a, ha, hh⟩ := ht.cover s (4 * q) (by omega) hne
  rw [LeafBlock.holds_iff] at hh
  obtain ⟨rfl, h1, h2⟩ := hh
  have hk : chunked ≤ a.kappa := by
    by_contra hc; have := hsmall a ha rfl (by omega); omega
  have hal := Nat.dvd_trans (dvd16_pow (show 4 ≤ a.kappa from hk)) (ht.aligned a ha)
  obtain ⟨z0, len, hlo, hhi, h16, hl16, -, hd⟩ := tc.2 a ha hk (4 * q - a.offset) (by omega)
  have := hd.2.1 (q - (a.offset + z0) / 4) (by omega) (by rw [(tc.1.2.1 a.side).1, hsz]; omega)
  rwa [show (a.offset + z0) / 4 + (q - (a.offset + z0) / 4) = q by omega] at this

theorem pre_sixteens (ht : Tiling blocks lens) (lv0 : Levels) {s A : Nat}
    (hsz : (lv0.sixteens s).size = (lens s + 15) / 16) (hAl : A ≤ lens s)
    (hsmall : ∀ a ∈ blocks, a.side = s → a.kappa < chunked → A ≤ a.offset)
    (hne : ∃ a ∈ blocks, a.side = s) {q : Nat} (hq : 16 * q < A) :
    ((afterTasks blocks cols lv0).sixteens s)[q]? = some (some (F16 (target blocks cols) s q)) := by
  have tc := tasks_cover (cols := cols) ht lv0
  obtain ⟨a, ha, hh⟩ := ht.cover s (16 * q) (by omega) hne
  rw [LeafBlock.holds_iff] at hh
  obtain ⟨rfl, h1, h2⟩ := hh
  have hk : chunked ≤ a.kappa := by
    by_contra hc; have := hsmall a ha rfl (by omega); omega
  have hal := Nat.dvd_trans (dvd16_pow (show 4 ≤ a.kappa from hk)) (ht.aligned a ha)
  obtain ⟨z0, len, hlo, hhi, h16, hl16, -, hd⟩ := tc.2 a ha hk (16 * q - a.offset) (by omega)
  have := hd.2.2 (q - (a.offset + z0) / 16) (by omega) (by rw [(tc.1.2.2 a.side).1, hsz]; omega)
  rwa [show (a.offset + z0) / 16 + (q - (a.offset + z0) / 16) = q by omega] at this

end

/-! ## The serial pass's result -/

/-- `serialSide`'s parts. -/
theorem serialSide_eq (cols : Array (Array K)) (blocks : List LeafBlock) (empty : Bool) (len : Nat)
    (v f4 f16 : Array (Option E)) :
    serialSide cols blocks empty len v f4 f16 =
      let vt := (blocks.filter fun b ↦ b.kappa < chunked).foldl (smallStep cols) (v, len)
      let v' := if empty then vt.1.set! 0 (some 1) else vt.1
      let P := paddedProducts (v'.extract vt.2 v'.size) (f4.extract (vt.2 / 4) f4.size)
      (v', writeAt f4 (vt.2 / 4) P,
        writeAt f16 (vt.2 / 16) (paddedProducts P (f16.extract (vt.2 / 16) f16.size))) := rfl

theorem getElem?_writeAt_lo {d : Array (Option E)} {pos q : Nat} {src : Array (Option E)} (h : q < pos) :
    (writeAt d pos src)[q]? = d[q]? := by
  rw [getElem?_writeAt]; cases d[q]? <;> simp only [Option.map_none, Option.map_some]; rw [ite_f (by omega)]

theorem getElem?_writeAt_hi {d : Array (Option E)} {pos q : Nat} {src : Array (Option E)} (h1 : pos ≤ q)
    (h2 : q < pos + src.size) (hq : q < d.size) {v : Option E} (hv : src[q - pos]? = some v) :
    (writeAt d pos src)[q]? = some v := by
  rw [getElem?_writeAt, Array.getElem?_eq_getElem hq, Option.map_some, ite_t ⟨h1, h2⟩,
    getElem!_of_getElem? hv]

/-- The side's values, fours and sixteens when every cell holds its target. -/
theorem serial_side_full {T : Nat → Nat → E} {s n tail : Nat} {v' f4 f16 : Array (Option E)}
    (h4 : 16 ∣ tail) (htn : tail ≤ n) (hv : v'.size = n) (hvd : ∀ p < n, v'[p]? = some (some (T s p)))
    (hone : ∀ p, n ≤ p → T s p = 1)
    (hf4 : f4.size = (n + 3) / 4) (hpre4 : ∀ q < tail / 4, f4[q]? = some (some (F4 T s q)))
    (hf16 : f16.size = (n + 15) / 16) (hpre16 : ∀ q < tail / 16, f16[q]? = some (some (F16 T s q))) :
    let P := paddedProducts (v'.extract tail v'.size) (f4.extract (tail / 4) f4.size)
    (∀ q < (n + 3) / 4, (writeAt f4 (tail / 4) P)[q]? = some (some (F4 T s q))) ∧
    (∀ q < (n + 15) / 16, (writeAt f16 (tail / 16) (paddedProducts P (f16.extract (tail / 16) f16.size)))[q]? =
      some (some (F16 T s q))) := by
  intro P
  have hPsz : P.size = (n + 3) / 4 - tail / 4 := by
    simp only [P, size_paddedProducts, Array.size_extract]; omega
  have hP : ∀ r < P.size, P[r]? = some (some (F4 T s (tail / 4 + r))) := fun r hr ↦ by
    have := paddedProducts_target (T s) (base := tail) (by omega)
      (src := v'.extract tail v'.size) (dst := f4.extract (tail / 4) f4.size)
      (fun i hi ↦ by
        rw [Array.size_extract] at hi
        rw [extract_getElem! _ _ _ _ (by omega)]
        exact getElem!_of_getElem? (hvd _ (by omega)))
      (fun i hi ↦ hone _ (by rw [Array.size_extract] at hi; omega))
      (by rw [Array.size_extract, Array.size_extract]; omega) (r := r) (by rw [hPsz] at hr; simp only [Array.size_extract]; omega)
    exact this
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hlo : q < tail / 4
    · rw [getElem?_writeAt_lo hlo]; exact hpre4 q hlo
    · rw [getElem?_writeAt_hi (by omega) (by omega) (by omega) (hP (q - tail / 4) (by omega)),
        show tail / 4 + (q - tail / 4) = q by omega]
  · by_cases hlo : q < tail / 16
    · rw [getElem?_writeAt_lo hlo]; exact hpre16 q hlo
    · have hQ := paddedProducts_target (F4 T s) (base := tail / 4) (by omega) (src := P)
        (dst := f16.extract (tail / 16) f16.size)
        (fun i hi ↦ getElem!_of_getElem? (hP i hi))
        (fun i hi ↦ by
          unfold F4
          apply target4_ones
          intro j hj
          exact hone _ (by omega))
        (by rw [Array.size_extract]; omega) (r := q - tail / 16) (by simp only [Array.size_extract]; omega)
      rw [getElem?_writeAt_hi (by omega) (by rw [size_paddedProducts, Array.size_extract]; omega) (by omega) hQ,
        show tail / 4 / 4 + (q - tail / 16) = q by omega]
      rfl

/-! ## `build_leaves` -/

theorem buildLeaves_eq (sides : List Side) (cols pub : Array (Array K)) (s : Nat) :
    buildLeaves sides cols pub s =
      let B := leafBlocks sides cols.size
      let lens := fun s ↦ sideLen (sides.getD s default)
      let lv := afterTasks B (cols ++ pub) ⟨fun s ↦ Array.replicate (lens s) none,
        fun s ↦ Array.replicate ((lens s + 3) / 4) none, fun s ↦ Array.replicate ((lens s + 15) / 16) none⟩
      let r := serialSide (cols ++ pub) (B.filter fun b ↦ b.side = s) (sides.getD s default).1.isEmpty
        (lens s) (lv.values s) (lv.fours s) (lv.sixteens s)
      ⟨r.1, r.2.1, r.2.2, onesOf (B.filter fun b ↦ b.side = s)⟩ := rfl

theorem onesOf_spec {blocks : List LeafBlock} {lens : Nat → Nat} {cols : Array (Array K)}
    (ht : Tiling blocks lens) (s : Nat) :
    (∀ r ∈ onesOf (blocks.filter fun b ↦ b.side = s), ∀ p, r.1 ≤ p → p < r.2 → target blocks cols s p = 1) ∧
      (onesOf (blocks.filter fun b ↦ b.side = s)).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  unfold onesOf
  refine ⟨fun r hr p h1 h2 ↦ ?_, ?_⟩
  · rw [List.mem_mergeSort] at hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    rw [List.mem_filter, List.mem_filter, decide_eq_true_iff, decide_eq_true_iff] at hb
    obtain ⟨⟨hbm, rfl⟩, -, -⟩ := hb
    simp only at h1 h2
    rw [show p = b.offset + (p - b.offset) by omega, target_eq cols ht hbm (by omega)]
    unfold LeafBlock.leafAt
    rw [ite_f (by omega)]
  · have := List.pairwise_mergeSort (le := fun a b : Nat × Nat ↦ decide (a.1 ≤ b.1))
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (((blocks.filter fun b ↦ b.side = s).filter fun b ↦ chunked ≤ b.kappa ∧ b.rows < 2 ^ b.kappa).map
        fun b ↦ (b.offset + b.rows, b.offset + 2 ^ b.kappa))
    exact this.imp fun h ↦ by simpa using h

/-- **`build_leaves`' trees**: on sides laid out by `layout`, side `s`'s leaves are its cells'
targets, its fours and sixteens the products of four and of sixteen of its cells padded with ones,
and its runs of ones are cells whose leaf is `1`, sorted. -/
theorem buildLeaves_target (sides : List Side) (cols pub : Array (Array K))
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1)
    (s : Nat) :
    let T := target (leafBlocks sides cols.size) (cols ++ pub)
    let n := sideLen (sides.getD s default)
    let out := buildLeaves sides cols pub s
    out.values.size = n ∧ (∀ p < n, out.values[p]? = some (some (T s p))) ∧ (∀ p, n ≤ p → T s p = 1) ∧
      out.fours.size = (n + 3) / 4 ∧ (∀ q < (n + 3) / 4, out.fours[q]? = some (some (F4 T s q))) ∧
      out.sixteens.size = (n + 15) / 16 ∧
      (∀ q < (n + 15) / 16, out.sixteens[q]? = some (some (F16 T s q))) ∧
      (∀ r ∈ out.ones, ∀ p, r.1 ≤ p → p < r.2 → T s p = 1) ∧ out.ones.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  intro T n out
  have ht := tiling_leafBlocks sides cols.size hlay
  have tc := tasks_cover (cols := cols ++ pub) ht ⟨fun s ↦ Array.replicate (sideLen (sides.getD s default)) none,
    fun s ↦ Array.replicate ((sideLen (sides.getD s default) + 3) / 4) none,
    fun s ↦ Array.replicate ((sideLen (sides.getD s default) + 15) / 16) none⟩
  have hone : ∀ p, n ≤ p → T s p = 1 := fun p hp ↦ target_of_ge (cols ++ pub) ht hp
  have hos := onesOf_spec (cols := cols ++ pub) ht s
  simp only [out, buildLeaves_eq, serialSide_eq]
  generalize hlv : afterTasks (leafBlocks sides cols.size) (cols ++ pub) _ = lv at tc
  have hv0 : (lv.values s).size = n := by rw [(tc.1.1 s).1, Array.size_replicate]
  have hf40 : (lv.fours s).size = (n + 3) / 4 := by rw [(tc.1.2.1 s).1, Array.size_replicate]
  have hf160 : (lv.sixteens s).size = (n + 15) / 16 := by rw [(tc.1.2.2 s).1, Array.size_replicate]
  have hSL : ∀ b ∈ ((leafBlocks sides cols.size).filter fun b ↦ b.side = s).filter (fun b ↦ b.kappa < chunked),
      b.onto = false ∧ ∀ z < 2 ^ b.kappa, T s (b.offset + z) = b.leafAt (cols ++ pub) z := by
    intro b hb
    rw [List.mem_filter, List.mem_filter, decide_eq_true_iff] at hb
    obtain ⟨⟨hbm, hs⟩, -⟩ := hb
    subst hs
    exact ⟨ht.notOnto b hbm, fun z hz ↦ target_eq _ ht hbm hz⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := small_loop (F := T s) _ (lv.values s, n) hSL
  generalize hvt : List.foldl (smallStep (cols ++ pub)) (lv.values s, n) _ = vt at l1 l2 l3 l4 l5
  rw [hv0] at l1 l3 l4
  have hn : sideLen (sides.getD s default) = n := rfl
  by_cases hne : ∃ a ∈ leafBlocks sides cols.size, a.side = s
  · -- A side with blocks: the small blocks from `A` on, the chunked ones below it.
    have hemp : (sides.getD s default).1.isEmpty = false := by
      obtain ⟨a, ha, rfl⟩ := hne
      obtain ⟨s', i, hs', hi, rfl⟩ := mem_leafBlocks ha
      simp only [leafBlock_side, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs',
        Option.getD_some, List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_length_pos (by omega)
    obtain ⟨A, hA16, hAle, hbig, hsmall, hlast⟩ := ht.split s hne
    simp only [hn] at hAle hlast
    have htail : vt.2 = A := by
      rw [l5]
      apply Nat.le_antisymm
      · rcases hlast with h | ⟨a, ha, has, hk, ho⟩
        · rw [h]; exact foldl_min_le_init _ _
        · rw [← ho]
          exact foldl_min_le _ _ a (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha, decide_eq_true has⟩,
            decide_eq_true hk⟩)
      · apply foldl_min_ge _ _ hAle
        intro b hb
        rw [List.mem_filter, List.mem_filter] at hb
        exact hsmall b hb.1.1 (of_decide_eq_true hb.1.2) (of_decide_eq_true hb.2)
    have hvd : ∀ p < n, vt.1[p]? = some (some (T s p)) := by
      intro p hp
      by_cases hpA : p < A
      · apply l2
        rw [← hlv]
        exact pre_values ht _ (by simp) hAle hsmall hne hpA
      · obtain ⟨a, ha, hh⟩ := ht.cover s p hp hne
        rw [LeafBlock.holds_iff] at hh
        obtain ⟨has, h1, h2⟩ := hh
        have hk : a.kappa < chunked := by
          by_contra hc; have := hbig a ha has (by omega); omega
        have := l4 a (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha, decide_eq_true has⟩, decide_eq_true hk⟩)
          (p - a.offset) (by omega) (by omega)
        rwa [show a.offset + (p - a.offset) = p by omega] at this
    have full := serial_side_full (T := T) (s := s) (n := n) (tail := vt.2) (v' := vt.1)
      (f4 := lv.fours s) (f16 := lv.sixteens s) (by rw [htail]; exact hA16) (by rw [htail]; exact hAle)
      l1 hvd hone hf40 (fun q hq ↦ by
        rw [← hlv]; exact pre_fours ht _ (by simp) hAle hsmall hne (by rw [htail] at hq; omega))
      hf160 (fun q hq ↦ by
        rw [← hlv]; exact pre_sixteens ht _ (by simp) hAle hsmall hne (by rw [htail] at hq; omega))
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    exact ⟨l1, hvd, hone, by rw [size_writeAt, hf40], full.1, by rw [size_writeAt, hf160], full.2,
      hos.1, hos.2⟩
  · -- A side without blocks: one identity leaf.
    have hne' : ∀ a ∈ leafBlocks sides cols.size, a.side ≠ s := fun a ha h ↦ hne ⟨a, ha, h⟩
    have hn1 : n = 1 := ht.empty s hne'
    have hT1 : ∀ p, T s p = 1 := fun p ↦ target_of_none _ fun a ha ↦ by
      rw [LeafBlock.holds, decide_eq_false_iff_not]; exact fun h ↦ hne' a ha h.1
    have hF4 : ∀ q, F4 T s q = 1 := fun q ↦ target4_ones fun j _ ↦ hT1 _
    have hF16 : ∀ q, F16 T s q = 1 := fun q ↦ target4_ones fun j _ ↦ hF4 _
    have hemp : (sides.getD s default).1.isEmpty = true := by
      rw [List.isEmpty_iff]
      by_contra hc
      by_cases hs : s < sides.length
      · have hi : 0 < sides[s].1.length := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hc
          exact List.length_pos_of_ne_nil hc
        exact hne ⟨_, leafBlock_mem (pub := cols.size) hs hi, rfl⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hc
        exact hc rfl
    have hSLnil : ((leafBlocks sides cols.size).filter fun b ↦ b.side = s).filter
        (fun b ↦ b.kappa < chunked) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      rw [List.mem_filter] at hb
      exact absurd (of_decide_eq_true hb.2) (hne' b hb.1)
    rw [hSLnil, List.foldl_nil] at hvt
    subst hvt
    simp only [hemp, ↓reduceIte]
    rw [hn1] at hv0 hf40 hf160 ⊢
    have hv1 : ((lv.values s).set! 0 (some 1))[0]? = some (some 1) := by
      rw [getElem?_set!, Array.getElem?_eq_getElem (by omega)]; rfl
    have hP : paddedProducts (((lv.values s).set! 0 (some 1)).extract 1 ((lv.values s).set! 0 (some 1)).size)
        ((lv.fours s).extract (1 / 4) (lv.fours s).size) = #[some 1] := by
      apply Array.ext (by rw [size_paddedProducts, Array.size_extract, hf40]; rfl)
      intro i h1 _
      rw [size_paddedProducts, Array.size_extract, hf40] at h1
      obtain rfl : i = 0 := by omega
      apply Option.some.inj
      rw [← Array.getElem?_eq_getElem, getElem?_paddedProducts, Array.getElem?_eq_getElem (by
        rw [Array.size_extract, hf40]; omega), Option.map_some]
      simp [Array.size_extract, Array.set!_eq_setIfInBounds, hv0, prodOpt]
    refine ⟨by simp [Array.set!_eq_setIfInBounds, hv0], fun p hp ↦ ?_, fun p _ ↦ hT1 p, by rw [size_writeAt, hf40],
      fun q hq ↦ ?_, by rw [size_writeAt, hf160], fun q hq ↦ ?_, hos.1, hos.2⟩
    · obtain rfl : p = 0 := by omega
      rw [hv1, hT1]
    · obtain rfl : q = 0 := by omega
      rw [hP, getElem?_writeAt_hi (by omega) (by simp) (by omega) (v := some 1) rfl, hF4]
    · obtain rfl : q = 0 := by omega
      rw [hP, getElem?_writeAt_hi (by omega) (by simp [size_paddedProducts, hf160]) (by omega)
        (v := some 1) (by simp [getElem?_paddedProducts, hf160, prodOpt]), hF16]

end ProverAsm.Model.Bus.Leaves

end
