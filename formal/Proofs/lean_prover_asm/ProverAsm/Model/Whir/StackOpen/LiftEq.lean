module

public import ProverAsm.Model.Whir.StackOpen.Lift
public import ProverAsm.Model.Whir.StackOpen.SpecWeight

/-!
# The lifted weight is the terms' weight

`lift_getD`: `Terms::lift` of a row `a` is, at offset `x` of the lane block, `Σ_t a[t]·K_t(x)`,
for the terms `initial_basis` builds. A block's live patterns sum their tables scaled by
`Σ_c a[c]·γ_c(h)` (`liveSum_eq`, `patternWeights_getD`), and every claim is in exactly one pattern,
whose table is the claim's (`ClaimsInv.claims_perm`); each ring adds `Φ'(eq)` on its window of the
block (`addRing_getD`), which is its terms' sum (`ring_window`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Sums -/

theorem foldl_add_eq_sum {α : Type} (L : List α) (f : α → E) (a : E) :
    L.foldl (fun s x ↦ s + f x) a = a + (L.map f).sum := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [ih, add_assoc]

theorem list_sum_range (n : Nat) (f : Nat → E) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem liveSum_eq (live : List (Pattern × E)) (j : Nat) :
    liveSum live j = (live.map fun pg ↦ pg.1.low.getD j 0 * pg.2).sum := by
  match live with
  | [] => rfl
  | (p, g) :: rest =>
    simp only [liveSum, List.map_cons, List.sum_cons]
    rw [foldl_add_eq_sum]

theorem sum_filter_live (L : List (Pattern × E)) (j : Nat) :
    ((L.filter (·.2 != 0)).map fun pg ↦ pg.1.low.getD j 0 * pg.2).sum =
      (L.map fun pg ↦ pg.1.low.getD j 0 * pg.2).sum := by
  induction L with
  | nil => rfl
  | cons pg L ih =>
    by_cases h : pg.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, List.map_cons, List.sum_cons, h, mul_zero,
        zero_add]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons]

/-! ## The patterns' part -/

theorem patternWeights_getD (T : Terms) (a : Array E) (h p : Nat) (hh : h < T.nBlocks)
    (hp : p < T.patterns.length) :
    (T.patternWeights a).getD (h * T.patterns.length + p) 0 =
      ((T.patterns[p].claims).map fun c ↦ a.getD c 0 * T.gammaAt c h).sum := by
  have := (flatMap_range_getD T.patterns.length (fun h ↦
    (T.patterns.map fun p ↦ p.claims.foldl (fun s c ↦ s + a.getD c 0 * T.gammaAt c h) 0).toArray)
    (fun _ ↦ by simp) T.nBlocks).2 h hh p hp
  rw [Terms.patternWeights, this, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some,
    foldl_add_eq_sum, zero_add]

theorem size_patternWeights (T : Terms) (a : Array E) :
    (T.patternWeights a).size = T.nBlocks * T.patterns.length := by
  rw [Terms.patternWeights]
  exact (flatMap_range_getD T.patterns.length (fun h ↦
    (T.patterns.map fun p ↦ p.claims.foldl (fun s c ↦ s + a.getD c 0 * T.gammaAt c h) 0).toArray)
    (fun _ ↦ by simp) T.nBlocks).1

/-- A block's live patterns, summed: `Σ_p π_p(j)·Σ_{c ∈ p} a[c]·γ_c(h)`. -/
theorem liveSum_block (T : Terms) (a : Array E) (h j : Nat) (hh : h < T.nBlocks) :
    liveSum ((List.zip T.patterns ((T.patternWeights a).extract (h * T.patterns.length)
        ((h + 1) * T.patterns.length)).toList).filter (·.2 != 0)) j =
      (T.patterns.map fun p ↦ p.low.getD j 0 *
        ((p.claims).map fun c ↦ a.getD c 0 * T.gammaAt c h).sum).sum := by
  rw [liveSum_eq, sum_filter_live]
  congr 1
  have hsz := size_patternWeights T a
  have hle : (h + 1) * T.patterns.length ≤ T.nBlocks * T.patterns.length :=
    Nat.mul_le_mul_right _ hh
  have hz : List.zip T.patterns ((T.patternWeights a).extract (h * T.patterns.length)
      ((h + 1) * T.patterns.length)).toList =
      T.patterns.map fun p ↦ (p, ((p.claims).map fun c ↦ a.getD c 0 * T.gammaAt c h).sum) := by
    apply List.ext_getElem
    · simp only [List.length_zip, List.length_map, Array.length_toList, Array.size_extract, hsz]
      rw [Nat.succ_mul] at hle ⊢
      rw [Nat.min_eq_left hle]
      omega
    · intro i h1 h2
      have hi : i < T.patterns.length := by simpa using h2
      simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList, Array.getElem_extract]
      congr 1
      rw [← patternWeights_getD T a h i hh hi, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [hsz]; nlinarith), Option.getD_some]
  rw [hz, List.map_map]
  rfl

/-! ## The rings' part -/

theorem getD_extract (a : Array E) (s e i : Nat) :
    (a.extract s e).getD i 0 = if i < min e a.size - s then a.getD (s + i) 0 else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split_ifs <;> simp_all

theorem addChunk_getD (rw : RingWeight) (start : Nat) (out : Array E) (j : Nat) (hj : j < out.size) :
    (rw.addChunk start out).getD j 0 =
      out.getD j 0 + rw.apply ((eqTable rw.point).getD (start + j) 0) := by
  simp [RingWeight.addChunk, Array.getD_eq_getD_getElem?, hj]

/-- **A ring adds `Φ'(eq)` on its window** `[off, off + len)` of block `h`. -/
theorem addRing_getD (block h : Nat) (out : Array E) (r : RingWeight × Nat × Nat)
    (hs : out.size = block) :
    (addRing block h out r).size = block ∧ ∀ j < block, (addRing block h out r).getD j 0 =
      out.getD j 0 + if r.2.1 ≤ h * block + j ∧ h * block + j < r.2.1 + r.2.2 then
        r.1.apply ((eqTable r.1.point).getD (h * block + j - r.2.1) 0) else 0 := by
  obtain ⟨rw, off, len⟩ := r
  simp only [addRing]
  have hf : (h + 1) * block = h * block + block := Nat.succ_mul _ _
  split
  · rename_i hlh
    have hA : max (h * block) off - h * block < min ((h + 1) * block) (off + len) - h * block := by
      omega
    have hB : min ((h + 1) * block) (off + len) - h * block ≤ block := by
      rw [Nat.succ_mul]; omega
    generalize hAdef : max (h * block) off - h * block = A at hA hB
    generalize hBdef : min ((h + 1) * block) (off + len) - h * block = B at hA hB
    have s1 : (out.extract 0 A).size = A := by simp only [Array.size_extract, hs]; omega
    have s2 : (rw.addChunk (max (h * block) off - off) (out.extract A B)).size = B - A := by
      simp only [RingWeight.addChunk, Array.size_ofFn, Array.size_extract, hs]; omega
    have s3 : (out.extract B block).size = block - B := by simp only [Array.size_extract, hs]; omega
    refine ⟨by rw [Array.size_append, Array.size_append, s1, s2, s3]; omega, fun j hj ↦ ?_⟩
    rw [getD_append, getD_append, Array.size_append, s1, s2]
    by_cases hjA : j < A
    · rw [ite_eq_left (by omega), ite_eq_left hjA, getD_extract, ite_eq_left (by rw [hs]; omega),
        ite_eq_right (by omega), add_zero, Nat.zero_add]
    · by_cases hjB : j < B
      · rw [ite_eq_left (by omega), ite_eq_right hjA,
          addChunk_getD _ _ _ _ (by rw [Array.size_extract, hs]; omega), getD_extract,
          ite_eq_left (by rw [hs]; omega), ite_eq_left (by omega)]
        congr 3
        · omega
        · omega
      · rw [ite_eq_right (by omega), getD_extract, ite_eq_left (by rw [hs]; omega),
          ite_eq_right (by omega), add_zero]
        congr 1
        omega
  · rename_i hlh
    exact ⟨hs, fun j hj ↦ by rw [ite_eq_right (by omega), add_zero]⟩

theorem foldl_addRing (block h : Nat) (rs : List (RingWeight × Nat × Nat)) (out : Array E)
    (hs : out.size = block) :
    (rs.foldl (addRing block h) out).size = block ∧ ∀ j < block,
      (rs.foldl (addRing block h) out).getD j 0 = out.getD j 0 + (rs.map fun r ↦
        if r.2.1 ≤ h * block + j ∧ h * block + j < r.2.1 + r.2.2 then
          r.1.apply ((eqTable r.1.point).getD (h * block + j - r.2.1) 0) else 0).sum := by
  induction rs generalizing out with
  | nil => exact ⟨hs, fun j _ ↦ by simp⟩
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := addRing_getD block h out r hs
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, fun j hj ↦ ?_⟩
    rw [List.foldl_cons, h4 j hj, h2 j hj, List.map_cons, List.sum_cons, add_assoc]

/-! ## A ring's window -/

theorem pointFactors_take (p : List E) (off logN lv : Nat) (hlv : lv ≤ logN) :
    (pointFactors p off logN).take lv = pointFactors (p.take lv) (off % 2 ^ lv) lv := by
  apply List.ext_getElem
  · simp [length_pointFactors]; omega
  · intro b h1 h2
    have hb : b < lv := by simpa [length_pointFactors] using h2
    simp only [List.getElem_take, pointFactors, List.getElem_map, List.getElem_range,
      List.getElem?_take, hb, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]

/-- The low and block factors multiply to the first `lv` factors. -/
theorem fprod_low_mid (fs : List Factor) (lowV lv : Nat) (hlow : lowV ≤ lv) (hlen : lv ≤ fs.length)
    (x : Nat) :
    fprod (splitFactors lowV lv fs).1 (x % 2 ^ lowV) * fprod (splitFactors lowV lv fs).2.1 (x / 2 ^ lowV) =
      fprod (fs.take lv) x := by
  rw [show fs.take lv = fs.take lowV ++ (fs.drop lowV).take (lv - lowV) by
    rw [← List.take_add, Nat.add_sub_cancel' hlow], fprod_append, List.length_take,
    Nat.min_eq_left (by omega)]
  rfl

theorem take_min_length (p : List E) (lv : Nat) : p.take (min p.length lv) = p.take lv := by
  rcases Nat.le_total p.length lv with h | h
  · rw [Nat.min_eq_left h, List.take_of_length_le le_rfl, List.take_of_length_le h]
  · rw [Nat.min_eq_right h]

theorem apply_ite_zero (rw : RingWeight) (c : Prop) [Decidable c] (v : E) :
    rw.apply (if c then v else 0) = if c then rw.apply v else 0 := by
  split <;> simp [apply_zero]

/-- **A ring's window is its terms' sum.** -/
theorem ring_window (a : Array E) (logN lv lowV nC offset : Nat) (w : RingWeight) (i : Nat)
    (hlow : lowV ≤ lv) (hlv : lv ≤ logN)
    (hal : 2 ^ w.point.length ∣ offset) (x : Nat) (hx : x < 2 ^ lv) :
    (if offset % 2 ^ lv ≤ x ∧ x < offset % 2 ^ lv + 2 ^ min w.point.length lv then
        (⟨a.extract (nC + degreeE * i) (nC + degreeE * i + degreeE),
          w.point.take (min w.point.length lv)⟩ : RingWeight).apply
          ((eqTable (w.point.take (min w.point.length lv))).getD (x - offset % 2 ^ lv) 0)
      else 0) =
      ∑ v ∈ Finset.range degreeE, a.getD (nC + degreeE * i + v) 0 *
        (if eBit ((ringOf logN lv lowV nC offset w i).fold.getD (x % 2 ^ lowV) 0 *
          (ringOf logN lv lowV nC offset w i).eHi.getD (x / 2 ^ lowV) 0) v then 1 else 0) := by
  have hfl : (pointFactors w.point offset logN).length = logN := length_pointFactors _ _ _
  obtain ⟨h1, h2, _⟩ := splitFactors_length lowV lv (pointFactors w.point offset logN) hlow
    (by rw [hfl]; exact hlv)
  have hxlo : x % 2 ^ lowV < 2 ^ lowV := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hxmid : x / 2 ^ lowV < 2 ^ (lv - lowV) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hlow]; exact hx
  have htl : (w.point.take lv).length = min w.point.length lv := by
    rw [List.length_take, Nat.min_comm]
  have hdvd : 2 ^ (w.point.take lv).length ∣ offset % 2 ^ lv := by
    rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by rw [List.length_take]; omega))]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by rw [List.length_take]; omega)) hal
  have he : (ringOf logN lv lowV nC offset w i).fold.getD (x % 2 ^ lowV) 0 *
      (ringOf logN lv lowV nC offset w i).eHi.getD (x / 2 ^ lowV) 0 =
      if offset % 2 ^ lv ≤ x ∧ x < offset % 2 ^ lv + 2 ^ min w.point.length lv then
        (eqTable (w.point.take (min w.point.length lv))).getD (x - offset % 2 ^ lv) 0 else 0 := by
    simp only [ringOf]
    rw [table_getD _ _ (by rw [h1]; exact hxlo), table_getD _ _ (by rw [h2]; exact hxmid),
      fprod_low_mid _ _ _ hlow (by rw [hfl]; exact hlv), pointFactors_take _ _ _ _ hlv,
      fprod_pointFactors _ _ _ _ (by rw [List.length_take]; omega)
        (Nat.mod_lt _ (Nat.two_pow_pos _)) hx,
      sliceVal_aligned _ _ _ hdvd, htl, take_min_length]
  rw [← apply_ite_zero, ← he, apply_eq_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [getD_extract]
  have hv' := Finset.mem_range.1 hv
  by_cases hin : v < min (nC + degreeE * i + degreeE) a.size - (nC + degreeE * i)
  · rw [ite_eq_left hin]; split <;> simp
  · have hsz : a.size ≤ nC + degreeE * i + v := by
      generalize degreeE = D at hin hv'; omega
    rw [ite_eq_right hin, getD_of_size_le _ _ hsz]; split <;> simp

/-! ## The lift -/

theorem getD_ofFn (n : Nat) (f : Fin n → E) (j : Nat) (hj : j < n) :
    (Array.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  simp [Array.getD_eq_getD_getElem?, hj]

theorem sum_flatMap_claims (L : List Pattern) (f : Nat → E) :
    ((L.flatMap Pattern.claims).map f).sum = (L.map fun p ↦ (p.claims.map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

theorem mul_list_sum {α : Type} (L : List α) (f : α → E) (c : E) :
    c * (L.map f).sum = (L.map fun x ↦ f x * c).sum := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons,
      mul_comm]

/-- **The lift of the terms' row `a`** is `Σ_t a[t]·K_t(x)`, for terms with the fields
`initial_basis` builds. -/
theorem terms_lift (T : Terms) (logN nC offset : Nat) (weights : List RingWeight)
    (hlowle : T.lowVars ≤ T.laneVars) (hlv : T.laneVars ≤ logN)
    (hranges : T.ranges.length = nC)
    (hperm : (T.patterns.flatMap Pattern.claims).Perm (List.range nC))
    (hlowp : ∀ p ∈ T.patterns, ∀ c ∈ p.claims, p.low = T.lowOf c)
    (hrings : T.rings = (List.range weights.length).map fun i ↦
      ringOf logN T.laneVars T.lowVars nC offset (weights.getD i default) i)
    (hal : ∀ w ∈ weights, 2 ^ w.point.length ∣ offset) (a : Array E) :
    (T.lift a).size = 2 ^ T.laneVars ∧ ∀ x < 2 ^ T.laneVars,
      (T.lift a).getD x 0 = sumRange T.nTerms fun t ↦ a.getD t 0 * T.kernel t x := by
  have hbl : T.nBlocks * 2 ^ T.lowVars = 2 ^ T.laneVars := by
    rw [Terms.nBlocks, ← pow_add, Nat.sub_add_cancel hlowle]
  have hrlen : T.rings.length = weights.length := by rw [hrings]; simp
  have hnT : T.nTerms = nC + degreeE * weights.length := by rw [Terms.nTerms, hranges, hrlen]
  have hF := fun h ↦ foldl_addRing (2 ^ T.lowVars) h (T.rings.map fun ring ↦
      ((⟨a.extract ring.first (ring.first + degreeE),
        ring.point.take (min ring.point.length T.laneVars)⟩ : RingWeight),
        ring.xOffset, 2 ^ min ring.point.length T.laneVars))
    (Array.ofFn (n := 2 ^ T.lowVars) fun j ↦ liveSum ((List.zip T.patterns
      ((T.patternWeights a).extract (h * T.patterns.length)
        ((h + 1) * T.patterns.length)).toList).filter (·.2 != 0)) j.val) (by simp)
  have hA := flatMap_range_getD (2 ^ T.lowVars) _ (fun h ↦ (hF h).1) T.nBlocks
  refine ⟨by rw [Terms.lift, hA.1, hbl], fun x hx ↦ ?_⟩
  have hblk : 0 < 2 ^ T.lowVars := Nat.two_pow_pos _
  have hh : x / 2 ^ T.lowVars < T.nBlocks := by
    rw [Nat.div_lt_iff_lt_mul hblk, hbl]; exact hx
  have hj : x % 2 ^ T.lowVars < 2 ^ T.lowVars := Nat.mod_lt _ hblk
  have hxe : x / 2 ^ T.lowVars * 2 ^ T.lowVars + x % 2 ^ T.lowVars = x := Nat.div_add_mod' _ _
  rw [Terms.lift]
  simp only
  rw [← hxe, hA.2 _ hh _ hj, (hF _).2 _ hj, hxe, getD_ofFn _ _ _ hj, liveSum_block T a _ _ hh,
    hnT, sumRange_eq_sum, Finset.sum_range_add, sum_range_blocks]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [List.map_congr_left (g := fun p ↦ (p.claims.map fun c ↦
        a.getD c 0 * T.gammaAt c (x / 2 ^ T.lowVars) * (T.lowOf c).getD (x % 2 ^ T.lowVars) 0).sum)
        (fun p hp ↦ by
          rw [mul_list_sum]
          refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
          rw [hlowp p hp c hc]),
      ← sum_flatMap_claims, (hperm.map _).sum_eq, list_sum_range]
    apply Finset.sum_congr rfl
    intro c hc
    rw [kernel_claim T c x (by rw [hranges]; exact Finset.mem_range.1 hc)]
    ring
  · rw [hrings, List.map_map, List.map_map, list_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hwm : weights.getD i default ∈ weights := getD_mem weights i hi'
    have hT : T.rings[i]'(by rw [hrlen]; exact hi') =
        ringOf logN T.laneVars T.lowVars nC offset (weights.getD i default) i := by
      simp only [hrings, List.getElem_map, List.getElem_range]
    simp only [Function.comp_apply]
    rw [show (ringOf logN T.laneVars T.lowVars nC offset (weights.getD i default) i).first =
        nC + degreeE * i from rfl,
      show (ringOf logN T.laneVars T.lowVars nC offset (weights.getD i default) i).xOffset =
        offset % 2 ^ T.laneVars from rfl,
      show (ringOf logN T.laneVars T.lowVars nC offset (weights.getD i default) i).point =
        (weights.getD i default).point from rfl,
      ring_window a logN T.laneVars T.lowVars nC offset _ i hlowle hlv (hal _ hwm) x hx]
    apply Finset.sum_congr rfl
    intro v hv
    have hk := kernel_ring T i v x (by rw [hrlen]; exact hi') (Finset.mem_range.1 hv)
    rw [hranges] at hk
    rw [hk, hT, Nat.add_assoc]

/-- **`Terms::lift` of the terms `initial_basis` builds**: over the lane block, entry `x` of the
lift of a row `a` is `Σ_t a[t]·K_t(x)`, the ring claims at blocks aligned to their points. -/
theorem lift_getD (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN)
    (hlam : lambdas.length = claims.length)
    (hal : ∀ w ∈ weights, 2 ^ w.point.length ∣ offset) (a : Array E) :
    ((initialBasis stack logN laneVars claims lambdas offset weights).terms.lift a).size =
        2 ^ laneVars ∧ ∀ x < 2 ^ laneVars,
      ((initialBasis stack logN laneVars claims lambdas offset weights).terms.lift a).getD x 0 =
        sumRange (initialBasis stack logN laneVars claims lambdas offset weights).terms.nTerms
          fun t ↦ a.getD t 0 *
            (initialBasis stack logN laneVars claims lambdas offset weights).terms.kernel t x := by
  simp only [initialBasis]
  set lowVars := min laneVars lowVarsMax with hlowVars
  have hlow : lowVars ≤ laneVars := Nat.min_le_left _ _
  have hC := claimsLoop logN laneVars lowVars (List.zip claims lambdas) hlow hlv
  set cl := (List.zip claims lambdas).zipIdx.foldl (claimStep logN laneVars lowVars) (#[], #[], [])
    with hcl
  have hflen : (List.zip claims lambdas).length = claims.length := by simp [hlam]
  rw [hflen] at hC
  have hR := ringsLoop logN laneVars lowVars claims.length offset cl.2.1 weights hlow hlv
    hC.lanes_size
  set rg := weights.zipIdx.foldl (ringStep logN laneVars lowVars claims.length offset) ([], cl.2.1)
    with hrg
  apply terms_lift (logN := logN) (nC := claims.length) (offset := offset) (weights := weights)
  case hlowle => exact hlow
  case hlv => exact hlv
  case hranges => simp
  case hperm =>
    have h := hC.claims_perm
    simp only at h ⊢
    rwa [List.flatMap_map]
  case hlowp =>
    intro p hp c hc
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    simp only [Terms.lowOf]
    obtain ⟨hck, hfac⟩ := hC.pat_claims p0 hp0 c hc
    refine (lowOf_find cl.2.2 _ (fun _ ↦ ?_) c p0.factors (hC.covered c hck) hC.pat_low ?_).symm ▸
      hC.pat_low p0 hp0
    · exact ⟨rfl, rfl⟩
    · intro p1 hp1 hcp1
      rw [← (hC.pat_claims p1 hp1 c hcp1).2, hfac]
  case hrings => exact hR.rings_eq
  case hal => exact hal

end ProverAsm.Model.Whir.StackOpen

end
