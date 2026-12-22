module

public import ProverAsm.Model.Whir.StackOpen.Build
public import ProverAsm.Model.Whir.StackOpen.Bits
public import Mathlib.Algebra.CharP.Two

/-!
# The terms of `initial_basis` are the batched weight

`initialBasis_weight`: on lane `l` and offset `x` inside it, the stack index
`y = l·2^laneVars + x`, the terms give `Σ_t A(l, t)·K_t(x)`, which is the claims' weights
`Σ_c λ_c·sliceVal(c, y)` and the rings' `Σ_i Φ_i(sliceVal(i, y))`, `Φ_i` the ring's
`RingWeight.apply`.

A ring's `apply` is additive (`applyHom`), so its `192` terms sum to `Φ(e·s)`
(`sum_apply_bits`), and a claim's factor tables multiply to its slice (`fprod_split`,
`fprod_pointFactors`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- **The weight the basis stands for** at lane `l` and offset `x`: `Σ_t A(l, t)·K_t(x)`. -/
def InitialBasis.weight (B : InitialBasis) (l x : Nat) : E :=
  sumRange B.terms.nTerms fun t ↦ B.a.getD (l * B.terms.nTerms + t) 0 * B.terms.kernel t x

/-! ## A ring weight's `apply` is additive -/

theorem apply_zero (rw : RingWeight) : rw.apply 0 = 0 := by
  rw [apply_eq_sum]; simp [eBit_zero]

theorem apply_add (rw : RingWeight) (u v : E) : rw.apply (u + v) = rw.apply u + rw.apply v := by
  simp only [apply_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [eBit_add]
  have h2 : rw.weights.getD w 0 + rw.weights.getD w 0 = 0 := by
    rw [← two_mul, CharTwo.two_eq_zero, zero_mul]
  cases eBit u w <;> cases eBit v w <;> simp only [Bool.xor_true, Bool.xor_false, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, h2]

/-- `RingWeight.apply`, a map of groups. -/
def applyHom (rw : RingWeight) : E →+ E := AddMonoidHom.mk' rw.apply (apply_add rw)

/-- **A ring's terms sum to `Φ(e·s)`.** -/
theorem sum_apply_bits (rw : RingWeight) (s e : E) :
    ∑ w ∈ Finset.range degreeE, rw.apply (coordinateBasis w * s) * (if eBit e w then 1 else 0) =
      rw.apply (e * s) := by
  conv_rhs => rw [← sum_bits e, Finset.sum_mul]
  change _ = applyHom rw _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp [applyHom, apply_zero]

/-! ## The index of a stack position -/

/-- Lane `l`, offset `x`: the low part, the block and the lane of `y = l·2^lv + x`. -/
theorem index_split (lowV lv l x : Nat) (hl : lowV ≤ lv) (hx : x < 2 ^ lv) :
    (l * 2 ^ lv + x) % 2 ^ lowV = x % 2 ^ lowV ∧
      (l * 2 ^ lv + x) / 2 ^ lowV % 2 ^ (lv - lowV) = x / 2 ^ lowV ∧
      (l * 2 ^ lv + x) / 2 ^ lowV / 2 ^ (lv - lowV) = l := by
  have hp : 2 ^ lv = 2 ^ lowV * 2 ^ (lv - lowV) := by rw [← pow_add]; congr 1; omega
  have hlo : 0 < 2 ^ lowV := Nat.two_pow_pos _
  have hmid : 0 < 2 ^ (lv - lowV) := Nat.two_pow_pos _
  have hx' : x / 2 ^ lowV < 2 ^ (lv - lowV) := by
    rw [Nat.div_lt_iff_lt_mul hlo, mul_comm, ← hp]; exact hx
  have hdiv : (l * 2 ^ lv + x) / 2 ^ lowV = l * 2 ^ (lv - lowV) + x / 2 ^ lowV := by
    rw [hp, show l * (2 ^ lowV * 2 ^ (lv - lowV)) = 2 ^ lowV * (l * 2 ^ (lv - lowV)) by ring,
      Nat.mul_add_div hlo]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, show l * (2 ^ lowV * 2 ^ (lv - lowV)) = 2 ^ lowV * (l * 2 ^ (lv - lowV)) by ring,
      Nat.mul_add_mod]
  · rw [hdiv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
  · rw [hdiv, Nat.mul_comm, Nat.mul_add_div hmid, Nat.div_eq_of_lt hx', add_zero]

/-- **A product of split factors** at `y = l·2^lv + x`: the low factors at `x`'s low part, the
block factors at its block, the lane factors at `l`. -/
theorem fprod_split (lowV lv : Nat) (fs : List Factor) (hlow : lowV ≤ lv) (hlen : lv ≤ fs.length)
    (l x : Nat) (hx : x < 2 ^ lv) :
    fprod (splitFactors lowV lv fs).1 (x % 2 ^ lowV) *
      fprod (splitFactors lowV lv fs).2.1 (x / 2 ^ lowV) * fprod (splitFactors lowV lv fs).2.2 l =
    fprod fs (l * 2 ^ lv + x) := by
  obtain ⟨h1, h2, _⟩ := splitFactors_length lowV lv fs hlow hlen
  obtain ⟨i1, i2, i3⟩ := index_split lowV lv l x hlow hx
  conv_rhs => rw [← splitFactors_append lowV lv fs, fprod_append, fprod_append, h1, h2, i1, i2, i3]
  ring

/-! ## A row of `A` -/

/-- Entry `t` of row `l` of `A`: a claim's lane weight, or ring `i`'s `Φ(basis_w·s(l))` at
`t = nC + 192·i + w`. -/
def rowVal (lanes : Array E) (lb nC l : Nat) (weights : List RingWeight) (t : Nat) : E :=
  if t < nC then lanes.getD (t * 2 ^ lb + l) 0
  else (weights.getD ((t - nC) / degreeE) default).apply
    (coordinateBasis ((t - nC) % degreeE) * lanes.getD ((nC + (t - nC) / degreeE) * 2 ^ lb + l) 0)

private theorem ringRowStep_inv (lanes : Array E) (lb nC l nR : Nat) (weights : List RingWeight)
    (rings : List Ring) (hw : weights.length = nR) (hr : rings.length = nR)
    (hfirst : ∀ i (h : i < rings.length), rings[i].first = nC + degreeE * i) (k : Nat)
    (hk : k < (List.zip weights rings).length) (row : Array E)
    (hI : row.size = nC + degreeE * nR ∧ ∀ t < nC + degreeE * nR, row.getD t 0 =
      if t < nC + degreeE * k then rowVal lanes lb nC l weights t else 0) :
    (ringRowStep lanes lb nC l row ((List.zip weights rings)[k], k)).size = nC + degreeE * nR ∧
      ∀ t < nC + degreeE * nR, (ringRowStep lanes lb nC l row ((List.zip weights rings)[k], k)).getD t 0 =
        if t < nC + degreeE * (k + 1) then rowVal lanes lb nC l weights t else 0 := by
  have hk' : k < nR := by simp [List.length_zip] at hk; omega
  rw [List.getElem_zip]
  have hfk := hfirst k (by omega)
  have hwk : weights.getD k default = weights[k]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show k < weights.length by omega]
  generalize weights[k]'_ = wk at hwk
  generalize rings[k]'_ = rk at hfk
  obtain ⟨hs, hg⟩ := hI
  unfold degreeE at *
  simp only [ringRowStep, Nat.shiftLeft_eq]
  generalize hsv : lanes.getD ((nC + k) * 2 ^ lb + l) 0 = sv
  have hrange : ∀ t, nC + 192 * k ≤ t → t < nC + 192 * (k + 1) →
      rowVal lanes lb nC l weights t = wk.apply (coordinateBasis (t - (nC + 192 * k)) * sv) := by
    intro t h1 h2
    have hq : (t - nC) / 192 = k := by omega
    have hm : (t - nC) % 192 = t - (nC + 192 * k) := by omega
    simp only [rowVal, degreeE, show ¬ t < nC by omega, ↓reduceIte, hq, hm, hwk, hsv]
  by_cases hs0 : sv = 0
  · simp only [hs0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hs, fun t ht ↦ ?_⟩
    rw [hg t ht]
    by_cases h1 : t < nC + 192 * k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : t < nC + 192 * (k + 1)
      · rw [ite_eq_left h2, hrange t (by omega) h2, hs0, mul_zero, apply_zero]
      · rw [ite_eq_right h2]
  · simp only [show (sv != 0) = true by simpa using hs0, ↓reduceIte, degreeE]
    obtain ⟨hs', hg'⟩ := foldl_setIfInBounds_getD (nC + 192 * k) (fun w ↦ rk.first + w)
      (fun w ↦ by simp only [hfk]) (fun w ↦ wk.apply (coordinateBasis w * sv)) row 192
    refine ⟨by rw [hs', hs], fun t ht ↦ ?_⟩
    rw [hg', hs]
    by_cases h1 : nC + 192 * k ≤ t ∧ t < nC + 192 * k + 192 ∧ t < nC + 192 * nR
    · rw [ite_eq_left h1, ite_eq_left (by omega), hrange t h1.1 (by omega)]
    · rw [ite_eq_right h1, hg t ht]
      by_cases h2 : t < nC + 192 * k
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- **Row `l` of `A`**: entry `t` is `rowVal`. -/
theorem aRow_getD (lanes : Array E) (lb nC nR l : Nat) (weights : List RingWeight)
    (rings : List Ring) (hw : weights.length = nR) (hr : rings.length = nR)
    (hfirst : ∀ i (h : i < rings.length), rings[i].first = nC + degreeE * i) :
    (aRow lanes lb nC (nC + degreeE * nR) weights rings l).size = nC + degreeE * nR ∧
      ∀ t < nC + degreeE * nR,
        (aRow lanes lb nC (nC + degreeE * nR) weights rings l).getD t 0 = rowVal lanes lb nC l weights t := by
  obtain ⟨hs0, hg0⟩ := foldl_setIfInBounds_getD 0 (fun c ↦ c) (fun c ↦ by omega)
    (fun c ↦ lanes.getD ((c <<< lb) + l) 0) (Array.replicate (nC + degreeE * nR) 0) nC
  have hlen : (List.zip weights rings).length = nR := by simp [hw, hr]
  have key := foldl_zipIdx_inv (List.zip weights rings)
    (fun k row ↦ row.size = nC + degreeE * nR ∧ ∀ t < nC + degreeE * nR, row.getD t 0 =
      if t < nC + degreeE * k then rowVal lanes lb nC l weights t else 0)
    (ringRowStep lanes lb nC l)
    (fun k hk row hI ↦ ringRowStep_inv lanes lb nC l nR weights rings hw hr hfirst k hk row hI) _
    ⟨by rw [hs0, Array.size_replicate], fun t ht ↦ by
      rw [hg0, Array.size_replicate]
      by_cases h : t < nC
      · rw [ite_eq_left ⟨Nat.zero_le _, by omega, ht⟩, ite_eq_left (by omega), Nat.sub_zero,
          Nat.shiftLeft_eq, rowVal, ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), getD_replicate]⟩
  rw [hlen] at key
  refine ⟨key.1, fun t ht ↦ ?_⟩
  have := key.2 t ht
  rw [ite_eq_left ht] at this
  exact this

/-! ## The kernels -/

theorem kernel_claim (T : Terms) (t x : Nat) (ht : t < T.ranges.length) :
    T.kernel t x = (T.lowOf t).getD (x % 2 ^ T.lowVars) 0 * T.gammaAt t (x / 2 ^ T.lowVars) := by
  simp only [Terms.kernel, ht, ↓reduceIte]

theorem kernel_ring (T : Terms) (i w x : Nat) (hi : i < T.rings.length) (hw : w < degreeE) :
    T.kernel (T.ranges.length + (degreeE * i + w)) x =
      if eBit ((T.rings[i].fold).getD (x % 2 ^ T.lowVars) 0 * (T.rings[i].eHi).getD (x / 2 ^ T.lowVars) 0) w
      then 1 else 0 := by
  have hq : (degreeE * i + w) / degreeE = i := by unfold degreeE at *; omega
  have hm : (degreeE * i + w) % degreeE = w := by unfold degreeE at *; omega
  simp only [Terms.kernel, show ¬ T.ranges.length + (degreeE * i + w) < T.ranges.length by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, hq, hm, List.getElem?_eq_getElem hi]

/-- The table of `π` a claim's pattern holds: its low factors'. -/
theorem lowOf_find (pats : List Pattern) (g : Pattern → Pattern)
    (hg : ∀ p, (g p).claims = p.claims ∧ (g p).low = p.low) (c : Nat) (F : List Factor)
    (hcov : ∃ p ∈ pats, c ∈ p.claims) (hlow : ∀ p ∈ pats, p.low = table p.factors)
    (hfac : ∀ p ∈ pats, c ∈ p.claims → p.factors = F) :
    (((pats.map g).find? fun p ↦ p.claims.contains c).map (·.low)).getD #[] = table F := by
  rw [List.find?_map]
  obtain ⟨p0, hp0, hc0⟩ := hcov
  cases h : pats.find? ((fun p ↦ p.claims.contains c) ∘ g) with
  | none =>
    have := List.find?_eq_none.1 h p0 hp0
    simp [(hg p0).1, hc0] at this
  | some p =>
    have hmem := List.mem_of_find?_eq_some h
    have hprop := List.find?_some h
    simp only [Function.comp_apply, (hg p).1] at hprop
    simp [(hg p).2, hlow p hmem, hfac p hmem (by simpa using hprop)]

/-- `Σ_{t < m·n} f t` by blocks of `m`. -/
theorem sum_range_blocks (f : Nat → E) (m : Nat) : ∀ n,
    ∑ t ∈ Finset.range (m * n), f t = ∑ i ∈ Finset.range n, ∑ w ∈ Finset.range m, f (m * i + w)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_blocks f m n, Finset.sum_range_succ]

/-! ## The weight -/

theorem getD_mem {α : Type} [Inhabited α] (L : List α) (i : Nat) (h : i < L.length) :
    L.getD i default ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem lt_stack (lb lv l x : Nat) (hl : l < 2 ^ lb) (hx : x < 2 ^ lv) :
    l * 2 ^ lv + x < 2 ^ (lb + lv) := by
  rw [pow_add]
  calc l * 2 ^ lv + x < l * 2 ^ lv + 2 ^ lv := by omega
    _ = (l + 1) * 2 ^ lv := by ring
    _ ≤ 2 ^ lb * 2 ^ lv := Nat.mul_le_mul_right _ hl

/-- A point's factors, split, multiply to its slice at `y = l·2^lv + x`. -/
theorem split_slice (logN lv lowV : Nat) (point : List E) (offset : Nat) (hlow : lowV ≤ lv)
    (hlv : lv ≤ logN) (hp : point.length ≤ logN) (ho : offset < 2 ^ logN) (l x : Nat)
    (hl : l < 2 ^ (logN - lv)) (hx : x < 2 ^ lv) :
    fprod (splitFactors lowV lv (pointFactors point offset logN)).1 (x % 2 ^ lowV) *
      fprod (splitFactors lowV lv (pointFactors point offset logN)).2.1 (x / 2 ^ lowV) *
      fprod (splitFactors lowV lv (pointFactors point offset logN)).2.2 l =
    sliceVal point offset (l * 2 ^ lv + x) := by
  rw [fprod_split lowV lv _ hlow (by rw [length_pointFactors]; exact hlv) l x hx,
    fprod_pointFactors _ _ _ _ hp ho]
  have := lt_stack (logN - lv) lv l x hl hx
  rwa [Nat.sub_add_cancel hlv] at this

/-- **The weight of terms with the fields `initial_basis` builds.** -/
theorem terms_weight (T : Terms) (lanes : Array E) (logN : Nat) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight)
    (hlv : T.laneVars ≤ logN) (hlowle : T.lowVars ≤ T.laneVars)
    (hpt : ∀ c ∈ claims, c.lowPoint.length ≤ logN ∧ c.offset < 2 ^ logN)
    (hw : ∀ w ∈ weights, w.point.length ≤ logN) (hoff : offset < 2 ^ logN)
    (hranges : T.ranges.length = claims.length)
    (hrings : T.rings = (List.range weights.length).map fun i ↦
      ringOf logN T.laneVars T.lowVars claims.length offset (weights.getD i default) i)
    (hlowOf : ∀ c < claims.length,
      T.lowOf c = table (claimSplit logN T.laneVars T.lowVars (claims.getD c default)).1)
    (hgamma : ∀ c < claims.length, ∀ h < 2 ^ (T.laneVars - T.lowVars),
      T.gammaAt c h = fprod (claimSplit logN T.laneVars T.lowVars (claims.getD c default)).2.1 h)
    (hlanesC : ∀ c < claims.length, ∀ l < 2 ^ (logN - T.laneVars),
      lanes.getD (c * 2 ^ (logN - T.laneVars) + l) 0 =
        lambdas.getD c 0 * fprod (claimSplit logN T.laneVars T.lowVars (claims.getD c default)).2.2 l)
    (hlanesR : ∀ i < weights.length, ∀ l < 2 ^ (logN - T.laneVars),
      lanes.getD ((claims.length + i) * 2 ^ (logN - T.laneVars) + l) 0 =
        fprod (splitFactors T.lowVars T.laneVars
          (pointFactors (weights.getD i default).point offset logN)).2.2 l)
    (l x : Nat) (hl : l < 2 ^ (logN - T.laneVars)) (hx : x < 2 ^ T.laneVars) :
    sumRange T.nTerms (fun t ↦
        ((Array.range (2 ^ (logN - T.laneVars))).flatMap
          (aRow lanes (logN - T.laneVars) claims.length T.nTerms weights T.rings)).getD
          (l * T.nTerms + t) 0 * T.kernel t x) =
      ∑ c ∈ Finset.range claims.length, lambdas.getD c 0 *
          sliceVal (claims.getD c default).lowPoint (claims.getD c default).offset
            (l * 2 ^ T.laneVars + x) +
      ∑ i ∈ Finset.range weights.length, (weights.getD i default).apply
          (sliceVal (weights.getD i default).point offset (l * 2 ^ T.laneVars + x)) := by
  have hrlen : T.rings.length = weights.length := by rw [hrings]; simp
  have hnT : T.nTerms = claims.length + degreeE * weights.length := by
    rw [Terms.nTerms, hranges, hrlen]
  have hfirst : ∀ i (h : i < T.rings.length), T.rings[i].first = claims.length + degreeE * i := by
    intro i h
    simp only [hrings, List.getElem_map, List.getElem_range, ringOf]
  have hrow := aRow_getD lanes (logN - T.laneVars) claims.length weights.length l weights T.rings
    rfl hrlen hfirst
  have hA := flatMap_range_getD (claims.length + degreeE * weights.length)
    (aRow lanes (logN - T.laneVars) claims.length (claims.length + degreeE * weights.length) weights
      T.rings)
    (fun l' ↦ (aRow_getD lanes (logN - T.laneVars) claims.length weights.length l' weights T.rings
      rfl hrlen hfirst).1) (2 ^ (logN - T.laneVars))
  have hxlo : x % 2 ^ T.lowVars < 2 ^ T.lowVars := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hxmid : x / 2 ^ T.lowVars < 2 ^ (T.laneVars - T.lowVars) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hlowle]
    exact hx
  rw [hnT, sumRange_eq_sum, Finset.sum_range_add, sum_range_blocks]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro c hc
    have hc' := Finset.mem_range.1 hc
    have hcm : claims.getD c default ∈ claims := getD_mem claims c hc'
    rw [hA.2 l hl c (by omega), hrow.2 c (by omega), rowVal, ite_eq_left hc',
      kernel_claim T c x (by omega), hlowOf c hc', hgamma c hc' _ hxmid, hlanesC c hc' l hl,
      table_getD _ _ (by
        obtain ⟨h1, _, _⟩ := splitFactors_length T.lowVars T.laneVars
          (pointFactors (claims.getD c default).lowPoint (claims.getD c default).offset logN) hlowle
          (by rw [length_pointFactors]; exact hlv)
        simp only [claimSplit, h1]; exact hxlo),
      ← split_slice logN T.laneVars T.lowVars _ _ hlowle hlv (hpt _ hcm).1 (hpt _ hcm).2 l x hl hx]
    simp only [claimSplit]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hwm : weights.getD i default ∈ weights := getD_mem weights i hi'
    have hti : ∀ w < degreeE, claims.length + (degreeE * i + w) <
        claims.length + degreeE * weights.length := by
      intro w hw'
      have : degreeE * i + degreeE ≤ degreeE * weights.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi'
      omega
    have hterm : ∀ w ∈ Finset.range degreeE,
        ((Array.range (2 ^ (logN - T.laneVars))).flatMap
          (aRow lanes (logN - T.laneVars) claims.length (claims.length + degreeE * weights.length)
            weights T.rings)).getD
          (l * (claims.length + degreeE * weights.length) + (claims.length + (degreeE * i + w))) 0 *
            T.kernel (claims.length + (degreeE * i + w)) x =
        (weights.getD i default).apply (coordinateBasis w *
          fprod (splitFactors T.lowVars T.laneVars
            (pointFactors (weights.getD i default).point offset logN)).2.2 l) *
          (if eBit (fprod (splitFactors T.lowVars T.laneVars
              (pointFactors (weights.getD i default).point offset logN)).1 (x % 2 ^ T.lowVars) *
            fprod (splitFactors T.lowVars T.laneVars
              (pointFactors (weights.getD i default).point offset logN)).2.1 (x / 2 ^ T.lowVars)) w
            then 1 else 0) := by
      intro w hw'
      have hw'' := Finset.mem_range.1 hw'
      have hd : 0 < degreeE := by decide
      have hq : (claims.length + (degreeE * i + w) - claims.length) / degreeE = i := by
        rw [Nat.add_sub_cancel_left, Nat.mul_add_div hd, Nat.div_eq_of_lt hw'', add_zero]
      have hm : (claims.length + (degreeE * i + w) - claims.length) % degreeE = w := by
        rw [Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hw'']
      obtain ⟨h1, h2, _⟩ := splitFactors_length T.lowVars T.laneVars
        (pointFactors (weights.getD i default).point offset logN) hlowle
        (by rw [length_pointFactors]; exact hlv)
      rw [hA.2 l hl _ (hti w hw''), hrow.2 _ (hti w hw''), rowVal, ite_eq_right (by omega), hq, hm,
        hlanesR i hi' l hl, ← hranges, kernel_ring T i w x (by omega) hw'']
      simp only [hrings, List.getElem_map, List.getElem_range, ringOf]
      rw [table_getD _ _ (by rw [h1]; exact hxlo), table_getD _ _ (by rw [h2]; exact hxmid)]
    rw [Finset.sum_congr rfl hterm, sum_apply_bits,
      split_slice logN T.laneVars T.lowVars _ _ hlowle hlv (hw _ hwm) hoff l x hl hx]

/-- **The terms of `initial_basis` are the batched weight**: at lane `l` and offset `x`, the
claims' `λ_c·sliceVal` and the rings' `Φ_i(sliceVal)` at the stack index `l·2^laneVars + x`. -/
theorem initialBasis_weight (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN)
    (hlam : lambdas.length = claims.length)
    (hpt : ∀ c ∈ claims, c.lowPoint.length ≤ logN ∧ c.offset < 2 ^ logN)
    (hw : ∀ w ∈ weights, w.point.length ≤ logN) (hoff : offset < 2 ^ logN)
    (l x : Nat) (hl : l < 2 ^ (logN - laneVars)) (hx : x < 2 ^ laneVars) :
    (initialBasis stack logN laneVars claims lambdas offset weights).weight l x =
      ∑ c ∈ Finset.range claims.length, lambdas.getD c 0 *
          sliceVal (claims.getD c default).lowPoint (claims.getD c default).offset
            (l * 2 ^ laneVars + x) +
      ∑ i ∈ Finset.range weights.length, (weights.getD i default).apply
          (sliceVal (weights.getD i default).point offset (l * 2 ^ laneVars + x)) := by
  simp only [InitialBasis.weight, initialBasis]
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
  have hrings := hR.rings_eq
  have hz : ∀ c < claims.length, (List.zip claims lambdas).getD c default =
      (claims.getD c default, lambdas.getD c 0) := by
    intro c hc
    have hc' : c < (List.zip claims lambdas).length := by rw [hflen]; exact hc
    have hc'' : c < lambdas.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some, List.getElem_zip,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc'', Option.getD_some]
  apply terms_weight (lanes := rg.2) (logN := logN) (claims := claims) (lambdas := lambdas)
    (offset := offset) (weights := weights)
  case hlv => exact hlv
  case hlowle => exact hlow
  case hpt => exact hpt
  case hw => exact hw
  case hoff => exact hoff
  case hranges => simp
  case hrings => exact hrings
  case hlowOf =>
    intro c hc
    simp only [Terms.lowOf]
    refine lowOf_find cl.2.2 _ (fun _ ↦ ?_) c _ (hC.covered c hc) hC.pat_low ?_
    · exact ⟨rfl, rfl⟩
    · intro p hp hcp
      rw [← (hC.pat_claims p hp c hcp).2, hz c hc]
  case hgamma =>
    intro c hc h hh
    have := hC.gamma_getD c hc h hh
    rw [hz c hc] at this
    exact this
  case hlanesC =>
    intro c hc l' hl'
    dsimp only at hl' ⊢
    have h1 := hR.lanes_old (c * 2 ^ (logN - laneVars) + l') (by
      have := Nat.mul_le_mul_right (2 ^ (logN - laneVars)) (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at this; omega)
    have h2 := hC.lanes_getD c hc l' hl'
    rw [hz c hc] at h2
    rw [h1, h2]
  case hlanesR => exact hR.lanes_getD
  case hl => exact hl
  case hx => exact hx

/-- **The shape of `initial_basis`**: one term per claim and `192` per ring weight, and `A` a row
of them for each of the `2^(logN - laneVars)` lanes. -/
theorem initialBasis_shape (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN)
    (hlam : lambdas.length = claims.length) :
    (initialBasis stack logN laneVars claims lambdas offset weights).terms.laneVars = laneVars ∧
    (initialBasis stack logN laneVars claims lambdas offset weights).terms.nTerms =
      claims.length + degreeE * weights.length ∧
    (initialBasis stack logN laneVars claims lambdas offset weights).a.size =
      2 ^ (logN - laneVars) * (claims.length + degreeE * weights.length) := by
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
  have hrlen : rg.1.length = weights.length := by rw [hR.rings_eq]; simp
  have hnT : claims.length + degreeE * rg.1.length = claims.length + degreeE * weights.length := by
    rw [hrlen]
  refine ⟨trivial, by simp [Terms.nTerms, hrlen], ?_⟩
  have hfirst : ∀ i (h : i < rg.1.length), rg.1[i].first = claims.length + degreeE * i := by
    intro i h
    simp only [hR.rings_eq, List.getElem_map, List.getElem_range, ringOf]
  have := (flatMap_range_getD (claims.length + degreeE * weights.length)
    (aRow rg.2 (logN - laneVars) claims.length (claims.length + degreeE * weights.length) weights rg.1)
    (fun l ↦ (aRow_getD rg.2 (logN - laneVars) claims.length weights.length l weights rg.1 rfl hrlen
      hfirst).1) (2 ^ (logN - laneVars))).1
  simp only [Terms.nTerms, List.length_map, List.length_range, hrlen]
  exact this

end ProverAsm.Model.Whir.StackOpen

end
