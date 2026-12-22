module

public import ProverAsm.Model.Whir.StackOpen.Weight
public import ProverAsm.Model.Whir.StackOpen.Open

/-!
# The terms of `initial_basis` are the specification's weight table

The specification's scatter (`basisNat`) adds each claim's slice when the claim has its usual
shape (`ClaimDesc.Sliced`): a column claim's equality table on its block, the ring claim's `Φ` of
the equality table on `q_keccak`'s block, the out-of-domain claim's on the whole stack
(`addClaim_sliced`, `basisNat_sliced`). The opening receives the column and out-of-domain claims
as point claims at their blocks (`toPoint`) and the ring claim as its weight `λ·Φ` at
`q_keccak`'s block, so `initialBasis_eq_basisTableA`: the terms' weight at lane `l` and offset
`x` is `basisTableA`'s entry `x·2^6 + l`, the stack in WHIR order.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

instance : Inhabited ClaimDesc := ⟨.ood [] 0⟩

/-- A claim of the shape the scatter adds as a slice. -/
def Sliced (μ : Nat) : ClaimDesc → Prop
  | .column layout c =>
    c.point.length = (layout.placement c.column).variableCount ∧
      (layout.placement c.column).variableCount ≤ μ ∧ layout.stackLog = μ
  | .ring layout _ point f g =>
    point.length = (layout.placement qkeccak).variableCount ∧
      (layout.placement qkeccak).variableCount ≤ μ ∧ f.length = ringMapWidth ∧
      g.length = ringMapWidth
  | .ood z _ => z.length = μ

/-- Whether a claim is the ring-switching claim. -/
def isRing : ClaimDesc → Bool
  | .ring .. => true
  | _ => false

/-- The point claim the opening receives for a column or out-of-domain claim: its point at its
block. -/
def toPoint (μ : Nat) : ClaimDesc → PointClaim
  | .column layout c =>
    ⟨blockOff μ (layout.placement c.column).variableCount (layout.placement c.column).index,
      c.point, c.value⟩
  | .ood z v => ⟨0, z, v⟩
  | .ring .. => default

/-- `q_keccak`'s block: the ring claim's offset. -/
def ringOffset (μ : Nat) (layout : Layout) : Nat :=
  blockOff μ (layout.placement qkeccak).variableCount (layout.placement qkeccak).index

/-- A claim's weight at the stack index `y`, as a slice. -/
def sliceAt (μ : Nat) (y : Nat) : ClaimDesc → E
  | .ring layout _ point f g => ringPhi f g (sliceVal point (ringOffset μ layout) y)
  | .column layout c =>
    sliceVal c.point (blockOff μ (layout.placement c.column).variableCount
      (layout.placement c.column).index) y
  | .ood z _ => sliceVal z 0 y

/-! ## Slices at aligned offsets -/

theorem blockOff_dvd (μ v index : Nat) : 2 ^ v ∣ blockOff μ v index := Nat.dvd_mul_left _ _

theorem blockOff_lt (μ v index : Nat) (hv : v ≤ μ) : blockOff μ v index < 2 ^ μ := by
  unfold blockOff
  have h := Nat.mod_lt (index / 2 ^ v) (Nat.two_pow_pos (μ - v))
  calc index / 2 ^ v % 2 ^ (μ - v) * 2 ^ v < 2 ^ (μ - v) * 2 ^ v :=
        Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
    _ = 2 ^ μ := by rw [← pow_add, Nat.sub_add_cancel hv]

/-- **A slice at an aligned offset** is the equality table on `[off, off + 2^|p|)`. -/
theorem sliceVal_aligned (p : List E) (off y : Nat) (hal : 2 ^ p.length ∣ off) :
    sliceVal p off y =
      if off ≤ y ∧ y < off + 2 ^ p.length then (eqTable p).getD (y - off) 0 else 0 := by
  obtain ⟨q, rfl⟩ := hal
  have hp : 0 < 2 ^ p.length := Nat.two_pow_pos _
  have hq : 2 ^ p.length * q / 2 ^ p.length = q := Nat.mul_div_cancel_left _ hp
  unfold sliceVal
  rw [hq]
  by_cases h : 2 ^ p.length * q ≤ y ∧ y < 2 ^ p.length * q + 2 ^ p.length
  · have hdiv : y / 2 ^ p.length = q :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h.1)
        (by rw [Nat.succ_mul, Nat.mul_comm]; exact h.2)
    have hmod : y % 2 ^ p.length = y - 2 ^ p.length * q := by
      rw [Nat.mod_eq_sub_mul_div, hdiv]
    rw [ite_eq_left hdiv, ite_eq_left h, hmod]
  · have hdiv : y / 2 ^ p.length ≠ q := by
      intro hd
      apply h
      have h1 := Nat.div_mul_le_self y (2 ^ p.length)
      have h2 := Nat.lt_div_mul_add (a := y) hp
      rw [hd] at h1 h2
      constructor
      · rw [Nat.mul_comm]; exact h1
      · rw [Nat.mul_comm]; exact h2
    rw [ite_eq_right hdiv, ite_eq_right h]

/-! ## The scatter adds slices -/

theorem getD_map_phi (a : Array E) (f g : List E) (i : Nat) :
    (a.map (ringPhi f g)).getD i 0 = ringPhi f g (a.getD i 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp [ringPhi_zero]

/-- **The scatter adds a sliced claim's slice.** -/
theorem addClaim_sliced (μ : Nat) (acc : Array E) (s : E) (d : ClaimDesc) (hd : Sliced μ d)
    (hs : acc.size = 2 ^ μ) :
    (addClaim μ acc s d).size = 2 ^ μ ∧
      ∀ y < 2 ^ μ, (addClaim μ acc s d).getD y 0 = acc.getD y 0 + s * sliceAt μ y d := by
  cases d with
  | column layout c =>
    obtain ⟨hlen, hv, hμ⟩ := hd
    simp only [addClaim, hlen, hv, hμ, and_self, ↓reduceIte]
    refine ⟨by rw [size_addSlice, hs], fun y hy ↦ ?_⟩
    rw [addSlice_getD, sliceAt,
      sliceVal_aligned _ _ _ (by rw [hlen]; exact blockOff_dvd _ _ _), size_eqTable, hlen]
    simp only [hs, hy, and_true, mul_ite, mul_zero]
  | ring layout target point f g =>
    obtain ⟨hlen, hv, hf, hg⟩ := hd
    simp only [addClaim, hlen, hv, hf, hg, and_self, ↓reduceIte]
    refine ⟨by rw [size_addSlice, hs], fun y hy ↦ ?_⟩
    rw [addSlice_getD, sliceAt, ringOffset,
      sliceVal_aligned _ _ _ (by rw [hlen]; exact blockOff_dvd _ _ _), Array.size_map,
      size_eqTable, hlen, getD_map_phi]
    simp only [hs, hy, and_true]
    split_ifs <;> simp [ringPhi_zero]
  | ood z value =>
    have hz : z.length = μ := hd
    simp only [addClaim, hz, ↓reduceIte]
    refine ⟨by rw [size_addSlice, hs], fun y hy ↦ ?_⟩
    rw [addSlice_getD, sliceAt, sliceVal_aligned _ _ _ (Nat.dvd_zero _), size_eqTable, hz]
    simp only [hs, hy, Nat.zero_le, Nat.zero_add, and_self, mul_ite, mul_zero]

/-- **The batched weight of sliced claims** is the sum of their scaled slices. -/
theorem basisNat_sliced (μ : Nat) (scales : List E) (descs : List ClaimDesc)
    (hd : ∀ d ∈ descs, Sliced μ d) (y : Nat) (hy : y < 2 ^ μ) :
    (basisNat μ scales descs).getD y 0 =
      ((List.zip scales descs).map fun sd ↦ sd.1 * sliceAt μ y sd.2).sum := by
  suffices key : ∀ (L : List (E × ClaimDesc)), (∀ sd ∈ L, Sliced μ sd.2) → ∀ acc : Array E,
      acc.size = 2 ^ μ →
      (L.foldl (fun acc sd ↦ addClaim μ acc sd.1 sd.2) acc).size = 2 ^ μ ∧
      (L.foldl (fun acc sd ↦ addClaim μ acc sd.1 sd.2) acc).getD y 0 =
        acc.getD y 0 + (L.map fun sd ↦ sd.1 * sliceAt μ y sd.2).sum by
    rw [basisNat, (key _ (fun sd hsd ↦ hd _ (List.of_mem_zip hsd).2) _ (by simp)).2,
      getD_replicate, zero_add]
  intro L
  induction L with
  | nil => intro _ acc hs; simp [hs]
  | cons sd L ih =>
    intro hL acc hs
    obtain ⟨h1, h2⟩ := addClaim_sliced μ acc sd.1 sd.2 (hL sd List.mem_cons_self) hs
    obtain ⟨h3, h4⟩ := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) _ h1
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2 y hy, List.map_cons, List.sum_cons, add_assoc]

/-! ## The opening's terms -/

theorem sum_zip_eq (ss : List E) (ds : List ClaimDesc) (F : E → ClaimDesc → E)
    (h : ss.length = ds.length) :
    ((List.zip ss ds).map fun sd ↦ F sd.1 sd.2).sum =
      ∑ c ∈ Finset.range ds.length, F (ss.getD c 0) (ds.getD c default) := by
  induction ds generalizing ss with
  | nil => simp
  | cons d ds ih =>
    cases ss with
    | nil => simp at h
    | cons s ss =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      rw [ih ss (by simpa using h), add_comm]

/-- **The opening's terms are the specification's weight table**: the column and out-of-domain
claims `rest` as point claims at their blocks with the scales after the first, the ring claim of
the map's challenges `ch` as its weight `s₀·Φ` at `q_keccak`'s block; at lane `l < 2^6` and offset
`x`, the weight is `basisTableA`'s entry `x·2^6 + l`. -/
theorem initialBasis_eq_basisTableA (stack : Array K) (μ : Nat) (h6 : 6 ≤ μ) (layout : Layout)
    (target : E) (point ch : List E) (hch : ch.length = 2 * ringMapWidth)
    (hring : Sliced μ (.ring layout target point (ch.take ringMapWidth) (ch.drop ringMapWidth)))
    (rest : List ClaimDesc) (hrest : ∀ d ∈ rest, Sliced μ d ∧ isRing d = false)
    (s0 : E) (ss : List E) (hss : ss.length = rest.length)
    (l x : Nat) (hl : l < 2 ^ 6) (hx : x < 2 ^ (μ - 6)) :
    (initialBasis stack μ (μ - 6) (rest.map (toPoint μ)) ss (ringOffset μ layout)
        [⟨(buildCoordinateWeights ch).map (s0 * ·), point⟩]).weight l x =
      (basisTableA μ (s0 :: ss) (.ring layout target point (ch.take ringMapWidth)
        (ch.drop ringMapWidth) :: rest)).getD (x * 2 ^ 6 + l) 0 := by
  obtain ⟨hplen, hpv, _, _⟩ := hring
  have hμ : μ - (μ - 6) = 6 := by omega
  have hidx : x * 2 ^ 6 + l < 2 ^ μ := by
    have := lt_stack (μ - 6) 6 x l hx hl
    rwa [Nat.sub_add_cancel h6] at this
  have hy : l * 2 ^ (μ - 6) + x < 2 ^ μ := by
    have := lt_stack 6 (μ - 6) l x hl hx
    rwa [Nat.add_sub_cancel' h6] at this
  -- the table side
  have htab : (basisTableA μ (s0 :: ss) (.ring layout target point (ch.take ringMapWidth)
      (ch.drop ringMapWidth) :: rest)).getD (x * 2 ^ 6 + l) 0 =
      (basisNat μ (s0 :: ss) (.ring layout target point (ch.take ringMapWidth)
        (ch.drop ringMapWidth) :: rest)).getD (l * 2 ^ (μ - 6) + x) 0 := by
    have hq : (x * 2 ^ 6 + l) / 2 ^ 6 = x := by omega
    have hr : (x * 2 ^ 6 + l) % 2 ^ 6 = l := by omega
    simp only [basisTableA, h6, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hidx,
      dite_true, Option.getD_some, hq, hr]
    rw [Nat.add_comm, Nat.mul_comm]
  rw [htab, basisNat_sliced μ _ _ (by
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨hplen, hpv, by simp [hch, ringMapWidth], by simp [hch, ringMapWidth]⟩
      · exact (hrest d hd).1) _ hy,
    List.zip_cons_cons, List.map_cons, List.sum_cons,
    sum_zip_eq ss rest (fun s d ↦ s * sliceAt μ (l * 2 ^ (μ - 6) + x) d) hss,
    initialBasis_weight stack μ (μ - 6) _ ss (ringOffset μ layout) _ (Nat.sub_le _ _)
      (by simp [hss]) ?_ ?_ ?_ l x (by rw [hμ]; exact hl) hx]
  · rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [List.length_singleton, Finset.sum_range_one, List.getD_cons_zero]
      simp only [sliceAt]
      apply apply_eq
      intro w hw
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, buildCoordinateWeights,
        Array.getElem?_ofFn, hw, dite_true, Option.map_some, Option.getD_some]
    · rw [List.length_map]
      apply Finset.sum_congr rfl
      intro c hc
      have hc' := Finset.mem_range.1 hc
      have hd : rest.getD c default ∈ rest := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
        exact List.getElem_mem hc'
      have hmap : (rest.map (toPoint μ)).getD c default = toPoint μ (rest.getD c default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hc'),
          Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hc', Option.getD_some]
      rw [hmap]
      have hnr := (hrest _ hd).2
      generalize rest.getD c default = d at hnr
      cases d <;> simp_all [isRing, toPoint, sliceAt]
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hs, hnr⟩ := hrest d hd
    cases d with
    | column layout' cc =>
      obtain ⟨hlen, hv, _⟩ := hs
      exact ⟨by simp only [toPoint]; omega, blockOff_lt _ _ _ hv⟩
    | ood z v =>
      have hz : z.length = μ := hs
      exact ⟨by simp only [toPoint]; omega, Nat.two_pow_pos _⟩
    | ring => simp [isRing] at hnr
  · intro w hw
    rw [List.mem_singleton.1 hw]
    simp only
    omega
  · exact blockOff_lt _ _ _ hpv

end ProverAsm.Model.Whir.StackOpen

end
