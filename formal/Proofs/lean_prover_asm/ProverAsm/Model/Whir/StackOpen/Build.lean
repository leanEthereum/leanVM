module

public import ProverAsm.Model.Whir.StackOpen.Table
public import ProverAsm.Model.Whir.StackOpen.Terms

/-!
# What `initial_basis`'s loops build

The claims' loop leaves each claim's `γ` and its lane weights `λ·L` at their places and every
claim in a pattern whose table is its low factors' (`ClaimsInv`, `claimsLoop`); the rings' loop
leaves each ring's tables and its lane factors (`RingsInv`, `ringsLoop`). A row of `A` holds the
claims' lane weights, then each ring's `Φ(basis_w·s(l))` (`aRow_getD`), and `A` its rows end to
end (`flatMap_range_getD`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Loops -/

/-- An invariant of a loop over a list with its indices. -/
theorem foldl_zipIdx_inv {α σ : Type} (full : List α) (P : Nat → σ → Prop)
    (step : σ → α × Nat → σ)
    (h : ∀ k (hk : k < full.length) st, P k st → P (k + 1) (step st (full[k], k)))
    (st : σ) (h0 : P 0 st) : P full.length (full.zipIdx.foldl step st) := by
  suffices key : ∀ m k st, full.length = k + m → P k st →
      P full.length (((full.drop k).zipIdx k).foldl step st) by
    simpa using key full.length 0 st (by omega) h0
  intro m
  induction m with
  | zero =>
    intro k st hm hP
    rw [List.drop_eq_nil_of_le (by omega), hm]
    simpa using hP
  | succ m ih =>
    intro k st hm hP
    rw [List.drop_eq_getElem_cons (by omega), List.zipIdx_cons, List.foldl_cons]
    exact ih (k + 1) _ (by omega) (h k (by omega) st hP)

/-- Writes at `o + w`, `w < n`, of `F w`. -/
theorem foldl_setIfInBounds_getD (o : Nat) (idx : Nat → Nat) (hidx : ∀ w, idx w = o + w)
    (F : Nat → E) (A : Array E) : ∀ n,
    ((List.range n).foldl (fun row w ↦ row.setIfInBounds (idx w) (F w)) A).size = A.size ∧
    ∀ p, ((List.range n).foldl (fun row w ↦ row.setIfInBounds (idx w) (F w)) A).getD p 0 =
      if o ≤ p ∧ p < o + n ∧ p < A.size then F (p - o) else A.getD p 0
  | 0 => ⟨rfl, fun p ↦ by
      simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
      split_ifs <;> first | rfl | omega⟩
  | n + 1 => by
    obtain ⟨hs, hg⟩ := foldl_setIfInBounds_getD o idx hidx F A n
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_setIfInBounds, hs, true_and]
    intro p
    rw [getD_setIfInBounds, hs, hg, hidx]
    by_cases hp : p = o + n
    · subst hp; simp
    · have : ¬ (o + n = p ∧ o + n < A.size) := fun h ↦ hp h.1.symm
      simp only [this, ↓reduceIte]
      split_ifs <;> first | rfl | omega

/-- Arrays of `m` entries end to end. -/
theorem flatMap_range_getD (m : Nat) (F : Nat → Array E) (hF : ∀ l, (F l).size = m) : ∀ n,
    ((Array.range n).flatMap F).size = n * m ∧
      ∀ l < n, ∀ t < m, ((Array.range n).flatMap F).getD (l * m + t) 0 = (F l).getD t 0
  | 0 => ⟨by rw [Array.eq_empty_of_size_eq_zero (Array.size_range (n := 0))]; simp, fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hs, hg⟩ := flatMap_range_getD m F hF n
    rw [Array.range_succ, show Array.range n ++ #[n] = (Array.range n).push n from rfl,
      Array.flatMap_push]
    refine ⟨by rw [Array.size_append, hs, hF, Nat.succ_mul], fun l hl t ht ↦ ?_⟩
    rw [getD_append, hs]
    by_cases hln : l < n
    · have hlt : l * m + t < n * m := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hln)
      simp only [hlt, ↓reduceIte, hg l hln t ht]
    · have : l = n := by omega
      subst this
      simp only [show ¬ l * m + t < l * m by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ## Splitting the factors -/

theorem length_pointFactors (point : List E) (offset bits : Nat) :
    (pointFactors point offset bits).length = bits := by simp [pointFactors]

theorem splitFactors_length (lowVars laneVars : Nat) (fs : List Factor) (h1 : lowVars ≤ laneVars)
    (h2 : laneVars ≤ fs.length) :
    (splitFactors lowVars laneVars fs).1.length = lowVars ∧
      (splitFactors lowVars laneVars fs).2.1.length = laneVars - lowVars ∧
      (splitFactors lowVars laneVars fs).2.2.length = fs.length - laneVars := by
  simp only [splitFactors, List.length_take, List.length_drop]
  omega

theorem splitFactors_append (lowVars laneVars : Nat) (fs : List Factor) :
    (splitFactors lowVars laneVars fs).1 ++ ((splitFactors lowVars laneVars fs).2.1 ++
      (splitFactors lowVars laneVars fs).2.2) = fs := by
  simp [splitFactors]

/-! ## The claims' loop -/

section Claims

variable (logN laneVars lowVars : Nat)

/-- A point claim's low, block and lane factors. -/
def claimSplit (pc : PointClaim) : List Factor × List Factor × List Factor :=
  splitFactors lowVars laneVars (pointFactors pc.lowPoint pc.offset logN)

/-- What the claims' loop has built after the first `k` claims of `full`. -/
structure ClaimsInv (full : List (PointClaim × E)) (k : Nat) (st : ClaimsState) : Prop where
  gamma_size : st.1.size = k * 2 ^ (laneVars - lowVars)
  gamma_getD : ∀ c < k, ∀ h < 2 ^ (laneVars - lowVars),
    st.1.getD (c * 2 ^ (laneVars - lowVars) + h) 0 =
      fprod (claimSplit logN laneVars lowVars (full.getD c default).1).2.1 h
  lanes_size : st.2.1.size = k * 2 ^ (logN - laneVars)
  lanes_getD : ∀ c < k, ∀ l < 2 ^ (logN - laneVars),
    st.2.1.getD (c * 2 ^ (logN - laneVars) + l) 0 =
      (full.getD c default).2 * fprod (claimSplit logN laneVars lowVars (full.getD c default).1).2.2 l
  pat_low : ∀ p ∈ st.2.2, p.low = table p.factors
  pat_claims : ∀ p ∈ st.2.2, ∀ c ∈ p.claims,
    c < k ∧ (claimSplit logN laneVars lowVars (full.getD c default).1).1 = p.factors
  covered : ∀ c < k, ∃ p ∈ st.2.2, c ∈ p.claims
  claims_perm : (st.2.2.flatMap Pattern.claims).Perm (List.range k)

theorem getD_mapIdx_lambda (a : Array E) (s : Nat) (lam : E) (i : Nat) :
    (a.mapIdx fun j l ↦ if s ≤ j then l * lam else l).getD i 0 =
      if s ≤ i then a.getD i 0 * lam else a.getD i 0 := by
  by_cases hi : i < a.size
  · simp [Array.getD_eq_getD_getElem?, hi]
  · rw [getD_of_size_le _ _ (by simpa using hi), getD_of_size_le _ _ (by omega)]
    split <;> simp

/-- Appending `k` to pattern `i`'s claims appends it to all the claims. -/
theorem perm_flatMap_mapIdx_append : ∀ (L : List Pattern) (i k : Nat), i < L.length →
    ((L.mapIdx fun j p ↦ if j = i then { p with claims := p.claims ++ [k] } else p).flatMap
      Pattern.claims).Perm (L.flatMap Pattern.claims ++ [k])
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | p :: L, 0, k, _ => by
    simp only [List.mapIdx_cons, ↓reduceIte, Nat.add_one_ne_zero, List.flatMap_cons,
      List.append_assoc]
    rw [show (L.mapIdx fun _ p ↦ p) = L from List.ext_getElem (by simp) (by simp)]
    exact List.Perm.append_left _ List.perm_append_comm
  | p :: L, i + 1, k, h => by
    simp only [List.mapIdx_cons, Nat.zero_ne_add_one, ↓reduceIte, List.flatMap_cons,
      List.append_assoc, Nat.add_right_cancel_iff]
    exact List.Perm.append_left _ (perm_flatMap_mapIdx_append L i k (by simpa using h))

theorem claimStep_inv (full : List (PointClaim × E)) (hlow : lowVars ≤ laneVars)
    (hlane : laneVars ≤ logN) (k : Nat) (hk : k < full.length) (st : ClaimsState)
    (hI : ClaimsInv logN laneVars lowVars full k st) :
    ClaimsInv logN laneVars lowVars full (k + 1) (claimStep logN laneVars lowVars st (full[k], k)) := by
  obtain ⟨gamma, lanes, patterns⟩ := st
  have hfk : full.getD k default = full[k] := by simp [List.getD_eq_getElem?_getD, hk]
  generalize full[k] = x at hfk ⊢
  obtain ⟨pc, lam⟩ := x
  obtain ⟨hlo, hmid, hln⟩ := splitFactors_length lowVars laneVars
    (pointFactors pc.lowPoint pc.offset logN) hlow (by simp [length_pointFactors]; omega)
  simp only [length_pointFactors] at hln
  have hG := extendTable_getD gamma (claimSplit logN laneVars lowVars pc).2.1
  have hL := extendTable_getD lanes (claimSplit logN laneVars lowVars pc).2.2
  simp only [claimSplit] at hG hL
  rw [hmid] at hG
  rw [hln] at hL
  have gs := hI.gamma_size
  have ls := hI.lanes_size
  simp only at gs ls
  simp only [claimStep, splitFactors] at hG hL ⊢
  simp only [splitFactors] at hlo hmid hln
  have hpos1 : 0 < 2 ^ (laneVars - lowVars) := Nat.two_pow_pos _
  have hpos2 : 0 < 2 ^ (logN - laneVars) := Nat.two_pow_pos _
  constructor
  · simp only [hG.1, gs, Nat.succ_mul]
  · intro c hc h hh
    by_cases hck : c < k
    · have hidx : c * 2 ^ (laneVars - lowVars) + h < gamma.size := by
        rw [gs]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hh _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hck)
      rw [hG.2.1 _ hidx, hI.gamma_getD c hck h hh]
    · have : c = k := by omega
      subst this
      rw [hfk, show c * 2 ^ (laneVars - lowVars) + h = gamma.size + h by rw [gs], hG.2.2 h hh]
      rfl
  · simp only [Array.size_mapIdx, hL.1, ls, Nat.succ_mul]
  · intro c hc l hl
    rw [getD_mapIdx_lambda]
    by_cases hck : c < k
    · have hidx : c * 2 ^ (logN - laneVars) + l < lanes.size := by
        rw [ls]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hck)
      rw [ite_eq_right (by omega), hL.2.1 _ hidx, hI.lanes_getD c hck l hl]
    · have : c = k := by omega
      subst this
      rw [hfk, show c * 2 ^ (logN - laneVars) + l = lanes.size + l by rw [ls],
        ite_eq_left (Nat.le_add_right _ _), hL.2.2 l hl, mul_comm]
      rfl
  all_goals dsimp only
  · split
    next i hfind =>
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hp
      have := hI.pat_low _ (List.getElem_mem hj)
      split <;> exact this
    next hfind =>
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hI.pat_low p hp
      · rw [List.mem_singleton.1 hp]
  · split
    next i hfind =>
      intro p hp c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hp
      obtain ⟨hi, hbeq, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte] at hc ⊢
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨h1, h2⟩ := hI.pat_claims _ (List.getElem_mem hj) c hc
          exact ⟨by omega, h2⟩
        · rw [List.mem_singleton.1 hc, hfk]
          exact ⟨by omega, by simpa [claimSplit, splitFactors] using (beq_iff_eq.1 hbeq).symm⟩
      · simp only [hji, ↓reduceIte] at hc ⊢
        obtain ⟨h1, h2⟩ := hI.pat_claims _ (List.getElem_mem hj) c hc
        exact ⟨by omega, h2⟩
    next hfind =>
      intro p hp c hc
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨h1, h2⟩ := hI.pat_claims p hp c hc
        exact ⟨by omega, h2⟩
      · obtain rfl := List.mem_singleton.1 hp
        rw [List.mem_singleton.1 hc, hfk]
        exact ⟨by omega, by simp [claimSplit, splitFactors]⟩
  · split
    next i hfind =>
      intro c hc
      obtain ⟨hi, hbeq, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
      by_cases hck : c < k
      · obtain ⟨p, hp, hcp⟩ := hI.covered c hck
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        refine ⟨_, List.mem_mapIdx.2 ⟨j, hj, rfl⟩, ?_⟩
        split
        · exact List.mem_append_left _ hcp
        · exact hcp
      · refine ⟨_, List.mem_mapIdx.2 ⟨_, hi, rfl⟩, ?_⟩
        simp only [↓reduceIte]
        exact List.mem_append_right _ (by simp; omega)
    next hfind =>
      intro c hc
      by_cases hck : c < k
      · obtain ⟨p, hp, hcp⟩ := hI.covered c hck
        exact ⟨p, List.mem_append_left _ hp, hcp⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp; omega⟩
  · rw [List.range_succ]
    split
    next i hfind =>
      obtain ⟨hi, _, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
      exact (perm_flatMap_mapIdx_append patterns i k hi).trans
        (List.Perm.append_right _ hI.claims_perm)
    next hfind =>
      rw [List.flatMap_append]
      exact List.Perm.append hI.claims_perm (by simp)

/-- **The claims' loop**: every claim's `γ`, lane weights and pattern. -/
theorem claimsLoop (full : List (PointClaim × E)) (hlow : lowVars ≤ laneVars)
    (hlane : laneVars ≤ logN) :
    ClaimsInv logN laneVars lowVars full full.length
      (full.zipIdx.foldl (claimStep logN laneVars lowVars) (#[], #[], [])) :=
  foldl_zipIdx_inv full (ClaimsInv logN laneVars lowVars full) _
    (fun k hk st hI ↦ claimStep_inv logN laneVars lowVars full hlow hlane k hk st hI) _
    { gamma_size := by simp
      gamma_getD := fun c hc ↦ absurd hc (Nat.not_lt_zero _)
      lanes_size := by simp
      lanes_getD := fun c hc ↦ absurd hc (Nat.not_lt_zero _)
      pat_low := fun p hp ↦ absurd hp List.not_mem_nil
      pat_claims := fun p hp ↦ absurd hp List.not_mem_nil
      covered := fun c hc ↦ absurd hc (Nat.not_lt_zero _)
      claims_perm := by simp }

end Claims

/-! ## The rings' loop -/

section Rings

variable (logN laneVars lowVars : Nat)

/-- The `Ring` the rings' loop builds for ring weight `w`, the `i`-th. -/
def ringOf (nC offset : Nat) (w : RingWeight) (i : Nat) : Ring :=
  let (low, mid, _) := splitFactors lowVars laneVars (pointFactors w.point offset logN)
  { fold := table low, eHi := table mid, point := w.point, xOffset := offset % 2 ^ laneVars,
    first := nC + degreeE * i }

/-- What the rings' loop has built after the first `k` ring weights of `full`, from the claims'
lane weights `lanes0`. -/
structure RingsInv (nC offset : Nat) (lanes0 : Array E) (full : List RingWeight) (k : Nat)
    (st : List Ring × Array E) : Prop where
  rings_eq : st.1 = (List.range k).map fun i ↦
    ringOf logN laneVars lowVars nC offset (full.getD i default) i
  lanes_size : st.2.size = (nC + k) * 2 ^ (logN - laneVars)
  lanes_old : ∀ p < nC * 2 ^ (logN - laneVars), st.2.getD p 0 = lanes0.getD p 0
  lanes_getD : ∀ i < k, ∀ l < 2 ^ (logN - laneVars),
    st.2.getD ((nC + i) * 2 ^ (logN - laneVars) + l) 0 =
      fprod (splitFactors lowVars laneVars (pointFactors (full.getD i default).point offset logN)).2.2 l

theorem ringStep_inv (nC offset : Nat) (lanes0 : Array E) (full : List RingWeight)
    (hlow : lowVars ≤ laneVars) (hlane : laneVars ≤ logN) (k : Nat) (hk : k < full.length)
    (st : List Ring × Array E) (hI : RingsInv logN laneVars lowVars nC offset lanes0 full k st) :
    RingsInv logN laneVars lowVars nC offset lanes0 full (k + 1)
      (ringStep logN laneVars lowVars nC offset st (full[k], k)) := by
  obtain ⟨rings, lanes⟩ := st
  have hfk : full.getD k default = full[k] := by simp [List.getD_eq_getElem?_getD, hk]
  generalize full[k] = x at hfk ⊢
  obtain ⟨_, _, hln⟩ := splitFactors_length lowVars laneVars
    (pointFactors x.point offset logN) hlow (by simp [length_pointFactors]; omega)
  simp only [length_pointFactors] at hln
  have hL := extendTable_getD lanes
    (splitFactors lowVars laneVars (pointFactors x.point offset logN)).2.2
  rw [hln] at hL
  have ls := hI.lanes_size
  simp only at ls
  have hpos : 0 < 2 ^ (logN - laneVars) := Nat.two_pow_pos _
  simp only [splitFactors] at hL
  constructor
  · have hr := hI.rings_eq
    simp only at hr
    simp only [ringStep, splitFactors, hr, List.range_succ, List.map_append,
      List.map_singleton, hfk, ringOf]
  · simp only [ringStep, splitFactors, hL.1, ls]; rw [Nat.add_succ, Nat.succ_mul]
  · intro p hp
    simp only [ringStep, splitFactors]
    rw [hL.2.1 p (by rw [ls]; exact Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_right _ (by omega))),
      hI.lanes_old p hp]
  · intro i hi l hl
    simp only [ringStep, splitFactors]
    by_cases hik : i < k
    · have hidx : (nC + i) * 2 ^ (logN - laneVars) + l < lanes.size := by
        rw [ls]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))
      rw [hL.2.1 _ hidx]
      exact hI.lanes_getD i hik l hl
    · have : i = k := by omega
      subst this
      rw [show (nC + i) * 2 ^ (logN - laneVars) + l = lanes.size + l by rw [ls], hL.2.2 l hl, hfk]

/-- **The rings' loop**: every ring's tables and lane factors. -/
theorem ringsLoop (nC offset : Nat) (lanes0 : Array E) (full : List RingWeight)
    (hlow : lowVars ≤ laneVars) (hlane : laneVars ≤ logN)
    (h0 : lanes0.size = nC * 2 ^ (logN - laneVars)) :
    RingsInv logN laneVars lowVars nC offset lanes0 full full.length
      (full.zipIdx.foldl (ringStep logN laneVars lowVars nC offset) ([], lanes0)) :=
  foldl_zipIdx_inv full (RingsInv logN laneVars lowVars nC offset lanes0 full) _
    (fun k hk st hI ↦ ringStep_inv logN laneVars lowVars nC offset lanes0 full hlow hlane k hk st hI) _
    { rings_eq := by simp
      lanes_size := by simpa using h0
      lanes_old := fun _ _ ↦ rfl
      lanes_getD := fun c hc ↦ absurd hc (Nat.not_lt_zero _) }

end Rings

end ProverAsm.Model.Whir.StackOpen

end
