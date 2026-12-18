module

public import LeanVM.Pcs.Zk.Step.M2Defs
public import LeanVM.Pcs.Zk.Step.MerkleDefs
public import LeanVM.Pcs.Zk.Alg.Layout
public import LeanVM.Pcs.Zk.Coupling
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# Two rows of tables with uniform masks are equal rarely

`plantedCollide_le`: on a shape of the layout, two leaves among those the commitments plant are
equal with probability at most `m2Error` over the masks.

* **A shifted event is rare** (`M2.prEvent_shift_le`): if a family of maps indexed by `T` keeps a
  law, and at most one of them sends a given value into an event, the event has probability at
  most `1 / |T|`.
* **The shifts** (`M2.bump`): the half `h = 0` of every lane is masks, so adding `c u` to one of
  its cells in each lane `u` adds `c u` times a basis polynomial to the lane
  (`M2.laneAt_table_bump`). The first basis polynomial is `1` and the second is injective on the
  points, so two leaves, of one table at two positions or of two tables, are equal for at most
  one `c` (`M2.collide_pair_le`).
* **The union bound** over the pairs of leaves (`plantedCollide_le`).
-/

@[expose] public section

namespace LeanPcs.Zk.M2

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile LeanPcs.ZkAlg
open LeanVM.Prover (stackWordFast)
open OracleComp
open scoped ENNReal

/-! ## A shifted event is rare -/

/-- **A shifted event is rare.** If each map of a family indexed by `T` keeps a law, and at most
one of them sends a given value into an event, the event has probability at most `1 / |T|`. -/
theorem prEvent_shift_le {α T : Type} [Fintype T] (law : ProbComp α) (f : T → α → α)
    (hf : ∀ t, f t <$> law =ᵈ law) (bad : α → Prop)
    (huniq : ∀ a t t', bad (f t a) → bad (f t' a) → t = t') :
    Fintype.card T * Pr{let a ← law}[bad a] ≤ 1 := by
  classical
  have hterm : ∀ t, Pr{let a ← law}[bad a] =
      ∑' a, if bad (f t a) then Pr{let y ← law}[y = a] else 0 := fun t ↦ by
    rw [← (hf t).prEvent_eq bad, prEvent_map, prEvent_eq_tsum_ite]
  have hsum : ∀ a, (∑ t : T, if bad (f t a) then Pr{let y ← law}[y = a] else 0) ≤
      Pr{let y ← law}[y = a] := fun a ↦ by
    by_cases h : ∃ t₀, bad (f t₀ a)
    · obtain ⟨t₀, ht₀⟩ := h
      rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ by
        have : ¬ bad (f t a) := fun hb ↦ hne (huniq a t t₀ hb ht₀)
        simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ht₀]
    · rw [Finset.sum_eq_zero fun t _ ↦ by
        have : ¬ bad (f t a) := fun hb ↦ h ⟨t, hb⟩
        simp [this]]
      exact zero_le
  calc (Fintype.card T : ℝ≥0∞) * Pr{let a ← law}[bad a]
      = ∑ _t : T, Pr{let a ← law}[bad a] := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ t : T, ∑' a, if bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ∑' a, ∑ t : T, if bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' a, Pr{let y ← law}[y = a] := tsum_le_tsum hsum
    _ ≤ 1 := tsum_prEvent_le_one law

/-- Two shifts by `c` and `c'` times distinct values that both make two words equal are one. -/
theorem shift_unique {a b p p' c c' : K} (hp : p ≠ p') (h : a + c * p = b + c * p')
    (h' : a + c' * p = b + c' * p') : c = c' := by
  have h0 : (c - c') * (p - p') = 0 := by linear_combination h - h'
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd (sub_eq_zero.1 h1) hp

variable {e : ℕ}

/-! ## The shifts -/

/-- The cells of a sum of tables. -/
theorem cell_addWords (a b : Vector K (2 ^ (e + 5 + 2))) (x : Fin e → Bool) (h : Bool)
    (u : Fin 6 → Bool) : cell (addWords a b) x h u = cell a x h u + cell b x h u :=
  addWords_getElem a b _ _

/-- **Masks with the word `c u` at the cell `x₀` of the half `h = 0` of each lane `u`**, and zero
at the other cells outside the data. -/
noncomputable def bump (x₀ : Fin e → Bool) (c : (Fin 6 → Bool) → K) : Vector K (2 ^ (e + 5 + 2)) :=
  (exists_masks fun x h u ↦ if x = x₀ ∧ h = false then c u else 0).choose

/-- The cells of `bump` outside the data. -/
theorem cell_bump (x₀ : Fin e → Bool) (c : (Fin 6 → Bool) → K) (x : Fin e → Bool) (h : Bool)
    (u : Fin 6 → Bool) (hc : ¬ (h = true ∧ u 0 = false)) :
    cell (bump x₀ c) x h u = if x = x₀ ∧ h = false then c u else 0 :=
  (exists_masks fun x h u ↦ if x = x₀ ∧ h = false then c u else 0).choose_spec.2 x h u hc

/-- **The cells of the table of data and shifted masks.** -/
theorem cell_table_bump (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2)))
    (x₀ : Fin e → Bool) (c : (Fin 6 → Bool) → K) (x : Fin e → Bool) (h : Bool)
    (u : Fin 6 → Bool) :
    cell (table δ (addWords ρ (bump x₀ c))) x h u =
      cell (table δ ρ) x h u + if x = x₀ ∧ h = false then c u else 0 := by
  rw [cell_table, cell_table]
  by_cases hd : h = true ∧ u 0 = false
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    rw [cell_addWords, cell_bump x₀ c x h u hd]

/-- **A lane of the table of data and shifted masks**: the lane, and `c u` times the basis
polynomial of the cell. -/
theorem laneAt_table_bump (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2)))
    (x₀ : Fin e → Bool) (c : (Fin 6 → Bool) → K) (u : Fin 6 → Bool) (y : K) :
    laneAt (table δ (addWords ρ (bump x₀ c))) u y =
      laneAt (table δ ρ) u y + c u * prodW (fun b ↦ hatW e b y) 1 x₀ := by
  have h0 : (fun x ↦ cell (table δ (addWords ρ (bump x₀ c))) x false u) =
      (fun x ↦ cell (table δ ρ) x false u) + fun x ↦ if x = x₀ then c u else 0 := by
    funext x
    simp [cell_table_bump]
  have h1 : (fun x ↦ cell (table δ (addWords ρ (bump x₀ c))) x true u) =
      fun x ↦ cell (table δ ρ) x true u := by
    funext x
    simp [cell_table_bump]
  have hs : ZkAlg.novel (fun b ↦ hatW e b y) (fun x ↦ if x = x₀ then c u else 0) =
      c u * prodW (fun b ↦ hatW e b y) 1 x₀ := by
    simp [ZkAlg.novel]
  simp only [laneAt, laneEval, h0, h1, novel_add, hs]
  ring

/-- The basis polynomial of the first cell is `1`. -/
theorem prodW_first (y : K) : prodW (fun b ↦ hatW e b y) 1 (fun _ ↦ false) = 1 := by
  simp [prodW]

/-- The second cell of a lane. -/
def second (e : ℕ) : Fin e → Bool := fun b ↦ decide (b.val = 0)

/-- The basis polynomial of the second cell is `Ŵ_0`. -/
theorem prodW_second (he : 0 < e) (y : K) :
    prodW (fun b ↦ hatW e b y) 1 (second e) = normVanishingAt 0 y := by
  unfold prodW second
  rw [Finset.prod_eq_single ⟨0, he⟩]
  · simp [hatW]
  · intro b _ hb
    have : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Ŵ_0` is injective. -/
theorem normVanishingAt_zero_injective : Function.Injective (normVanishingAt 0) := by
  intro y y' h
  unfold normVanishingAt at h
  have h' := mul_right_cancel₀
    (inv_ne_zero (vanishingAt_basisVec_ne_zero (i := 0) (by norm_num))) h
  simpa [vanishingAt] using h'

/-! ## The rows -/

/-- **Rows with the same bytes have the same lanes.** -/
theorem laneAt_eq_of_bytes_eq (he : e + 7 ≤ 64) (R : ℕ) (t t' : Vector K (2 ^ (e + 7)))
    {π π' : ℕ} (hπ : π < 2 ^ (e + 1 + R)) (hπ' : π' < 2 ^ (e + 1 + R))
    (h : (stackWordFast (e + 7) R t.toArray π).flatMap K.toBytes =
      (stackWordFast (e + 7) R t'.toArray π').flatMap K.toBytes) (u : Fin 6 → Bool) :
    laneAt t u (K.ofBits π) = laneAt t' u (K.ofBits π') := by
  rw [stackWordFast_eq_laneAt he, stackWordFast_eq_laneAt he] at h
  simp only [hπ, hπ', ↓reduceIte] at h
  have h' := List.reverse_injective (Rom.flatMap_kBytes_inj (by simp) h)
  have hs : bitsToNat u < 64 := bitsToNat_lt u
  have hu := List.map_inj_left.1 h' (bitsToNat u) (List.mem_range.2 hs)
  simpa [testBit_bitsToNat] using hu

/-- The bytes of the row of the table of data and masks at a position. -/
def leafAt (R : ℕ) (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2))) (π : ℕ) :
    Bytes :=
  (stackWordFast (e + 5 + 2) R (table δ ρ).toArray π).flatMap K.toBytes

/-- **The leaf `π` of the masks `i` and the leaf `π'` of the masks `i'` are equal.** -/
def Collide (R : ℕ) (δ : Vector K (2 ^ (e + 5))) (i π i' π' : ℕ)
    (masks : List (Vector K (2 ^ (e + 5 + 2)))) : Prop :=
  ∃ ρ ρ', masks[i]? = some ρ ∧ masks[i']? = some ρ' ∧ leafAt R δ ρ π = leafAt R δ ρ' π'

/-- A collision of masks of which one table is replaced. -/
theorem collide_modify (R : ℕ) (δ : Vector K (2 ^ (e + 5))) (i π i' π' j : ℕ)
    (g : Vector K (2 ^ (e + 5 + 2)) → Vector K (2 ^ (e + 5 + 2)))
    (masks : List (Vector K (2 ^ (e + 5 + 2)))) :
    Collide R δ i π i' π' (masks.modify j g) ↔ ∃ ρ ρ', masks[i]? = some ρ ∧ masks[i']? = some ρ' ∧
      leafAt R δ (if j = i then g ρ else ρ) π = leafAt R δ (if j = i' then g ρ' else ρ') π' := by
  unfold Collide
  simp only [List.getElem?_modify]
  cases masks[i]? <;> cases masks[i']? <;> simp

/-- **Two leaves are equal rarely**: at two positions of one table, or of two tables, with
probability at most one over the number of ways to give a word to each of the `64` lanes. -/
theorem collide_pair_le (he : e + 7 ≤ 64) (he0 : 0 < e) {R : ℕ} (hR : e + 1 + R ≤ 64)
    (δ : Vector K (2 ^ (e + 5))) {i π i' π' : ℕ} (hπ : π < 2 ^ (e + 1 + R))
    (hπ' : π' < 2 ^ (e + 1 + R)) (hne : (i, π) ≠ (i', π')) :
    Pr{let masks ← masksLaw (e + 5 + 2)}[Collide R δ i π i' π' masks] ≤
      ((Fintype.card ((Fin 6 → Bool) → K) : ℝ≥0∞))⁻¹ := by
  have hbij : ∀ (x₀ : Fin e → Bool) (c : (Fin 6 → Bool) → K),
      Function.Bijective fun ρ : Vector K (2 ^ (e + 5 + 2)) ↦ addWords ρ (bump x₀ c) :=
    fun x₀ c ↦ Function.Involutive.bijective fun ρ ↦ addWords_cancel_right ρ _
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  by_cases hi : i = i'
  · subst hi
    have hππ : π ≠ π' := fun h ↦ hne (by rw [h])
    have hy : K.ofBits π ≠ K.ofBits π' := fun h ↦ hππ (K.ofBits_injOn
      (lt_of_lt_of_le hπ (Nat.pow_le_pow_right (by norm_num) hR))
      (lt_of_lt_of_le hπ' (Nat.pow_le_pow_right (by norm_num) hR)) h)
    refine prEvent_shift_le _
      (fun c masks ↦ masks.modify i fun ρ ↦ addWords ρ (bump (second e) c))
      (fun c ↦ masksLaw_modify_evalDistEq i (hbij _ c)) _ fun masks c c' hc hc' ↦ ?_
    rw [collide_modify] at hc hc'
    obtain ⟨ρ, ρ', h1, h2, h⟩ := hc
    obtain ⟨ρ₂, ρ₂', h3, h4, h'⟩ := hc'
    rw [h1] at h2 h3 h4
    cases h2
    cases h3
    cases h4
    simp only [↓reduceIte] at h h'
    funext u
    have hl := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h u
    have hl' := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h' u
    rw [laneAt_table_bump, laneAt_table_bump, prodW_second he0, prodW_second he0] at hl hl'
    exact shift_unique (fun hp ↦ hy (normVanishingAt_zero_injective hp)) hl hl'
  · refine prEvent_shift_le _
      (fun c masks ↦ masks.modify i' fun ρ ↦ addWords ρ (bump (fun _ ↦ false) c))
      (fun c ↦ masksLaw_modify_evalDistEq i' (hbij _ c)) _ fun masks c c' hc hc' ↦ ?_
    rw [collide_modify] at hc hc'
    obtain ⟨ρ, ρ', h1, h2, h⟩ := hc
    obtain ⟨ρ₂, ρ₂', h3, h4, h'⟩ := hc'
    rw [h1] at h3
    rw [h2] at h4
    cases h3
    cases h4
    simp only [Ne.symm hi, ↓reduceIte] at h h'
    funext u
    have hl := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h u
    have hl' := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h' u
    rw [laneAt_table_bump, prodW_first] at hl hl'
    rw [← add_zero (laneAt (table δ ρ) u (K.ofBits π)), ← mul_zero (c u)] at hl
    rw [← add_zero (laneAt (table δ ρ) u (K.ofBits π)), ← mul_zero (c' u)] at hl'
    exact shift_unique zero_ne_one hl hl'

/-! ## The pairs of leaves -/

/-- The pairs of leaves of `k` trees of `N` leaves, each a tree and a position. -/
def pairs (k N : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range k ×ˢ List.range N) ×ˢ (List.range k ×ˢ List.range N)

/-- The planted leaves are the leaves at the positions. -/
theorem plantedLeaves_eq (R : ℕ) (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2))) :
    plantedLeaves (e + 5) R δ ρ = (List.range (2 ^ (e + 5 - 4 + R))).map (leafAt R δ ρ) :=
  rfl

/-- **Two equal planted leaves are a pair of distinct leaves that are equal.** -/
theorem exists_collide (R : ℕ) (δ : Vector K (2 ^ (e + 5)))
    (masks : List (Vector K (2 ^ (e + 5 + 2)))) (h : PlantedCollide (e + 5) R δ masks) :
    ∃ g ∈ pairs masks.length (2 ^ (e + 5 - 4 + R)),
      g.1 ≠ g.2 ∧ Collide R δ g.1.1 g.1.2 g.2.1 g.2.2 masks := by
  unfold PlantedCollide at h
  rw [List.nodup_flatMap] at h
  by_cases hA : ∀ ρ ∈ masks, (plantedLeaves (e + 5) R δ ρ).Nodup
  · have hB : ¬ _ := fun hB ↦ h ⟨hA, hB⟩
    rw [List.pairwise_iff_getElem] at hB
    push Not at hB
    obtain ⟨i, j, hi, hj, hij, hd⟩ := hB
    obtain ⟨a, ha, ha'⟩ : ∃ a, a ∈ plantedLeaves (e + 5) R δ masks[i] ∧
        a ∈ plantedLeaves (e + 5) R δ masks[j] := by
      by_contra hc
      push Not at hc
      exact hd fun a ha ha' ↦ hc a ha ha'
    rw [plantedLeaves_eq, List.mem_map] at ha ha'
    obtain ⟨π, hπ, rfl⟩ := ha
    obtain ⟨π', hπ', hh⟩ := ha'
    refine ⟨((i, π), (j, π')), ?_, fun heq ↦ ?_, masks[i], masks[j], List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, hh.symm⟩
    · simp only [pairs, List.mem_product, List.mem_range]
      exact ⟨⟨hi, List.mem_range.1 hπ⟩, hj, List.mem_range.1 hπ'⟩
    · have := congrArg (fun q : ℕ × ℕ ↦ q.1) heq
      simp only at this
      omega
  · push Not at hA
    obtain ⟨ρ, hρ, hnd⟩ := hA
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    obtain ⟨π, hπ, π', hπ', hh, hne⟩ : ∃ π ∈ List.range (2 ^ (e + 5 - 4 + R)),
        ∃ π' ∈ List.range (2 ^ (e + 5 - 4 + R)),
          leafAt R δ masks[i] π = leafAt R δ masks[i] π' ∧ π ≠ π' := by
      by_contra hc
      push Not at hc
      exact hnd (List.Nodup.map_on hc List.nodup_range)
    refine ⟨((i, π), (i, π')), ?_, fun heq ↦ ?_, masks[i], masks[i], List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi, hh⟩
    · simp only [pairs, List.mem_product, List.mem_range]
      exact ⟨⟨hi, List.mem_range.1 hπ⟩, hi, List.mem_range.1 hπ'⟩
    · exact hne (congrArg (fun q : ℕ × ℕ ↦ q.2) heq)

end LeanPcs.Zk.M2

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol
open OracleComp
open scoped ENNReal

/-- **Two planted leaves are equal rarely.** -/
theorem plantedCollide_le {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    Pr{let masks ← masksLaw (n + 2)}[PlantedCollide n logInvRate data masks] ≤
      ENNReal.ofReal m2Error := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hv
  dsimp only at h1 h2 h3 h4
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by omega⟩
  have hN : e + 5 - 4 + logInvRate = e + 1 + logInvRate := by omega
  refine (prEvent_mono_of_support _ _ (fun masks ↦
    ∃ g ∈ M2.pairs zkAttempts (2 ^ (e + 5 - 4 + logInvRate)),
      g.1 ≠ g.2 ∧ M2.Collide logInvRate data g.1.1 g.1.2 g.2.1 g.2.2 masks)
    fun masks hm hc ↦ ?_).trans ?_
  · have := M2.exists_collide logInvRate data masks hc
    rwa [length_of_mem_support_masksLaw hm] at this
  refine (Common.Interactive.prEvent_exists_mem_list_le _ _ _
    (ε := ((Fintype.card ((Fin 6 → Bool) → K) : ℝ≥0∞))⁻¹) fun g hg ↦ ?_).trans ?_
  · by_cases hne : g.1 = g.2
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun masks h ↦ h.1 hne) zero_le
    · obtain ⟨⟨i, π⟩, ⟨i', π'⟩⟩ := g
      simp only [M2.pairs, List.mem_product, List.mem_range, hN] at hg
      exact (prEvent_mono _ _ _ fun masks h ↦ h.2).trans
        (M2.collide_pair_le (by omega) (by omega) (by omega) data hg.1.2 hg.2.2 hne)
  · have hcard : Fintype.card ((Fin 6 → Bool) → K) = 2 ^ (64 * 2 ^ 6) := by
      rw [Fintype.card_fun, K.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_mul]
    have hlen : (M2.pairs zkAttempts (2 ^ (e + 5 - 4 + logInvRate))).length * 2 ^ 200 ≤
        Fintype.card ((Fin 6 → Bool) → K) := by
      have hp : 2 ^ (e + 5 - 4 + logInvRate) ≤ 2 ^ 30 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hcard]
      simp only [M2.pairs, List.length_product, List.length_range, zkAttempts]
      calc 2 * 2 ^ (e + 5 - 4 + logInvRate) * (2 * 2 ^ (e + 5 - 4 + logInvRate)) * 2 ^ 200
          ≤ 2 * 2 ^ 30 * (2 * 2 ^ 30) * 2 ^ 200 := by gcongr
        _ = 2 ^ (30 + 1 + (30 + 1) + 200) := by rw [← pow_succ', ← pow_add, ← pow_add]
        _ ≤ 2 ^ (64 * 2 ^ 6) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hm : ENNReal.ofReal m2Error = ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
      unfold m2Error
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hm, ENNReal.le_inv_iff_mul_le]
    calc ((M2.pairs zkAttempts (2 ^ (e + 5 - 4 + logInvRate))).length : ℝ≥0∞) *
          (Fintype.card ((Fin 6 → Bool) → K) : ℝ≥0∞)⁻¹ * 2 ^ 200
        = (((M2.pairs zkAttempts (2 ^ (e + 5 - 4 + logInvRate))).length * 2 ^ 200 : ℕ) : ℝ≥0∞) *
            (Fintype.card ((Fin 6 → Bool) → K) : ℝ≥0∞)⁻¹ := by
          push_cast
          ring
      _ ≤ (Fintype.card ((Fin 6 → Bool) → K) : ℝ≥0∞) *
            (Fintype.card ((Fin 6 → Bool) → K) : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)

end LeanPcs.Zk

end
