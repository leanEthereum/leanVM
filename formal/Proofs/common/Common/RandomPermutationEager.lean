module

public import Common.Sponge

@[expose] public section

/-!
# A lazily sampled permutation is a uniform permutation fixed from the start

The random-permutation model samples `π` lazily (`lazyRandomPermutation`): the state is the list
of edges `(x, π x)` fixed so far, and a fresh point gets a uniform answer among the points not yet
used. Here the same game is run against a permutation `σ` fixed from the start
(`fixedPermutationOracles σ`: coins forwarded, `π x = σ x`, `π⁻¹ y = σ⁻¹ y`), and the two runs are
compared.

From a list of edges `E` that some permutation extends, the lazy run gives every event of the
output the average, over the permutations that extend `E` (`edgeExtensions E`), of its probability
in the run against the fixed permutation (`prEvent_run_lazyPermutationWithCoins_eq_avg`). From the
empty list this is the average over all permutations (`prEvent_runWithRandomPermutation_eq_avg`).
So two games that agree against every fixed permutation agree against the lazily sampled one
(`prEvent_runWithRandomPermutation_congr`, `runWithRandomPermutation_evalDistEq`).

The proof is an induction on the game. At a fresh forward query `π x`, the permutations that
extend `E` split by their value `y` at `x` into the permutations that extend `(x, y) :: E`, one
part for each `y` outside the range of `E`, and these parts have one size: composing with the
transposition of `y` and `y'` maps one into another (`card_edgeExtensions_filter_apply_le`). So
the average over `edgeExtensions E` is the average over `y` of the averages over the parts
(`sum_div_card_eq_sum_fiber`), and the lazy run draws `y` uniformly outside the range of `E`
(`prEvent_uniformAvoiding_bind`). A fresh inverse query is the same on the other side.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

/-! ## An average over parts of one size -/

/-- **An average over parts of one size.** A finite set `A` is split by a map `h` into the parts
`{a ∈ A | h a = y}`, `y` in `F`. If these parts have one size, the average of `f` over `A` is the
average, over `y` in `F`, of the averages of `f` over the parts. -/
theorem sum_div_card_eq_sum_fiber {T U : Type} [DecidableEq U] (A : Finset T) (F : Finset U)
    (h : T → U) (hmem : ∀ a ∈ A, h a ∈ F)
    (hcard : ∀ y ∈ F, ∀ y' ∈ F, (A.filter fun a ↦ h a = y).card ≤ (A.filter fun a ↦ h a = y').card)
    (f : T → ℝ≥0∞) :
    (∑ a ∈ A, f a) / (A.card : ℝ≥0∞) =
      ∑ y ∈ F, (F.card : ℝ≥0∞)⁻¹ *
        ((∑ a ∈ A.filter fun a ↦ h a = y, f a) / ((A.filter fun a ↦ h a = y).card : ℝ≥0∞)) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [Finset.eq_empty_of_forall_notMem fun a ha ↦ Finset.notMem_empty _ (hmem a ha)]
    simp
  · have hc : ∀ y ∈ F, (A.filter fun a ↦ h a = y).card = (A.filter fun a ↦ h a = y₀).card :=
      fun y hy ↦ le_antisymm (hcard y hy y₀ hy₀) (hcard y₀ hy₀ y hy)
    have hA : A.card = F.card * (A.filter fun a ↦ h a = y₀).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmem, Finset.sum_congr rfl hc, Finset.sum_const,
        smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to hmem f, hA, Nat.cast_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hc y hy, ENNReal.div_eq_inv_mul, mul_assoc]

/-- **An average after a common first draw.** If, after each outcome `u` of a first draw, an event
of `L u` has the average over `a` in `A` of the probabilities of an event of `R a u`, then the
event after the draw has the average over `A` of the probabilities after the draw. -/
theorem prEvent_bind_eq_sum_div {T γ β β' : Type} [Fintype γ] (mx : ProbComp γ) (A : Finset T)
    (N : ℝ≥0∞) (L : γ → ProbComp β) (R : T → γ → ProbComp β') (p : β → Prop) (q : β' → Prop)
    (h : ∀ u, Pr{let z ← L u}[p z] = (∑ a ∈ A, Pr{let z ← R a u}[q z]) / N) :
    Pr{let z ← (mx >>= L)}[p z] = (∑ a ∈ A, Pr{let z ← (mx >>= R a)}[q z]) / N := by
  simp only [prEvent_bind_eq_sum_fintype, h, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
    ← mul_assoc]
  exact Finset.sum_comm

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ## The permutations that extend a list of edges -/

/-- The permutations that extend the edges `E`: every `σ` with `σ a = b` for each edge `(a, b)` of
`E`. -/
def edgeExtensions (E : PermutationEdges S) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun σ ↦ ∀ e ∈ E, σ e.1 = e.2

/-- A permutation extends `E` when it sends the first point of each edge to the second. -/
theorem mem_edgeExtensions {E : PermutationEdges S} {σ : Equiv.Perm S} :
    σ ∈ edgeExtensions E ↔ ∀ e ∈ E, σ e.1 = e.2 := by
  simp [edgeExtensions]

/-- Every permutation extends the empty list. -/
theorem edgeExtensions_nil : edgeExtensions ([] : PermutationEdges S) = Finset.univ := by
  simp [edgeExtensions]

/-- The permutations that extend `(x, y) :: E` are those that extend `E` and send `x` to `y`. -/
theorem edgeExtensions_cons (x y : S) (E : PermutationEdges S) :
    edgeExtensions ((x, y) :: E) = (edgeExtensions E).filter fun σ ↦ σ x = y := by
  ext σ
  simp [mem_edgeExtensions, and_comm]

/-- The permutations that extend `(x, y) :: E` are those that extend `E` and whose inverse sends
`y` to `x`. -/
theorem edgeExtensions_cons_symm (x y : S) (E : PermutationEdges S) :
    edgeExtensions ((x, y) :: E) = (edgeExtensions E).filter fun σ ↦ σ.symm y = x := by
  rw [edgeExtensions_cons]
  exact Finset.filter_congr fun σ _ ↦ ⟨fun h ↦ h ▸ σ.symm_apply_apply x,
    fun h ↦ h ▸ σ.apply_symm_apply y⟩

/-- A permutation that extends `E` sends a point outside the domain of `E` outside its range. -/
theorem apply_notMem_of_mem_edgeExtensions {E : PermutationEdges S} {σ : Equiv.Perm S}
    (hσ : σ ∈ edgeExtensions E) {x : S} (hx : x ∉ E.map Prod.fst) : σ x ∉ E.map Prod.snd := by
  intro h
  obtain ⟨e, he, hy⟩ := List.mem_map.mp h
  exact hx (List.mem_map.mpr ⟨e, he, σ.injective ((mem_edgeExtensions.mp hσ e he).trans hy)⟩)

/-- The inverse of a permutation that extends `E` sends a point outside the range of `E` outside
its domain. -/
theorem symm_apply_notMem_of_mem_edgeExtensions {E : PermutationEdges S} {σ : Equiv.Perm S}
    (hσ : σ ∈ edgeExtensions E) {y : S} (hy : y ∉ E.map Prod.snd) :
    σ.symm y ∉ E.map Prod.fst := by
  intro h
  obtain ⟨e, he, hx⟩ := List.mem_map.mp h
  refine hy (List.mem_map.mpr ⟨e, he, ?_⟩)
  rw [← mem_edgeExtensions.mp hσ e he, hx, Equiv.apply_symm_apply]

/-- Among the permutations that extend `E`, those that send `x` to a point `y` outside the range of
`E` are at most as many as those that send `x` to another such point `y'`. -/
theorem card_edgeExtensions_filter_apply_le {E : PermutationEdges S} (x : S) {y y' : S}
    (hy : y ∉ E.map Prod.snd) (hy' : y' ∉ E.map Prod.snd) :
    ((edgeExtensions E).filter fun σ ↦ σ x = y).card ≤
      ((edgeExtensions E).filter fun σ ↦ σ x = y').card := by
  refine Finset.card_le_card_of_injOn (Equiv.swap y y' * ·) (fun σ hσ ↦ ?_)
    (mul_right_injective _).injOn
  simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeExtensions] at hσ ⊢
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hσ.1 e he]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy (List.mem_map.mpr ⟨e, he, h⟩))
      fun h ↦ hy' (List.mem_map.mpr ⟨e, he, h⟩)
  · rw [Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_left]

/-- Among the permutations that extend `E`, those whose inverse sends `y` to a point `x` outside
the domain of `E` are at most as many as those whose inverse sends `y` to another such point `x'`.
-/
theorem card_edgeExtensions_filter_symm_apply_le {E : PermutationEdges S} (y : S) {x x' : S}
    (hx : x ∉ E.map Prod.fst) (hx' : x' ∉ E.map Prod.fst) :
    ((edgeExtensions E).filter fun σ ↦ σ.symm y = x).card ≤
      ((edgeExtensions E).filter fun σ ↦ σ.symm y = x').card := by
  refine Finset.card_le_card_of_injOn (· * Equiv.swap x x') (fun σ hσ ↦ ?_)
    (mul_left_injective _).injOn
  simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeExtensions] at hσ ⊢
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hx (List.mem_map.mpr ⟨e, he, h⟩)) fun h ↦ hx' (List.mem_map.mpr ⟨e, he, h⟩)]
    exact hσ.1 e he
  · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact (Equiv.symm_apply_eq _).mp hσ.2

/-- A list of edges that some permutation extends still has an extension after a new edge from a
point outside its domain to a point outside its range. -/
theorem edgeExtensions_cons_nonempty {E : PermutationEdges S} (hE : (edgeExtensions E).Nonempty)
    {x y : S} (hx : x ∉ E.map Prod.fst) (hy : y ∉ E.map Prod.snd) :
    (edgeExtensions ((x, y) :: E)).Nonempty := by
  obtain ⟨σ, hσ⟩ := hE
  rw [edgeExtensions_cons, ← Finset.card_pos]
  refine lt_of_lt_of_le ?_
    (card_edgeExtensions_filter_apply_le x (apply_notMem_of_mem_edgeExtensions hσ hx) hy)
  exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩

/-- A list of edges with no point twice among the first components and none twice among the second
has an extension. -/
theorem edgeExtensions_nonempty_of_nodup {E : PermutationEdges S}
    (hfst : (E.map Prod.fst).Nodup) (hsnd : (E.map Prod.snd).Nodup) :
    (edgeExtensions E).Nonempty := by
  induction E with
  | nil => exact edgeExtensions_nil (S := S) ▸ Finset.univ_nonempty
  | cons e E ih =>
    obtain ⟨x, y⟩ := e
    rw [List.map_cons, List.nodup_cons] at hfst hsnd
    exact edgeExtensions_cons_nonempty (ih hfst.2 hsnd.2) hfst.1 hsnd.1

variable [SampleableType S]

/-! ## The lazy permutation's steps -/

/-- **A draw outside a list, then a computation.** An event after a uniform draw outside `l` has
the average, over the points `y` outside `l`, of its probability after `y`. -/
theorem prEvent_uniformAvoiding_bind {β : Type} {l : List S} (h : ∃ y, y ∉ l)
    (g : S → ProbComp β) (p : β → Prop) :
    Pr{let z ← (uniformAvoiding l >>= g)}[p z] =
      ∑ y ∈ Finset.univ.filter fun y ↦ y ∉ l,
        ((Finset.univ.filter fun y ↦ y ∉ l).card : ℝ≥0∞)⁻¹ * Pr{let z ← g y}[p z] := by
  rw [prEvent_bind_eq_sum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [prEvent_uniformAvoiding h (· = y)]
  by_cases hy : y ∈ l
  · rw [Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun z _ (hz : z ∉ l ∧ z = y) ↦ hz.1 (hz.2 ▸ hy))]
    simp [hy]
  · rw [Finset.card_eq_one.mpr ⟨y, Finset.ext fun z ↦ ?_⟩]
    · simp [hy]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨And.right, fun hz ↦ ⟨hz ▸ hy, hz⟩⟩

/-- A recorded forward point is answered from the list. -/
theorem lazyRandomPermutation_forward_run_of_some {E : PermutationEdges S} {x y : S}
    (h : forwardLookup E x = some y) :
    (lazyRandomPermutation (.forward x)).run E = pure (y, E) := by
  simp [lazyRandomPermutation, h]

/-- A fresh forward point gets a uniform answer outside the range, and the edge is recorded. -/
theorem lazyRandomPermutation_forward_run_of_none {E : PermutationEdges S} {x : S}
    (h : forwardLookup E x = none) :
    (lazyRandomPermutation (.forward x)).run E =
      (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) := by
  simp [lazyRandomPermutation, h]

/-- A recorded inverse point is answered from the list. -/
theorem lazyRandomPermutation_inverse_run_of_some {E : PermutationEdges S} {x y : S}
    (h : inverseLookup E y = some x) :
    (lazyRandomPermutation (.inverse y)).run E = pure (x, E) := by
  simp [lazyRandomPermutation, h]

/-- A fresh inverse point gets a uniform answer outside the domain, and the edge is recorded. -/
theorem lazyRandomPermutation_inverse_run_of_none {E : PermutationEdges S} {y : S}
    (h : inverseLookup E y = none) :
    (lazyRandomPermutation (.inverse y)).run E =
      (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) := by
  simp [lazyRandomPermutation, h]

/-! ## The two runs -/

/-- The lazily sampled permutation of `S` beside coins: coins forwarded, `π` and `π⁻¹` lazily
sampled. On Keccak states it is `lazyRandomPermutationOracles`. -/
noncomputable def lazyPermutationWithCoins :
    QueryImpl (unifSpec + permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => lazyRandomPermutation q

/-- The oracles with the permutation fixed: coins forwarded, `π x = σ x`, `π⁻¹ y = σ⁻¹ y`. -/
def fixedPermutationOracles (σ : Equiv.Perm S) :
    QueryImpl (unifSpec + permutationOracleSpec S) ProbComp
  | .inl n => (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (σ x)
  | .inr (.inverse y) => pure (σ.symm y)

/-- **Eager sampling from a list of edges.** From a list of edges `E` that some permutation
extends, a game against the lazily sampled permutation gives an event of its output the average,
over the permutations that extend `E`, of the event's probability against the fixed permutation.
-/
theorem prEvent_run_lazyPermutationWithCoins_eq_avg {α : Type}
    (game : OracleComp (unifSpec + permutationOracleSpec S) α) (p : α → Prop)
    (E : PermutationEdges S) (hE : (edgeExtensions E).Nonempty) :
    Pr{let z ← (simulateQ lazyPermutationWithCoins game).run E}[p z.1] =
      (∑ σ ∈ edgeExtensions E, Pr{let a ← simulateQ (fixedPermutationOracles σ) game}[p a]) /
        ((edgeExtensions E).card : ℝ≥0∞) := by
  classical
  induction game using OracleComp.inductionOn generalizing E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, prEvent_pure, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, mul_div_assoc, ENNReal.div_self (by exact_mod_cast hE.card_pos.ne')
      (ENNReal.natCast_ne_top _), mul_one]
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | x | y
    · -- A coin: both sides average over the coin.
      have hrun : (lazyPermutationWithCoins (S := S) (.inl n)).run E =
          ((unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun u ↦ pure (u, E)) := rfl
      have hfix : ∀ σ : Equiv.Perm S, fixedPermutationOracles σ (.inl n) =
          (unifSpec.query n : ProbComp (Fin (n + 1))) := fun _ ↦ rfl
      simp only [hrun, hfix, bind_assoc, pure_bind]
      exact prEvent_bind_eq_sum_div (unifSpec.query n : ProbComp (Fin (n + 1))) _ _ _ _ _ _
        fun u ↦ ih u E hE
    · -- A forward query.
      have hfix : ∀ σ : Equiv.Perm S, fixedPermutationOracles σ (.inr (.forward x)) =
          pure (σ x) := fun _ ↦ rfl
      simp only [hfix, pure_bind]
      rcases hl : forwardLookup E x with _ | y
      · have hx : x ∉ E.map Prod.fst := fwdLookup_eq_none_iff.mp hl
        have hfree : ∃ y, y ∉ E.map Prod.snd :=
          hE.elim fun σ hσ ↦ ⟨σ x, apply_notMem_of_mem_edgeExtensions hσ hx⟩
        have hrun : (lazyPermutationWithCoins (.inr (.forward x))).run E =
            (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) :=
          lazyRandomPermutation_forward_run_of_none hl
        rw [hrun, bind_map_left, prEvent_uniformAvoiding_bind hfree,
          sum_div_card_eq_sum_fiber (edgeExtensions E)
            (Finset.univ.filter fun y ↦ y ∉ E.map Prod.snd) (fun σ ↦ σ x)
            (fun σ hσ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, apply_notMem_of_mem_edgeExtensions hσ hx⟩)
            fun y hy y' hy' ↦ card_edgeExtensions_filter_apply_le x (Finset.mem_filter.mp hy).2
              (Finset.mem_filter.mp hy').2]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [ih y _ (edgeExtensions_cons_nonempty hE hx (Finset.mem_filter.mp hy).2),
          edgeExtensions_cons]
        refine congrArg (_ * ·) (congrArg (· / _) (Finset.sum_congr rfl fun σ hσ ↦ ?_))
        rw [(Finset.mem_filter.mp hσ).2]
      · have hrun : (lazyPermutationWithCoins (.inr (.forward x))).run E = pure (y, E) :=
          lazyRandomPermutation_forward_run_of_some hl
        rw [hrun, pure_bind, ih y E hE]
        refine congrArg (· / _) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
        rw [show σ x = y from mem_edgeExtensions.mp hσ (x, y) (mem_of_fwdLookup_eq_some hl)]
    · -- An inverse query.
      have hfix : ∀ σ : Equiv.Perm S, fixedPermutationOracles σ (.inr (.inverse y)) =
          pure (σ.symm y) := fun _ ↦ rfl
      simp only [hfix, pure_bind]
      rcases hl : inverseLookup E y with _ | x
      · have hy : y ∉ E.map Prod.snd := invLookup_eq_none_iff.mp hl
        have hfree : ∃ x, x ∉ E.map Prod.fst :=
          hE.elim fun σ hσ ↦ ⟨σ.symm y, symm_apply_notMem_of_mem_edgeExtensions hσ hy⟩
        have hrun : (lazyPermutationWithCoins (.inr (.inverse y))).run E =
            (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) :=
          lazyRandomPermutation_inverse_run_of_none hl
        rw [hrun, bind_map_left, prEvent_uniformAvoiding_bind hfree,
          sum_div_card_eq_sum_fiber (edgeExtensions E)
            (Finset.univ.filter fun x ↦ x ∉ E.map Prod.fst) (fun σ ↦ σ.symm y)
            (fun σ hσ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, symm_apply_notMem_of_mem_edgeExtensions hσ hy⟩)
            fun x hx x' hx' ↦ card_edgeExtensions_filter_symm_apply_le y (Finset.mem_filter.mp hx).2
              (Finset.mem_filter.mp hx').2]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [ih x _ (edgeExtensions_cons_nonempty hE (Finset.mem_filter.mp hx).2 hy),
          edgeExtensions_cons_symm]
        refine congrArg (_ * ·) (congrArg (· / _) (Finset.sum_congr rfl fun σ hσ ↦ ?_))
        rw [(Finset.mem_filter.mp hσ).2]
      · have hrun : (lazyPermutationWithCoins (.inr (.inverse y))).run E = pure (x, E) :=
          lazyRandomPermutation_inverse_run_of_some hl
        rw [hrun, pure_bind, ih x E hE]
        refine congrArg (· / _) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
        rw [show σ.symm y = x from (Equiv.symm_apply_eq _).mpr
          (mem_edgeExtensions.mp hσ (x, y) (mem_of_invLookup_eq_some hl)).symm]

/-- **Eager sampling.** A game against the lazily sampled permutation of `S` gives an event of its
output the average, over all permutations of `S`, of the event's probability against the fixed
permutation. -/
theorem prEvent_run'_lazyPermutationWithCoins_eq_avg {α : Type}
    (game : OracleComp (unifSpec + permutationOracleSpec S) α) (p : α → Prop) :
    Pr{let a ← (simulateQ lazyPermutationWithCoins game).run' []}[p a] =
      (∑ σ : Equiv.Perm S, Pr{let a ← simulateQ (fixedPermutationOracles σ) game}[p a]) /
        (Fintype.card (Equiv.Perm S) : ℝ≥0∞) := by
  rw [StateT.run'_eq, prEvent_map, prEvent_run_lazyPermutationWithCoins_eq_avg game p []
    (by rw [edgeExtensions_nil]; exact Finset.univ_nonempty), edgeExtensions_nil, Finset.card_univ]

/-! ## On Keccak states -/

section Keccak

open LeanVM.Semantics

/-- The model's oracles are the lazily sampled permutation of Keccak states beside coins. -/
theorem lazyRandomPermutationOracles_eq :
    lazyRandomPermutationOracles = lazyPermutationWithCoins (S := KeccakState) := by
  funext t
  cases t <;> rfl

/-- **Eager sampling in the random-permutation model.** A game of the model gives an event of its
output the average, over all permutations `σ` of Keccak states, of the event's probability when
`π` is `σ` from the start. -/
theorem prEvent_runWithRandomPermutation_eq_avg {α : Type}
    (game : OracleComp RandomPermutationOracles α) (p : α → Prop) :
    Pr{let a ← runWithRandomPermutation game}[p a] =
      (∑ σ : Equiv.Perm KeccakState,
        Pr{let a ← simulateQ (fixedPermutationOracles σ) game}[p a]) /
          (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞) := by
  rw [runWithRandomPermutation, lazyRandomPermutationOracles_eq]
  exact prEvent_run'_lazyPermutationWithCoins_eq_avg game p

/-- **Games that agree for every fixed permutation agree in the model.** If an event has the same
probability in two games whenever `π` is a permutation fixed from the start, it has the same
probability in the two games of the random-permutation model. -/
theorem prEvent_runWithRandomPermutation_congr {α : Type}
    (g₁ g₂ : OracleComp RandomPermutationOracles α) (p : α → Prop)
    (h : ∀ σ : Equiv.Perm KeccakState,
      Pr{let a ← simulateQ (fixedPermutationOracles σ) g₁}[p a] =
        Pr{let a ← simulateQ (fixedPermutationOracles σ) g₂}[p a]) :
    Pr{let a ← runWithRandomPermutation g₁}[p a] =
      Pr{let a ← runWithRandomPermutation g₂}[p a] := by
  simp only [prEvent_runWithRandomPermutation_eq_avg, h]

/-- Two games with the same distribution of output for every fixed permutation have the same
distribution of output in the random-permutation model. -/
theorem runWithRandomPermutation_evalDistEq {α : Type}
    (g₁ g₂ : OracleComp RandomPermutationOracles α)
    (h : ∀ σ : Equiv.Perm KeccakState,
      simulateQ (fixedPermutationOracles σ) g₁ =ᵈ simulateQ (fixedPermutationOracles σ) g₂) :
    runWithRandomPermutation g₁ =ᵈ runWithRandomPermutation g₂ :=
  EvalDistEq.of_forall_prEvent_eq fun p ↦
    prEvent_runWithRandomPermutation_congr g₁ g₂ p fun σ ↦ (h σ).prEvent_eq p

end Keccak

end Common
