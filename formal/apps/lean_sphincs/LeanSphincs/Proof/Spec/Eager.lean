module

public import LeanSphincs.Model.RandomPermutationModel
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-! The lazily sampled permutation is a uniformly random permutation: a computation of the model has
the same output distribution run lazily and run with a permutation drawn at the start. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Model

/-! ## A draw whose fibres all have one size -/

/-- A sum over a finite set `A` cut by a map `f` into `M` whose fibres over `M` have one size: a uniform
draw `y` of `M`, then the fibre of `y`, counts `A` once. -/
theorem sum_mul_card_of_uniform_fibres {T S : Type} [DecidableEq S] [Fintype S] (A : Finset T)
    (f : T → S) (M : Finset S) (hmaps : ∀ σ ∈ A, f σ ∈ M)
    (hcard : ∀ y ∈ M, ∀ y' ∈ M, (A.filter (f · = y)).card ≤ (A.filter (f · = y')).card)
    (w G : S → ℝ≥0∞) (H : T → S → ℝ≥0∞)
    (hw : M.Nonempty → ∀ y, w y = if y ∈ M then (M.card : ℝ≥0∞)⁻¹ else 0)
    (ih : ∀ y, G y * (A.filter (f · = y)).card = ∑ σ ∈ A.filter (f · = y), H σ y) :
    (∑ y, w y * G y) * A.card = ∑ σ ∈ A, H σ (f σ) := by
  have hR : ∑ σ ∈ A, H σ (f σ) = ∑ y ∈ M, G y * (A.filter (f · = y)).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ih y]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hR]
  rcases M.eq_empty_or_nonempty with hM | hM
  · have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun σ hσ ↦ by
      simpa [hM] using hmaps σ hσ
    simp [hM, hA]
  · have hcardA : ∀ y ∈ M, A.card = M.card * (A.filter (f · = y)).card := by
      intro y hy
      rw [Finset.card_eq_sum_card_fiberwise hmaps,
        Finset.sum_congr rfl fun y' hy' ↦ le_antisymm (hcard y' hy' y hy) (hcard y hy y' hy'),
        Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_mul]
    simp only [hw hM, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have h0 : (M.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.card_ne_zero
    rw [hcardA y hy, Nat.cast_mul, mul_comm _ (G y), mul_assoc, ← mul_assoc _ (M.card : ℝ≥0∞),
      ENNReal.inv_mul_cancel h0 (natCast_ne_top _), one_mul]

/-! ## The permutations that extend a list of edges -/

section extensions

variable {S : Type} [DecidableEq S]

/-- A point the edges answer is the first component of one of them. -/
theorem mem_of_forwardLookup_eq_some {E : PermutationEdges S} {x y : S}
    (h : forwardLookup E x = some y) : (x, y) ∈ E := by
  induction E with
  | nil => simp [forwardLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [forwardLookup] at h
    split at h
    · next hax =>
      cases h
      subst hax
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A point the edges do not answer is the first component of none of them. -/
theorem fst_ne_of_forwardLookup_eq_none {E : PermutationEdges S} {x : S}
    (h : forwardLookup E x = none) : ∀ e ∈ E, e.1 ≠ x := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [forwardLookup] at h
    split at h
    · cases h
    · next hax =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hax
      · exact ih h e he

/-- A point the edges invert is the second component of one of them. -/
theorem mem_of_inverseLookup_eq_some {E : PermutationEdges S} {x y : S}
    (h : inverseLookup E y = some x) : (x, y) ∈ E := by
  induction E with
  | nil => simp [inverseLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [inverseLookup] at h
    split at h
    · next hby =>
      cases h
      subst hby
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A point the edges do not invert is the second component of none of them. -/
theorem snd_ne_of_inverseLookup_eq_none {E : PermutationEdges S} {y : S}
    (h : inverseLookup E y = none) : ∀ e ∈ E, e.2 ≠ y := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [inverseLookup] at h
    split at h
    · cases h
    · next hby =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hby
      · exact ih h e he

variable [Fintype S]

/-- The permutations that extend the edges `E`: `σ x = y` for every edge `(x, y)`. Irreducible, so
that no check enumerates the permutations of a concrete type. -/
@[irreducible] def extensions (E : PermutationEdges S) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun σ ↦ ∀ e ∈ E, σ e.1 = e.2

theorem mem_extensions {E : PermutationEdges S} {σ : Equiv.Perm S} :
    σ ∈ extensions E ↔ ∀ e ∈ E, σ e.1 = e.2 := by
  unfold extensions
  simp

/-- Every permutation extends no edge. -/
theorem extensions_nil : extensions ([] : PermutationEdges S) = Finset.univ := by
  ext σ
  simp [mem_extensions]

/-- The extensions of one more edge `(x, y)`: the extensions with `σ x = y`. -/
theorem extensions_cons (x y : S) (E : PermutationEdges S) :
    extensions ((x, y) :: E) = (extensions E).filter fun σ ↦ σ x = y := by
  ext σ
  simp [mem_extensions, and_comm]

/-- The points outside a list. Irreducible, so that no check enumerates a concrete type. -/
@[irreducible] def outside (L : List S) : Finset S := L.toFinsetᶜ

theorem mem_outside {L : List S} {y : S} : y ∈ outside L ↔ y ∉ L := by
  unfold outside
  simp

/-- The points outside the second components of the edges. -/
theorem mem_outside_map_snd {E : PermutationEdges S} {y : S} :
    y ∈ outside (E.map Prod.snd) ↔ ∀ e ∈ E, e.2 ≠ y := by
  simp only [mem_outside, List.mem_map, not_exists, not_and]

/-- The points outside the first components of the edges. -/
theorem mem_outside_map_fst {E : PermutationEdges S} {x : S} :
    x ∈ outside (E.map Prod.fst) ↔ ∀ e ∈ E, e.1 ≠ x := by
  simp only [mem_outside, List.mem_map, not_exists, not_and]

/-- The extensions of one more edge `(x, y)`: the extensions with `σ⁻¹ y = x`. -/
theorem extensions_cons_symm (x y : S) (E : PermutationEdges S) :
    extensions ((x, y) :: E) = (extensions E).filter fun σ ↦ σ.symm y = x := by
  rw [extensions_cons]
  refine Finset.filter_congr fun σ _ ↦ ?_
  rw [Equiv.symm_apply_eq, eq_comm]

/-- An extension sends a point outside the domain of the edges outside their range. -/
theorem snd_ne_apply_of_mem_extensions {E : PermutationEdges S} {σ : Equiv.Perm S}
    (hσ : σ ∈ extensions E) {x : S} (hx : ∀ e ∈ E, e.1 ≠ x) : ∀ e ∈ E, e.2 ≠ σ x :=
  fun e he h ↦ hx e he (σ.injective ((mem_extensions.mp hσ e he).trans h))

/-- The inverse of an extension sends a point outside the range of the edges outside their domain. -/
theorem fst_ne_symm_apply_of_mem_extensions {E : PermutationEdges S} {σ : Equiv.Perm S}
    (hσ : σ ∈ extensions E) {y : S} (hy : ∀ e ∈ E, e.2 ≠ y) : ∀ e ∈ E, e.1 ≠ σ.symm y :=
  fun e he h ↦ hy e he (by rw [← mem_extensions.mp hσ e he, h, Equiv.apply_symm_apply])

/-- The extensions with `σ x = y` are as many for every `y` outside the range of the edges: a swap of
two such values after `σ` carries one set into the other. -/
theorem card_extensions_filter_apply_le (E : PermutationEdges S) (x y y' : S)
    (hy : ∀ e ∈ E, e.2 ≠ y) (hy' : ∀ e ∈ E, e.2 ≠ y') :
    ((extensions E).filter fun σ ↦ σ x = y).card ≤
      ((extensions E).filter fun σ ↦ σ x = y').card := by
  refine Finset.card_le_card_of_injOn (fun σ ↦ Equiv.swap y y' * σ) (fun σ hσ ↦ ?_)
    fun σ _ τ _ h ↦ mul_left_cancel h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_extensions] at hσ ⊢
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hσ.1 e he, Equiv.swap_apply_of_ne_of_ne (hy e he) (hy' e he)]
  · rw [Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_left]

/-- The extensions with `σ⁻¹ y = x` are as many for every `x` outside the domain of the edges: a swap of
two such points before `σ` carries one set into the other. -/
theorem card_extensions_filter_symm_apply_le (E : PermutationEdges S) (y x x' : S)
    (hx : ∀ e ∈ E, e.1 ≠ x) (hx' : ∀ e ∈ E, e.1 ≠ x') :
    ((extensions E).filter fun σ ↦ σ.symm y = x).card ≤
      ((extensions E).filter fun σ ↦ σ.symm y = x').card := by
  refine Finset.card_le_card_of_injOn (fun σ ↦ σ * Equiv.swap x x') (fun σ hσ ↦ ?_)
    fun σ _ τ _ h ↦ mul_right_cancel h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_extensions] at hσ ⊢
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hx e he) (hx' e he), hσ.1 e he]
  · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, ← hσ.2,
      Equiv.apply_symm_apply]

variable [SampleableType S]

/-- A draw outside a list that leaves a point out: each point outside has the same mass, each point
of the list none. -/
theorem prEvent_uniformAvoiding (L : List S) (hL : (outside L).Nonempty) (y : S) :
    Pr{let z ← uniformAvoiding L}[z = y] =
      if y ∈ outside L then ((outside L).card : ℝ≥0∞)⁻¹ else 0 := by
  have hcompl : outside L = Finset.univ.filter (· ∉ L) := by
    ext z
    simp [mem_outside]
  rw [hcompl] at hL ⊢
  have hex : ∃ y : S, y ∉ L := by
    obtain ⟨y, hy⟩ := hL
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  rw [uniformAvoiding, dite_eq_left hex, prEvent_map]
  simp only [SampleableType.prEvent_uniformSample]
  rw [Fintype.card_subtype]
  split_ifs with hy
  · have h1 : (Finset.univ.filter fun s : {y // y ∉ L} ↦ s.1 = y) =
        {⟨y, (Finset.mem_filter.mp hy).2⟩} := by
      ext s
      simp [Subtype.ext_iff]
    rw [h1, Finset.card_singleton, Nat.cast_one, one_div]
  · have h0 : (Finset.univ.filter fun s : {y // y ∉ L} ↦ s.1 = y) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro rfl
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    rw [h0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

end extensions

/-! ## The lazy run from a list of edges -/

/-- The lazy run of a query and its continuation: the query answered from the edges, then the rest. -/
theorem run'_simulateQ_lazy_query_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α)
    (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (liftM (RandomPermutationOracles.query t) >>= k)).run' E =
      (lazyRandomPermutationOracles t).run E >>= fun z ↦
        (simulateQ lazyRandomPermutationOracles (k z.1)).run' z.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

/-- The lazy run from the edges `E`, weighted by the number of permutations that extend `E`, is the sum
of the runs with these permutations. -/
theorem prEvent_run'_lazy_mul_card_extensions {α : Type}
    (oa : OracleComp RandomPermutationOracles α) (p : α → Prop) :
    ∀ E : PermutationEdges KeccakState,
      Pr{let a ← (simulateQ lazyRandomPermutationOracles oa).run' E}[p a] * (extensions E).card =
        ∑ σ ∈ extensions E, Pr{let a ← simulateQ (permutationImpl σ) oa}[p a] := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro E
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, prEvent_pure_prop,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  | query_bind t k ih =>
    intro E
    have hσ : ∀ σ : Equiv.Perm KeccakState,
        simulateQ (permutationImpl σ) (liftM (RandomPermutationOracles.query t) >>= k) =
          permutationImpl σ t >>= fun u ↦ simulateQ (permutationImpl σ) (k u) := fun σ ↦ by
      simp only [simulateQ_bind, simulateQ_spec_query]
    rw [run'_simulateQ_lazy_query_bind]
    simp only [hσ]
    rcases t with n | x | y
    · have hrun : (lazyRandomPermutationOracles (Sum.inl n)).run E =
          (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) : ProbComp (Fin (n + 1))) >>=
            fun u ↦ pure (u, E) := by
        simp [lazyRandomPermutationOracles]
      rw [hrun, bind_assoc]
      simp only [pure_bind, permutationImpl]
      rw [prEvent_bind_eq_sum_fintype, Finset.sum_mul]
      simp only [prEvent_bind_eq_sum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, ih u E, Finset.mul_sum]
      rfl
    · have hσ' : ∀ σ : Equiv.Perm KeccakState,
          (permutationImpl σ (Sum.inr (.forward x)) >>= fun u ↦
            simulateQ (permutationImpl σ) (k u)) = simulateQ (permutationImpl σ) (k (σ x)) :=
        fun σ ↦ pure_bind _ _
      simp only [hσ', lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk]
      rcases hE : forwardLookup E x with _ | y
      · simp only [bind_map_left]
        rw [prEvent_bind_eq_sum_fintype]
        refine sum_mul_card_of_uniform_fibres (extensions E) (fun σ ↦ σ x)
          (outside (E.map Prod.snd)) ?_ ?_ _
          (fun y ↦ Pr{let a ← (simulateQ lazyRandomPermutationOracles (k y)).run' ((x, y) :: E)}[p a])
          (fun σ y ↦ Pr{let a ← simulateQ (permutationImpl σ) (k y)}[p a]) ?_ ?_
        · exact fun σ hσ ↦ mem_outside_map_snd.mpr
            (snd_ne_apply_of_mem_extensions hσ (fst_ne_of_forwardLookup_eq_none hE))
        · exact fun y hy y' hy' ↦ card_extensions_filter_apply_le E x y y'
            (mem_outside_map_snd.mp hy) (mem_outside_map_snd.mp hy')
        · exact fun hM y ↦ prEvent_uniformAvoiding _ hM y
        · intro y
          rw [← extensions_cons]
          exact ih y _
      · simp only [pure_bind]
        rw [ih y E]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hxy : σ x = y := mem_extensions.mp hσ _ (mem_of_forwardLookup_eq_some hE)
        rw [hxy]
    · have hσ' : ∀ σ : Equiv.Perm KeccakState,
          (permutationImpl σ (Sum.inr (.inverse y)) >>= fun u ↦
            simulateQ (permutationImpl σ) (k u)) = simulateQ (permutationImpl σ) (k (σ.symm y)) :=
        fun σ ↦ pure_bind _ _
      simp only [hσ', lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk]
      rcases hE : inverseLookup E y with _ | x
      · simp only [bind_map_left]
        rw [prEvent_bind_eq_sum_fintype]
        refine sum_mul_card_of_uniform_fibres (extensions E) (fun σ ↦ σ.symm y)
          (outside (E.map Prod.fst)) ?_ ?_ _
          (fun x ↦ Pr{let a ← (simulateQ lazyRandomPermutationOracles (k x)).run' ((x, y) :: E)}[p a])
          (fun σ x ↦ Pr{let a ← simulateQ (permutationImpl σ) (k x)}[p a]) ?_ ?_
        · exact fun σ hσ ↦ mem_outside_map_fst.mpr
            (fst_ne_symm_apply_of_mem_extensions hσ (snd_ne_of_inverseLookup_eq_none hE))
        · exact fun x hx x' hx' ↦ card_extensions_filter_symm_apply_le E y x x'
            (mem_outside_map_fst.mp hx) (mem_outside_map_fst.mp hx')
        · exact fun hM x ↦ prEvent_uniformAvoiding _ hM x
        · intro x
          rw [← extensions_cons_symm]
          exact ih x _
      · simp only [pure_bind]
        rw [ih x E]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hxy : σ x = y := mem_extensions.mp hσ _ (mem_of_inverseLookup_eq_some hE)
        have hyx : σ.symm y = x := by rw [← hxy, Equiv.symm_apply_apply]
        rw [hyx]

/-- A computation run with the lazily sampled permutation, or with a uniformly random permutation
drawn at the start: the same output distribution. -/
theorem runWithRandomPermutation_evalDistEq {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation oa =ᵈ uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) oa := by
  refine EvalDistEq.of_forall_prEvent_eq fun p ↦ ?_
  have h := prEvent_run'_lazy_mul_card_extensions oa p []
  rw [extensions_nil] at h
  have h0 : ((Finset.univ : Finset (Equiv.Perm KeccakState)).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr Finset.univ_nonempty
  rw [prEvent_bind_eq_sum_fintype, uniformPermutation]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [← Finset.mul_sum, ← h, mul_comm, mul_assoc, ← Finset.card_univ,
    ENNReal.mul_inv_cancel h0 (natCast_ne_top _), mul_one]
  rfl

/-- An event that implies another under every fixed permutation is no likelier in the model. -/
theorem prEvent_runWithRandomPermutation_le {α β : Type} (oa : OracleComp RandomPermutationOracles α)
    (ob : OracleComp RandomPermutationOracles β) (p : α → Prop) (q : β → Prop)
    (h : ∀ σ : Equiv.Perm KeccakState,
      Pr{let a ← simulateQ (permutationImpl σ) oa}[p a] ≤ Pr{let b ← simulateQ (permutationImpl σ) ob}[q b]) :
    Pr{let a ← runWithRandomPermutation oa}[p a] ≤ Pr{let b ← runWithRandomPermutation ob}[q b] := by
  rw [(runWithRandomPermutation_evalDistEq oa).prEvent_eq p,
    (runWithRandomPermutation_evalDistEq ob).prEvent_eq q]
  exact prEvent_bind_mono_of_forall_le _ _ _ p q h

end leanSphincs.Model
