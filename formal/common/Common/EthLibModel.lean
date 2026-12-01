module

public import Statement.RandomPermutation
public import EthLib.Cryptography.Proofs.LazyPermutation
public import EthLib.Cryptography.Proofs.Hash.Keccak.OneBlock
public import EthLib.Cryptography.Proofs.SufCma.Permutation

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# leanVM's random permutation is EthLib's

The statement's model (`Common.runWithRandomPermutation`) samples `π` lazily over EthLib's Keccak
state with its own sampler, EthLib's model (`EthLib.Cryptography.SufCma.randomPermutationModel`)
with EthLib's. A computation over EthLib's oracles, its queries answered by the
statement's (`ethLibOracles`), runs in the statement's model with the law it has in EthLib's
(`runWithRandomPermutation_simulateQ_ethLibOracles`).
-/

@[expose] public section

namespace Common

open OracleComp OracleSpec
open EthLib.Cryptography.LazyPermutation (PermSpec PermCache)
open EthLib.Cryptography.Hash.Keccak (State)

/-- EthLib's oracles answered by the statement's: a coin by a coin, `π` and `π⁻¹` by `π` and
`π⁻¹`. -/
def ethLibOracles : QueryImpl (unifSpec + PermSpec State) (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.inl s) => liftM (RandomPermutationOracles.query (.inr (.forward s)))
  | .inr (.inr s) => liftM (RandomPermutationOracles.query (.inr (.inverse s)))

/-- A forward lookup in the edges, as EthLib's cache, is the statement's forward lookup. -/
theorem lookup_eq_forwardLookup (E : PermutationEdges State) (x : State) :
    E.lookup x = forwardLookup E x := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = x
    · subst h
      simp [forwardLookup]
    · have hb : (x == a) = false := beq_false_of_ne fun e => h e.symm
      simpa [forwardLookup, List.lookup, h, hb] using ih

section Outside

open EthLib.Cryptography EthLib.Cryptography.LazyPermutation

variable {A : Type} [FinEnum A]

/-- The values outside a list, as `FinEnum` lists them, are as many as the subtype. -/
theorem length_filter_toList_eq_card (used : List A) :
    ((FinEnum.toList A).filter fun b => b ∉ used).length =
      Fintype.card {b // b ∉ used} := by
  classical
  rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup ((FinEnum.nodup_toList).filter _)]
  congr 1
  ext b
  simp

/-- A draw outside a list never gives a value of the list. -/
theorem prEvent_uniformOutside_of_mem (used : List A) (d t : A) (h : ∃ y, y ∉ used)
    (ht : t ∈ used) : Pr{let y ← uniformOutside used d}[y = t] = 0 := by
  have hne : ((FinEnum.toList A).filter fun b => b ∉ used) ≠ [] := by
    obtain ⟨y, hy⟩ := h
    exact List.ne_nil_of_mem (a := y) (by simpa using hy)
  exact prEvent_uniformFrom_eq_of_notMem hne d (by simpa using ht)

/-- A draw outside a list gives each value outside it the same chance. -/
theorem prEvent_uniformOutside_of_notMem (used : List A) (d t : A) (ht : t ∉ used) :
    Pr{let y ← uniformOutside used d}[y = t] = (Fintype.card {b // b ∉ used} : ENNReal)⁻¹ := by
  rw [← length_filter_toList_eq_card]
  exact prEvent_uniformFrom_eq_of_mem ((FinEnum.nodup_toList).filter _) d (by simpa using ht)

end Outside

/-- A uniform draw outside `L` never meets a value of `L`. -/
theorem prEvent_uniformSample_subtype_of_mem (L : List State)
    {inst : SampleableType {y // y ∉ L}} {t : State} (hm : t ∈ L) :
    Pr{let a ← $ᵗ {y // y ∉ L}}[↑a = t] = 0 := by
  refine (SampleableType.prEvent_uniformSample_eq_zero_iff _).2 fun a hq => a.2 ?_
  simpa [← hq] using hm

/-- A uniform draw outside `L` is uniform on the complement of `L`. -/
theorem prEvent_uniformSample_subtype_of_notMem (L : List State)
    {inst : SampleableType {y // y ∉ L}} {t : State} (hm : t ∉ L) :
    Pr{let a ← $ᵗ {y // y ∉ L}}[↑a = t] =
      (Fintype.card {b // b ∉ L} : ENNReal)⁻¹ := by
  rw [prEvent_congr (p := fun a : {y // y ∉ L} => ↑a = t)
    (q := fun a => a = ⟨t, hm⟩) _ fun a => by rw [Subtype.ext_iff]]
  rw [SampleableType.prEvent_uniformSample_eq_singleton]

open EthLib.Cryptography EthLib.Cryptography.LazyPermutation in
/-- The statement's draw outside a list is EthLib's draw outside it. -/
theorem uniformAvoiding_evalDistEq_uniformOutside (L : List State)
    (h : ∃ y, y ∉ L) (d : State) :
    (uniformAvoiding L : ProbComp State) =ᵈ uniformOutside L d := by
  rw [uniformAvoiding, dite_eq_left_of_eq_true (eq_true h)]
  refine evalDistEq_of_forall_prEvent_eq_output fun t => ?_
  simp only [Functor.map_map]
  by_cases hm : t ∈ L
  · rw [prEvent_uniformOutside_of_mem _ d t h hm, prEvent_uniformSample_subtype_of_mem L hm]
  · rw [prEvent_uniformOutside_of_notMem _ d t hm, prEvent_uniformSample_subtype_of_notMem L hm]
    simp only [Fintype.card_eq_nat_card]

/-- An inverse lookup in the edges, as EthLib's cache, is the statement's inverse lookup. -/
theorem lookup_swap_eq_inverseLookup (E : PermutationEdges State) (y : State) :
    (E.map Prod.swap).lookup y = inverseLookup E y := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : b = y
    · subst h
      simp [inverseLookup]
    · have hb : (y == b) = false := beq_false_of_ne fun e => h e.symm
      simpa [inverseLookup, List.lookup, h, hb] using ih

/-- Edges whose inputs are pairwise distinct, and whose outputs are. -/
def EdgesInjective (E : PermutationEdges State) : Prop :=
  (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup

/-- A forward lookup that finds nothing means the input is no recorded input. -/
theorem notMem_map_fst_of_forwardLookup_eq_none {E : PermutationEdges State}
    {x : State} (h : forwardLookup E x = none) : x ∉ E.map Prod.fst := by
  induction E with
  | nil => simp
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases hax : a = x
    · simp [forwardLookup, hax] at h
    · simp only [forwardLookup, hax, ite_false] at h
      simp [Ne.symm hax, ih h]

/-- An inverse lookup that finds nothing means the output is no recorded output. -/
theorem notMem_map_snd_of_inverseLookup_eq_none {E : PermutationEdges State}
    {y : State} (h : inverseLookup E y = none) : y ∉ E.map Prod.snd := by
  induction E with
  | nil => simp
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases hby : b = y
    · simp [inverseLookup, hby] at h
    · simp only [inverseLookup, hby, ite_false] at h
      simp [Ne.symm hby, ih h]

/-- A list of the length of a repeat-free list that misses a value misses some value. -/
theorem exists_notMem_of_nodup_of_notMem {L L' : List State}
    (hL : L.Nodup) {x : State} (hx : x ∉ L) (hlen : L'.length = L.length) :
    ∃ y, y ∉ L' := by
  by_contra hall
  have hall : ∀ y, y ∈ L' := fun y => by_contra fun hy => hall ⟨y, hy⟩
  have h1 : L.length < Fintype.card State := by
    have := (List.nodup_cons.2 ⟨hx, hL⟩).length_le_card
    simpa using this
  have h2 : Fintype.card State ≤ L'.length := by
    classical
    calc Fintype.card State = (Finset.univ : Finset _).card :=
        Finset.card_univ.symm
      _ ≤ L'.toFinset.card := Finset.card_le_card fun y _ => List.mem_toFinset.2 (hall y)
      _ ≤ L'.length := List.toFinset_card_le _
  omega

/-- A draw outside a list that has room gives a value outside it. -/
theorem notMem_of_mem_support_uniformAvoiding {L : List State}
    (h : ∃ y, y ∉ L) {m : ProbComp State} (hm : m = uniformAvoiding L)
    {y : State} (hy : y ∈ support m) : y ∉ L := by
  rw [hm, uniformAvoiding, dite_eq_left_of_eq_true (eq_true h)] at hy
  rw [support_map] at hy
  obtain ⟨a, -, rfl⟩ := hy
  exact a.2

/-- A fresh forward edge keeps the edges injective. -/
theorem edgesInjective_cons_forward {E : PermutationEdges State}
    {x : State} (hE : EdgesInjective E) (hx : x ∉ E.map Prod.fst)
    (hex : ∃ y, y ∉ E.map Prod.snd) {m₀ : ProbComp State}
    (hm₀ : m₀ = uniformAvoiding (E.map Prod.snd))
    {m : ProbComp (State × PermutationEdges State)}
    (hm : m = (fun y => (y, (x, y) :: E)) <$> m₀) : ∀ z ∈ support m, EdgesInjective z.2 := by
  intro z hz
  rw [hm, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hy' := notMem_of_mem_support_uniformAvoiding hex hm₀ hy
  exact ⟨List.nodup_cons.2 ⟨hx, hE.1⟩, List.nodup_cons.2 ⟨hy', hE.2⟩⟩

open EthLib.Cryptography EthLib.Cryptography.LazyPermutation in
/-- A forward query of the statement's permutation is EthLib's, on the same edges. -/
private theorem core_forward (x : State)
    (E : PermutationEdges State) (hE : EdgesInjective E) :
    ((lazyRandomPermutation (.forward x)).run E =ᵈ
      (lazyPermOracle (.inl x) : StateT (PermCache State) ProbComp _).run E) ∧
    ∀ {m : ProbComp (State × PermutationEdges State)},
      m = (lazyRandomPermutation (.forward x)).run E → ∀ z ∈ support m, EdgesInjective z.2 := by
  rw [lazyPermOracle_inl_run]
  cases hl : forwardLookup E x with
  | some y =>
    have hl' := lookup_eq_of_decidableEq (r := some y) (by
      rw [lookup_eq_forwardLookup, hl]) (FinEnum.decEq (α := State))
    rw [hl']
    refine ⟨?_, ?_⟩
    · simp [lazyRandomPermutation, hl]
    · intro m hm z hz
      rw [hm] at hz
      simp [lazyRandomPermutation, hl] at hz
      exact hz ▸ hE
  | none =>
    have hl' := lookup_eq_of_decidableEq (r := none) (by
      rw [lookup_eq_forwardLookup, hl]) (FinEnum.decEq (α := State))
    rw [hl']
    have hx := notMem_map_fst_of_forwardLookup_eq_none hl
    have hex : ∃ y, y ∉ E.map Prod.snd :=
      exists_notMem_of_nodup_of_notMem hE.1 hx (by simp)
    have hrun : (lazyRandomPermutation (.forward x)).run E =
        (fun y => (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) := by
      simp [lazyRandomPermutation, hl]
    refine ⟨?_, ?_⟩
    · rw [hrun]
      exact (uniformAvoiding_evalDistEq_uniformOutside (E.map Prod.snd) hex x).map
        (fun b => (b, (x, b) :: E))
    · intro m hm
      exact edgesInjective_cons_forward hE hx hex rfl (hm.trans hrun)

/-- A fresh inverse edge keeps the edges injective. -/
theorem edgesInjective_cons_inverse {E : PermutationEdges State}
    {y : State} (hE : EdgesInjective E) (hy : y ∉ E.map Prod.snd)
    (hex : ∃ x, x ∉ E.map Prod.fst) {m₀ : ProbComp State}
    (hm₀ : m₀ = uniformAvoiding (E.map Prod.fst))
    {m : ProbComp (State × PermutationEdges State)}
    (hm : m = (fun x => (x, (x, y) :: E)) <$> m₀) : ∀ z ∈ support m, EdgesInjective z.2 := by
  intro z hz
  rw [hm, support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' := notMem_of_mem_support_uniformAvoiding hex hm₀ hx
  exact ⟨List.nodup_cons.2 ⟨hx', hE.1⟩, List.nodup_cons.2 ⟨hy, hE.2⟩⟩

open EthLib.Cryptography EthLib.Cryptography.LazyPermutation in
/-- An inverse query of the statement's permutation is EthLib's, on the same edges. -/
private theorem core_inverse (y : State)
    (E : PermutationEdges State) (hE : EdgesInjective E) :
    ((lazyRandomPermutation (.inverse y)).run E =ᵈ
      (lazyPermOracle (.inr y) : StateT (PermCache State) ProbComp _).run E) ∧
    ∀ {m : ProbComp (State × PermutationEdges State)},
      m = (lazyRandomPermutation (.inverse y)).run E → ∀ z ∈ support m, EdgesInjective z.2 := by
  rw [lazyPermOracle_inr_run]
  cases hl : inverseLookup E y with
  | some x =>
    have hl' := lookup_eq_of_decidableEq (r := some x) (by
      rw [lookup_swap_eq_inverseLookup, hl]) (FinEnum.decEq (α := State))
    rw [hl']
    refine ⟨?_, ?_⟩
    · simp [lazyRandomPermutation, hl]
    · intro m hm z hz
      rw [hm] at hz
      simp [lazyRandomPermutation, hl] at hz
      exact hz ▸ hE
  | none =>
    have hl' := lookup_eq_of_decidableEq (r := none) (by
      rw [lookup_swap_eq_inverseLookup, hl]) (FinEnum.decEq (α := State))
    rw [hl']
    have hy := notMem_map_snd_of_inverseLookup_eq_none hl
    have hex : ∃ x, x ∉ E.map Prod.fst :=
      exists_notMem_of_nodup_of_notMem hE.2 hy (by simp)
    have hrun : (lazyRandomPermutation (.inverse y)).run E =
        (fun x => (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) := by
      simp [lazyRandomPermutation, hl]
    refine ⟨?_, ?_⟩
    · rw [hrun]
      exact (uniformAvoiding_evalDistEq_uniformOutside (E.map Prod.fst) hex y).map
        (fun a => (a, (a, y) :: E))
    · intro m hm
      exact edgesInjective_cons_inverse hE hy hex rfl (hm.trans hrun)

/-- Two binds have the same law when the first steps and the continuations have. -/
private theorem bind_step {σ β γ : Type} (A B : ProbComp (β × σ)) (M N : β × σ → ProbComp (γ × σ))
    (hAB : A =ᵈ B) (hMN : ∀ z ∈ support A, M z =ᵈ N z) : (A >>= M) =ᵈ (B >>= N) :=
  EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ hMN) (hAB.bind_left N)

open EthLib.Cryptography.LazyPermutation in
/-- A coin of EthLib's oracles, answered by the statement's, is a coin of EthLib's model, and keeps
the edges. -/
private theorem step_coin (n : ℕ) (E : PermutationEdges State) :
    ((simulateQ lazyRandomPermutationOracles (ethLibOracles (Sum.inl n))).run E =ᵈ
      (lazyPermImpl (Sum.inl n) : StateT (PermCache State) ProbComp _).run E) ∧
    ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles (ethLibOracles (Sum.inl n))).run E),
      z.2 = E := by
  simp [ethLibOracles, lazyRandomPermutationOracles]

/-- EthLib's forward oracle, answered by the statement's, is the statement's forward query. -/
private theorem run_ethLibOracles_forward (a : State)
    (E : PermutationEdges State) :
    (simulateQ lazyRandomPermutationOracles (ethLibOracles (Sum.inr (Sum.inl a)))).run E =
      (lazyRandomPermutation (.forward a)).run E := by
  simp [ethLibOracles, lazyRandomPermutationOracles]

/-- EthLib's inverse oracle, answered by the statement's, is the statement's inverse query. -/
private theorem run_ethLibOracles_inverse (b : State)
    (E : PermutationEdges State) :
    (simulateQ lazyRandomPermutationOracles (ethLibOracles (Sum.inr (Sum.inr b)))).run E =
      (lazyRandomPermutation (.inverse b)).run E := by
  simp [ethLibOracles, lazyRandomPermutationOracles]

open EthLib.Cryptography.LazyPermutation in
/-- A forward query of EthLib's oracles, answered by the statement's, is EthLib's, on the same
edges, and keeps them injective. -/
private theorem step_forward (a : State) (E : PermutationEdges State)
    (hE : EdgesInjective E) :
    ((simulateQ lazyRandomPermutationOracles (ethLibOracles (Sum.inr (Sum.inl a)))).run E =ᵈ
      (lazyPermImpl (Sum.inr (Sum.inl a)) : StateT (PermCache State) ProbComp _).run E) ∧
    ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles
      (ethLibOracles (Sum.inr (Sum.inl a)))).run E), EdgesInjective z.2 := by
  obtain ⟨h1, h2⟩ := core_forward a E hE
  rw [run_ethLibOracles_forward]
  exact ⟨h1, fun z hz => h2 rfl z hz⟩

open EthLib.Cryptography.LazyPermutation in
/-- An inverse query of EthLib's oracles, answered by the statement's, is EthLib's, on the same
edges, and keeps them injective. -/
private theorem step_inverse (b : State) (E : PermutationEdges State)
    (hE : EdgesInjective E) :
    ((simulateQ lazyRandomPermutationOracles (ethLibOracles (Sum.inr (Sum.inr b)))).run E =ᵈ
      (lazyPermImpl (Sum.inr (Sum.inr b)) : StateT (PermCache State) ProbComp _).run E) ∧
    ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles
      (ethLibOracles (Sum.inr (Sum.inr b)))).run E), EdgesInjective z.2 := by
  obtain ⟨h1, h2⟩ := core_inverse b E hE
  rw [run_ethLibOracles_inverse]
  exact ⟨h1, fun z hz => h2 rfl z hz⟩

/-- From injective edges, the run against the statement's oracles is EthLib's lazy run on the same
edges. -/
private theorem key {α : Type} (oa : OracleComp (unifSpec + PermSpec State) α)
    (E : PermutationEdges State) (hE : EdgesInjective E) :
    (simulateQ lazyRandomPermutationOracles (simulateQ ethLibOracles oa)).run E =ᵈ
    (simulateQ EthLib.Cryptography.LazyPermutation.lazyPermImpl oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    rcases t with n | a | b
    · obtain ⟨h1, h2⟩ := step_coin n E
      refine bind_step _ _ _ _ h1 fun z hz => ?_
      obtain ⟨u, s⟩ := z
      have hs : s = E := h2 (u, s) hz
      subst hs
      exact ih u s hE
    · obtain ⟨h1, h2⟩ := step_forward a E hE
      exact bind_step _ _ _ _ h1 fun z hz => ih z.1 z.2 (h2 z hz)
    · obtain ⟨h1, h2⟩ := step_inverse b E hE
      exact bind_step _ _ _ _ h1 fun z hz => ih z.1 z.2 (h2 z hz)

/-- **leanVM's random permutation is EthLib's.** A computation over EthLib's oracles, answered by
the statement's, runs against the statement's lazy permutation with the law of its run in EthLib's
model. -/
theorem runWithRandomPermutation_simulateQ_ethLibOracles {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + PermSpec State) α) :
    evalDist (runWithRandomPermutation (simulateQ ethLibOracles oa)) =
      evalDist (EthLib.Cryptography.SufCma.runIn
        (EthLib.Cryptography.SufCma.randomPermutationModel State) oa) := by
  have h := (key oa [] ⟨List.nodup_nil, List.nodup_nil⟩).map Prod.fst
  rw [EthLib.Cryptography.SufCma.runIn_randomPermutationModel]
  exact EvalDistEq.evalDist_eq h

end Common

end
