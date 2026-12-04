module

public import Common.Transfer
public import Common.SimDefs
public import Common.Indifferentiability.Main

-- Common/TwoOracle/Defs.lean
section

@[expose] public section

/-!
# The two-oracle model: a hash `H` and a random function `F`

Besides the sponge, a protocol may call the permutation directly: the verifier's Fiat-Shamir
duplex (`Common/Statement/Verifier/Transcript.lean`) does. Its random-oracle-model proofs use
two independent oracles: a random oracle `H : Msg → Dg` for the sponge, and a random function
`F : S → S` for the direct calls (`hfSpec`). In the random-permutation model both are the
permutation: `H` the sponge over `π`, `F` the permutation `π` itself.

The game's oracles in the two-oracle model (`dSpec2`): coins, `H`, `π` and `π⁻¹` (the
adversary's), and `F` (the honest parties' direct calls).

* **The real world** (`realGame2`): `H = sponge^π`, `π`, `π⁻¹` and `F = π` for the lazily sampled
  random permutation.
* **The ideal world** (the ROM game against `advS2`): `H` and `F` independent random oracles, and `π`, `π⁻¹`
  answered by the simulator `simulator2`, which queries `H` and `F`: a fresh forward query at a
  rooted node whose path pads a message `m` gets `H m` completed by uniform bits; any other fresh
  forward query `π x` gets `F x`; a fresh inverse query a uniform state.

The two worlds are indistinguishable for games in which the honest parties' direct calls follow
a *duplex discipline* (`DuplexOK`): each call `F x` is at a state absorbing a non-final block
(`NF`, a block that no padding ends with) into the initial state or into an earlier answer of
`F`. Without such a discipline the ideal `F` cannot agree with the simulator at the end of a
sponge path, where the simulator must answer with `H`.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common

/-- The cost of a two-oracle query: a hash query costs its padded length in blocks, a
permutation query and a direct call cost one, a coin nothing. -/
def queryCost2 {Msg Dg Blk St : Type} (P : Padding Msg Blk) :
    (dSpec2 Msg Dg St).Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => (P.pad m).length
  | .inr (.inr _) => 1

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## The duplex discipline -/

/-- A direct call at `x` is admissible after the answers `hist` of earlier direct calls: `x`
absorbs a non-final block into the initial state or into an earlier answer. -/
def Admissible (NF : (Dg × E) → Prop) (hist : List (SpState Dg E C)) (x : SpState Dg E C) :
    Prop :=
  (x.2 = iv.2 ∧ NF (blockTo iv x)) ∨ ∃ y ∈ hist, x.2 = y.2 ∧ NF (blockTo y x)

/-- **The duplex discipline**: along every run, every direct call `F x` is admissible after the
answers of the earlier direct calls (`hist`, newest first). -/
def DuplexOK (NF : (Dg × E) → Prop) {α : Type} :
    OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α → List (SpState Dg E C) → Prop
  | .pure _, _ => True
  | .liftBind (.inr (.inr (.inr x))) k, hist =>
      Admissible iv NF hist x ∧ ∀ y, DuplexOK NF (k y) (y :: hist)
  | .liftBind _ k, hist => ∀ u, DuplexOK NF (k u) hist

end Setting

end Common
end

end

-- Common/TwoOracle/Bridge.lean
section

@[expose] public section

/-!
# The two-oracle model: from the one-oracle ideal world to the simulator with `F`

The real world of the two-oracle model is the real world of the one-oracle model for the game
whose direct calls are permutation queries (`realGame2`). Its one-oracle ideal world answers the
direct calls with the simulator too (`ideal1Impl`). Drawing the simulator's fresh non-final
forward answers from `F` instead of uniformly changes nothing, since `F` is then queried only at
fresh points (`ideal1_evalDistEq_ideal1F`): the simulator becomes `simulator2`, answering both
the adversary's permutation queries and the honest direct calls (`ideal1FImpl`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The duplex discipline after a direct call. -/
theorem duplexOK_query_bind_F (NF : (Dg × E) → Prop) {α : Type} (x : SpState Dg E C)
    (k : SpState Dg E C → OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α)
    (hist : List (SpState Dg E C)) :
    DuplexOK iv NF (liftM ((dSpec2 Msg Dg (SpState Dg E C)).query (.inr (.inr (.inr x)))) >>= k)
      hist ↔ Admissible iv NF hist x ∧ ∀ y, DuplexOK iv NF (k y) (y :: hist) := Iff.rfl

/-- The duplex discipline after any other query. -/
theorem duplexOK_query_bind_other (NF : (Dg × E) → Prop) {α : Type}
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (ht : ∀ x, t ≠ .inr (.inr (.inr x)))
    (k : (dSpec2 Msg Dg (SpState Dg E C)).Range t → OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α)
    (hist : List (SpState Dg E C)) :
    DuplexOK iv NF (liftM ((dSpec2 Msg Dg (SpState Dg E C)).query t) >>= k) hist ↔
      ∀ u, DuplexOK iv NF (k u) hist := by
  rcases t with n | m | q | x
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact absurd rfl (ht x)

/-- The cost of the unfolded game is the cost of the two-oracle game. -/
theorem isWeightBound_toOne {α : Type} (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost2 (Dg := Dg) P) q) :
    QueryCostAtMost (simulateQ (toOne (E := E) (C := C)) D) (queryCost (Dg := Dg) P) q := by
  induction D using OracleComp.inductionOn generalizing q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hD
    obtain ⟨ht, hk⟩ := hD
    rw [simulateQ_query_bind]
    have h1 : QueryCostAtMost (toOne (E := E) (C := C) t) (queryCost (Dg := Dg) P)
        (queryCost2 (Dg := Dg) P t) := by
      rcases t with n | m | q' | x
      · exact isWeightBound_query (spec := dSpec Msg Dg (SpState Dg E C)) _ (.inl n)
      · exact isWeightBound_query (spec := dSpec Msg Dg (SpState Dg E C)) _ (.inr (.inl m))
      · exact isWeightBound_query (spec := dSpec Msg Dg (SpState Dg E C)) _ (.inr (.inr q'))
      · exact isWeightBound_query (spec := dSpec Msg Dg (SpState Dg E C)) _ (.inr (.inr (.forward x)))
    have := h1.bind fun u ↦ ih u (q - queryCost2 (Dg := Dg) P t) (hk u)
    rwa [Nat.add_sub_cancel' ht] at this

/-- The one-oracle ideal world, with the direct calls answered by the simulator. -/
noncomputable def ideal1Impl : QueryImpl (dSpec2 Msg Dg (SpState Dg E C))
    (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg))) :=
  (idealImpl P) ∘ₛ toOne (E := E) (C := C)

/-- The one-oracle ideal world of the unfolded game. -/
theorem idealGame_toOne {α : Type} (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α) :
    idealGame P iv (simulateQ (toOne (E := E) (C := C)) D) =
      (simulateQ (roSpec Msg Dg).romImpl
        ((simulateQ (ideal1Impl P) D).run' (SimState.init iv))).run' ∅ := by
  rw [idealGame, ideal1Impl, QueryImpl.simulateQ_compose]

/-- The one-oracle ideal world with the simulator drawing from `F`. -/
noncomputable def ideal1FImpl : QueryImpl (dSpec2 Msg Dg (SpState Dg E C))
    (StateT (SimState Dg E C) (OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C))))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) _)
  | .inr (.inl m) => liftM (hQuery (Msg := Msg) (Dg := Dg) (E := E) (C := C) m)
  | .inr (.inr (.inl q)) => simulator2 P q
  | .inr (.inr (.inr x)) => simulator2 P (.forward x)

/-- The cache of the two-oracle ROM. -/
abbrev HCache (Msg Dg St : Type) := (hfSpec Msg Dg St).QueryCache

/-- The two-oracle simulator's rooted answer for a padded message. -/
theorem rootedAnswer2_run_some {β : List (Dg × E)} {m : Msg} (hm : P.unpad β = some m)
    (x : SpState Dg E C) (c : HCache Msg Dg (SpState Dg E C)) :
    (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl (rootedAnswer2 P β x)).run c =
      (roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inl m) c >>= fun w ↦
        ($ᵗ (E × C)) >>= fun ec ↦ pure (((w.1, ec.1), ec.2), w.2)) := by
  simp only [rootedAnswer2, hm]
  rw [simulateQ_bind, StateT.run_bind, hQuery, run_hq]
  simp [simulateQ_romImpl_liftM_run]

/-- The two-oracle simulator's rooted answer for a path that pads no message is `F`. -/
theorem rootedAnswer2_run_none {β : List (Dg × E)} (hm : P.unpad β = none)
    (x : SpState Dg E C) (c : HCache Msg Dg (SpState Dg E C)) :
    (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl (rootedAnswer2 P β x)).run c =
      roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inr x) c := by
  simp only [rootedAnswer2, hm, fQuery, run_hq]

/-- An `F` query of the two-oracle ROM. -/
theorem fQuery_run (x : SpState Dg E C) (c : HCache Msg Dg (SpState Dg E C)) :
    (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl (fQuery (Msg := Msg) (Dg := Dg) x)).run c =
      roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inr x) c := run_hq _ _

/-- **A forward step of the two-oracle simulator is a forward step of the simulator**, in
distribution, once `F` is forgotten, when `F` has been queried at recorded inputs only. -/
theorem simulator2_fwd_evalDistEq (x : SpState Dg E C) (σ : SimState Dg E C)
    (c : HCache Msg Dg (SpState Dg E C))
    (hF : ∀ x', c (.inr x') ≠ none → x' ∈ σ.edges.map Prod.fst) :
    (fun w ↦ (w.1.1, (w.1.2, roPart w.2))) <$>
        (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl ((simulator2 P (.forward x)).run σ)).run c
      =ᵈ (fun w ↦ (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ (roSpec Msg Dg).romImpl ((simulator P (.forward x)).run σ)).run (roPart c) := by
  simp only [simulator2, simulator, StateT.run_mk]
  rcases hy : forwardLookup σ.edges x with _ | y
  · have hfresh : c (.inr x) = none := by
      by_contra h
      exact (fwdLookup_eq_none_iff.mp hy) (hF x h)
    rcases hch : chainOf σ.chains x with _ | ⟨s, β⟩
    · simp only [simulateQ_bind, StateT.run_bind, fQuery_run, roStep_of_none hfresh,
        simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure]
      simp [roPart_cacheQuery_inr, Functor.map_map]
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
      rcases hm : P.unpad (β ++ [blockTo s x]) with _ | m
      · rw [rootedAnswer2_run_none P hm, roStep_of_none hfresh, rootedAnswer_run_none P hm]
        simp [roPart_cacheQuery_inr, Functor.map_map]
      · rw [rootedAnswer2_run_some P hm, rootedAnswer_run_some P hm, ← roPart_roStep_inl]
        simp [Functor.map_map, map_bind]
  · simp

/-! ## The folded steps -/

/-- The state of a folded two-oracle world: the simulator's bookkeeping and the cache. -/
abbrev FState (Msg Dg E C : Type) := SimState Dg E C × HCache Msg Dg (SpState Dg E C)

/-- A direct call `F x`, recording the edge as the simulator would. -/
noncomputable def fStep (x : SpState Dg E C) (s : FState Msg Dg E C) :
    ProbComp (SpState Dg E C × FState Msg Dg E C) :=
  (fun w ↦ (w.1, (replayStep s.1 (.forward x, w.1), w.2))) <$>
    roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inr x) s.2

/-- A forward step of the two-oracle simulator. -/
noncomputable def fwdStep2 (x : SpState Dg E C) (s : FState Msg Dg E C) :
    ProbComp (SpState Dg E C × FState Msg Dg E C) :=
  match forwardLookup s.1.edges x with
  | some y => pure (y, s)
  | none =>
    match chainOf s.1.chains x with
    | some (r, β) =>
      match P.unpad (β ++ [blockTo r x]) with
      | some m => roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inl m) s.2 >>= fun w ↦
          ($ᵗ (E × C)) >>= fun ec ↦
            pure (((w.1, ec.1), ec.2), (replayStep s.1 (.forward x, ((w.1, ec.1), ec.2)), w.2))
      | none => fStep x s
    | none => fStep x s

/-- An inverse step of the two-oracle simulator. -/
noncomputable def invStep2 (y : SpState Dg E C) (s : FState Msg Dg E C) :
    ProbComp (SpState Dg E C × FState Msg Dg E C) :=
  match inverseLookup s.1.edges y with
  | some x => pure (x, s)
  | none => (fun x ↦ (x, (replayStep s.1 (.inverse y, x), s.2))) <$> ($ᵗ (SpState Dg E C))

theorem simulator2_fwd_run (x : SpState Dg E C) (s : FState Msg Dg E C) :
    (fun y ↦ (y.1.1, (y.1.2, y.2))) <$> (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl
      ((simulator2 P (.forward x)).run s.1)).run s.2 = fwdStep2 P x s := by
  obtain ⟨σ, c⟩ := s
  simp only [simulator2, StateT.run_mk, fwdStep2, fStep]
  rcases hy : forwardLookup σ.edges x with _ | y
  · rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
    · simp only [simulateQ_bind, StateT.run_bind, fQuery_run, simulateQ_pure, StateT.run_pure]
      simp [replayStep, hy, hch]
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
      rcases hm : P.unpad (β ++ [blockTo r x]) with _ | m
      · rw [rootedAnswer2_run_none P hm]
        simp [replayStep, hy, hch]
      · rw [rootedAnswer2_run_some P hm]
        simp [replayStep, hy, hch]
  · simp

theorem simulator2_inv_run (y : SpState Dg E C) (s : FState Msg Dg E C) :
    (fun y ↦ (y.1.1, (y.1.2, y.2))) <$> (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl
      ((simulator2 P (.inverse y)).run s.1)).run s.2 = invStep2 y s := by
  obtain ⟨σ, c⟩ := s
  simp only [simulator2, StateT.run_mk, invStep2]
  rcases hx : inverseLookup σ.edges y with _ | x
  · rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run]
    simp [replayStep, hx, Functor.map_map]
  · simp

/-- A coin of the folded worlds. -/
theorem ideal1F_inl_run (n : ℕ) (σ : SimState Dg E C) (c : HCache Msg Dg (SpState Dg E C)) :
    (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl ((ideal1FImpl P (.inl n)).run σ)).run c =
      (fun u ↦ ((u, σ), c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  have h := unifFwdImpl.simulateQ_run (hashSpec := hfSpec Msg Dg (SpState Dg E C))
    (unifSpec.query n : ProbComp (Fin (n + 1))) c
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map] at h
  simp only [ideal1FImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind]
  simp [h]

/-- An `H` query of the folded worlds. -/
theorem ideal1F_hash_run (m : Msg) (σ : SimState Dg E C) (c : HCache Msg Dg (SpState Dg E C)) :
    (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl
      ((ideal1FImpl P (.inr (.inl m))).run σ)).run c =
      (fun w ↦ ((w.1, σ), w.2)) <$> roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inl m) c := by
  simp only [ideal1FImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind, hQuery, run_hq]
  simp

/-! ## The one-oracle ideal world is the world with `F` -/

theorem ideal1Impl_fwd (q : PermutationQuery (SpState Dg E C)) :
    ideal1Impl P (.inr (.inr (.inl q))) = idealImpl P (.inr (.inr q)) := by
  simp [ideal1Impl, toOne]

theorem ideal1Impl_F (x : SpState Dg E C) :
    ideal1Impl P (.inr (.inr (.inr x))) = idealImpl P (.inr (.inr (.forward x))) := by
  simp [ideal1Impl, toOne]

theorem ideal1Impl_inl (n : ℕ) : ideal1Impl (Msg := Msg) (Dg := Dg) (E := E) (C := C) P (.inl n) =
    idealImpl P (.inl n) := by
  simp [ideal1Impl, toOne]

theorem ideal1Impl_hash (m : Msg) : ideal1Impl (E := E) (C := C) P (.inr (.inl m)) =
    idealImpl P (.inr (.inl m)) := by
  simp [ideal1Impl, toOne]

/-- `F` has been queried at recorded inputs only. -/
def FDom (σ : SimState Dg E C) (c : HCache Msg Dg (SpState Dg E C)) : Prop :=
  ∀ x, c (.inr x) ≠ none → x ∈ σ.edges.map Prod.fst

theorem mem_replayStep_edges {σ : SimState Dg E C}
    (r : PermutationQuery (SpState Dg E C) × SpState Dg E C) {e : SpState Dg E C × SpState Dg E C}
    (he : e ∈ σ.edges) : e ∈ (replayStep σ r).edges := by
  obtain ⟨q, a⟩ := r
  cases q with
  | forward x =>
    simp only [replayStep]
    split
    · exact he
    · split <;> exact List.mem_cons_of_mem _ he
  | inverse y =>
    simp only [replayStep]
    split
    · exact he
    · exact List.mem_cons_of_mem _ he

theorem fst_mem_replayStep_fwd (σ : SimState Dg E C) (x y : SpState Dg E C) :
    x ∈ (replayStep σ (.forward x, y)).edges.map Prod.fst := by
  simp only [replayStep]
  split
  · next y' hy => exact List.mem_map.mpr ⟨_, mem_of_fwdLookup_eq_some hy, rfl⟩
  · split <;> simp

theorem fDom_replayStep {σ : SimState Dg E C} {c c' : HCache Msg Dg (SpState Dg E C)}
    (hF : FDom σ c) (r : PermutationQuery (SpState Dg E C) × SpState Dg E C)
    (hc : ∀ x', c' (.inr x') ≠ none → c (.inr x') ≠ none ∨ r.1 = .forward x') :
    FDom (replayStep σ r) c' := by
  intro x' hx'
  rcases hc x' hx' with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hF x' h)
    exact List.mem_map.mpr ⟨e, mem_replayStep_edges r he, rfl⟩
  · obtain ⟨q, a⟩ := r
    simp only at h
    subst h
    exact fst_mem_replayStep_fwd σ x' a

theorem fDom_fwdStep2 (x : SpState Dg E C) (s : FState Msg Dg E C) (hF : FDom s.1 s.2) {z}
    (hz : z ∈ support (fwdStep2 P x s)) : FDom z.2.1 z.2.2 := by
  obtain ⟨σ, c⟩ := s
  have hf : ∀ {z}, z ∈ support (fStep x (σ, c)) → FDom z.2.1 z.2.2 := by
    intro z hz
    simp only [fStep, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨-, -, hother⟩ := roStep_support _ _ hw
    refine fDom_replayStep hF _ fun x' hx' ↦ ?_
    by_cases h : x' = x
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rwa [← hother (.inr x') (by simpa using h)])
  simp only [fwdStep2] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hF
  · split at hz
    · split at hz
      · simp only [mem_support_bind_iff, support_uniformSample, Set.mem_univ, true_and,
          support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨w, hw, ec, rfl⟩ := hz
        obtain ⟨-, -, hother⟩ := roStep_support _ _ hw
        exact fDom_replayStep hF _ fun x' hx' ↦
          Or.inl (by rwa [← hother (.inr x') (by simp)])
      · exact hf hz
    · exact hf hz

theorem fDom_invStep2 (y : SpState Dg E C) (s : FState Msg Dg E C) (hF : FDom s.1 s.2) {z}
    (hz : z ∈ support (invStep2 y s)) : FDom z.2.1 z.2.2 := by
  simp only [invStep2] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hF
  · simp only [support_map, Set.mem_image] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact fDom_replayStep hF _ fun x' hx' ↦ Or.inl hx'

theorem ideal1F_fwd_run (q : PermutationQuery (SpState Dg E C)) (s : FState Msg Dg E C) :
    ((foldRO (ideal1FImpl P)) (.inr (.inr (.inl q)))).run s =
      match q with
      | .forward x => fwdStep2 P x s
      | .inverse y => invStep2 y s := by
  rw [foldRO_run]
  cases q with
  | forward x => exact simulator2_fwd_run P x s
  | inverse y => exact simulator2_inv_run P y s

theorem ideal1F_F_run (x : SpState Dg E C) (s : FState Msg Dg E C) :
    ((foldRO (ideal1FImpl P)) (.inr (.inr (.inr x)))).run s = fwdStep2 P x s := by
  rw [foldRO_run]
  exact simulator2_fwd_run P x s

/-- Every step of the world with `F` keeps `F` at recorded inputs. -/
theorem fDom_ideal1F (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C)
    (hF : FDom s.1 s.2) {z} (hz : z ∈ support (((foldRO (ideal1FImpl P)) t).run s)) :
    FDom z.2.1 z.2.2 := by
  rcases t with n | m | q | x
  · rw [foldRO_run, ideal1F_inl_run] at hz
    simp only [Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hF
  · rw [foldRO_run, ideal1F_hash_run] at hz
    simp only [Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨-, -, hother⟩ := roStep_support _ _ hw
    intro x' hx'
    exact hF x' (by rwa [← hother (.inr x') (by simp)])
  · rw [ideal1F_fwd_run] at hz
    cases q with
    | forward x => exact fDom_fwdStep2 P x s hF hz
    | inverse y => exact fDom_invStep2 y s hF hz
  · rw [ideal1F_F_run] at hz
    exact fDom_fwdStep2 P x s hF hz

/-- The projection forgetting `F`. -/
def projF (s : FState Msg Dg E C) : SimState Dg E C × (roSpec Msg Dg).QueryCache :=
  (s.1, roPart s.2)

/-- **One step of the world with `F` is one step of the one-oracle ideal world**, in
distribution, once `F` is forgotten. -/
theorem ideal1F_step_evalDistEq (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain)
    (s : FState Msg Dg E C) (hF : FDom s.1 s.2) :
    Prod.map id projF <$> ((foldRO (ideal1FImpl P)) t).run s =ᵈ
      ((foldRO (ideal1Impl P)) t).run (projF s) := by
  obtain ⟨σ, c⟩ := s
  rw [foldRO_run, foldRO_run]
  rcases t with n | m | q | x
  · rw [ideal1F_inl_run, ideal1Impl_inl, ideal_inl_run]
    simp [projF, Functor.map_map]
  · rw [ideal1F_hash_run, ideal1Impl_hash, ideal_hash_run, projF, ← roPart_roStep_inl]
    simp [projF, Functor.map_map]
  · rw [ideal1Impl_fwd]
    cases q with
    | forward x =>
      simpa [Functor.map_map, projF, idealImpl, ideal1FImpl] using
        simulator2_fwd_evalDistEq P x σ c hF
    | inverse y =>
      simp only [ideal1FImpl, idealImpl, simulator2, simulator, StateT.run_mk, projF]
      rcases hx : inverseLookup σ.edges y with _ | x
      · rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, simulateQ_bind,
          StateT.run_bind, simulateQ_romImpl_liftM_run]
        simp [Functor.map_map, projF]
      · simp [projF]
  · rw [ideal1Impl_F]
    simpa [Functor.map_map, projF, idealImpl, ideal1FImpl] using
      simulator2_fwd_evalDistEq P x σ c hF

/-- **The one-oracle ideal world is the world with `F`.** -/
theorem ideal1_evalDistEq_ideal1F {α : Type} (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α) :
    (simulateQ (foldRO (ideal1FImpl P)) D).run' (SimState.init iv, ∅) =ᵈ
      idealGame P iv (simulateQ (toOne (E := E) (C := C)) D) := by
  rw [idealGame_toOne, run'_simulateQ_foldRO]
  have h := run'_simulateQ_evalDistEq_of_inv (foldRO (ideal1FImpl P)) (foldRO (ideal1Impl P))
    (fun s ↦ FDom s.1 s.2) projF (fun t s hs z hz ↦ fDom_ideal1F P t s hs hz)
    (fun t s hs ↦ ideal1F_step_evalDistEq P t s hs) D (SimState.init iv, ∅)
    (fun x hx ↦ absurd rfl hx)
  have h0 : projF ((SimState.init iv : SimState Dg E C), (∅ : HCache Msg Dg (SpState Dg E C))) =
      (SimState.init iv, ∅) := by
    simp only [projF, Prod.mk.injEq, true_and]
    exact QueryCache.ext fun m ↦ rfl
  rwa [h0] at h

end Setting

end Common
end

end

-- Common/TwoOracle/Shadow.lean
section

@[expose] public section

/-!
# The two-oracle model: the shadow world

The world with `F` (`ideal1FImpl`) answers a direct call `F x` with the simulator. The shadow
world (`shadowImpl`) answers it with `F x` itself, recording the edge in the simulator's
bookkeeping as the simulator would. The two agree on every step except a direct call where they
*disagree* (`disagree`): at a recorded input whose answer is not `F`'s, or at a fresh input ending
a sponge path (where the simulator answers with `H`).

Both worlds carry a book (`Book`) of the fresh draws, the direct calls' answers, a violation flag
(a direct call breaking the duplex discipline) and a disagreement flag; they are identical until
the disagreement flag (`ideal1F_le_shadow`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common

/-- **Augmenting** a stateful implementation with a book updated from each step's state and
answer. -/
def augImpl {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ B : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (upd : (t : ι) → σ → spec.Range t → B → B) :
    QueryImpl spec (StateT (σ × B) ProbComp) :=
  fun t ↦ StateT.mk fun s ↦ (fun z ↦ (z.1, (z.2, upd t s.1 z.1 s.2))) <$> (impl t).run s.1

theorem augImpl_run {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ B : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (upd : (t : ι) → σ → spec.Range t → B → B)
    (t : ι) (s : σ × B) :
    ((augImpl impl upd) t).run s =
      (fun z ↦ (z.1, (z.2, upd t s.1 z.1 s.2))) <$> (impl t).run s.1 := rfl

/-- Forgetting the book gives the implementation. -/
theorem augImpl_proj {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ B α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (upd : (t : ι) → σ → spec.Range t → B → B)
    (oa : OracleComp spec α) (s : σ × B) :
    Prod.map id Prod.fst <$> (simulateQ (augImpl impl upd) oa).run s =
      (simulateQ impl oa).run s.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _ (fun t s ↦ by
    simp [augImpl, Functor.map_map]) oa s

/-- Output form of `augImpl_proj`. -/
theorem prEvent_augImpl {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ B α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (upd : (t : ι) → σ → spec.Range t → B → B)
    (oa : OracleComp spec α) (s : σ) (b : B) (p : α → Prop) :
    Pr{let z ← (simulateQ (augImpl impl upd) oa).run (s, b)}[p z.1] =
      Pr{let a ← (simulateQ impl oa).run' s}[p a] := by
  have h := augImpl_proj impl upd oa (s, b)
  rw [StateT.run'_eq, ← h, prEvent_map, prEvent_map]
  rfl

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## The shadow world -/

/-- **The shadow world**: like the world with `F`, but a direct call `F x` is answered by `F`,
recording the edge as the simulator would. -/
noncomputable def shadowImpl : QueryImpl (dSpec2 Msg Dg (SpState Dg E C))
    (StateT (SimState Dg E C) (OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C))))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) _)
  | .inr (.inl m) => liftM (hQuery (Msg := Msg) (Dg := Dg) (E := E) (C := C) m)
  | .inr (.inr (.inl q)) => simulator2 P q
  | .inr (.inr (.inr x)) => StateT.mk fun σ ↦ do
      let y ← fQuery (Msg := Msg) (Dg := Dg) x
      pure (y, replayStep σ (.forward x, y))

theorem shadow_F_run (x : SpState Dg E C) (s : FState Msg Dg E C) :
    ((foldRO (shadowImpl P)) (.inr (.inr (.inr x)))).run s = fStep x s := by
  rw [foldRO_run]
  simp only [shadowImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind, fQuery_run,
    simulateQ_pure, StateT.run_pure, fStep]
  simp

theorem shadow_eq_ideal1F (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain)
    (ht : ∀ x, t ≠ .inr (.inr (.inr x))) :
    (foldRO (shadowImpl P)) t = (foldRO (ideal1FImpl P)) t := by
  rcases t with n | m | q | x
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (ht x)

/-! ## The book -/

/-- The book: the fresh draws (`dF`: forward answers and `F`'s answers; `dI`: inverse answers),
the answers of the direct calls (`hist`, newest first), the violation flag and the
disagreement flag. -/
structure Book (St : Type) where
  dF : List St
  dI : List St
  hist : List St
  viol : Bool
  flag : Bool

/-- The empty book. -/
def Book.init {St : Type} : Book St := ⟨[], [], [], false, false⟩

/-- A fresh forward query ends a sponge path: its path pads a message. -/
def rootedFinal (σ : SimState Dg E C) (x : SpState Dg E C) : Bool :=
  match chainOf σ.chains x with
  | some (r, β) => (P.unpad (β ++ [blockTo r x])).isSome
  | none => false

/-- The world with `F` and the shadow world **disagree** on a direct call `F x`: at a recorded
input whose answer is not `F`'s, or at a fresh input ending a sponge path or with `F` known. -/
def disagree (s : FState Msg Dg E C) (x : SpState Dg E C) : Bool :=
  match forwardLookup s.1.edges x with
  | some y => decide (s.2 (.inr x) ≠ some y)
  | none => rootedFinal P s.1 x || (s.2 (.inr x)).isSome

instance (NF : (Dg × E) → Prop) [DecidablePred NF] (hist : List (SpState Dg E C))
    (x : SpState Dg E C) : Decidable (Admissible iv NF hist x) := by
  unfold Admissible; infer_instance

/-- The book's update by a step. -/
def bookUpd (NF : (Dg × E) → Prop) [DecidablePred NF] :
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) → FState Msg Dg E C →
      (dSpec2 Msg Dg (SpState Dg E C)).Range t → Book (SpState Dg E C) → Book (SpState Dg E C)
  | .inl _, _, _, b => b
  | .inr (.inl _), _, _, b => b
  | .inr (.inr (.inl (.forward x))), s, a, b =>
      if forwardLookup s.1.edges x = none ∧ (rootedFinal P s.1 x = true ∨ s.2 (.inr x) = none) then
        { b with dF := a :: b.dF } else b
  | .inr (.inr (.inl (.inverse y))), s, a, b =>
      if inverseLookup s.1.edges y = none then { b with dI := a :: b.dI } else b
  | .inr (.inr (.inr x)), s, a, b =>
      { dF := if s.2 (.inr x) = none then a :: b.dF else b.dF
        dI := b.dI
        hist := a :: b.hist
        viol := b.viol || !decide (Admissible iv NF b.hist x)
        flag := b.flag || disagree P s x }

/-- The world with `F`, with the book. -/
noncomputable def aug1 (NF : (Dg × E) → Prop) [DecidablePred NF] :
    QueryImpl (dSpec2 Msg Dg (SpState Dg E C))
      (StateT (FState Msg Dg E C × Book (SpState Dg E C)) ProbComp) :=
  augImpl (foldRO (ideal1FImpl P)) (bookUpd P iv NF)

/-- The shadow world, with the book. -/
noncomputable def aug2 (NF : (Dg × E) → Prop) [DecidablePred NF] :
    QueryImpl (dSpec2 Msg Dg (SpState Dg E C))
      (StateT (FState Msg Dg E C × Book (SpState Dg E C)) ProbComp) :=
  augImpl (foldRO (shadowImpl P)) (bookUpd P iv NF)

/-! ## Identical until disagreement -/

/-- Where the worlds agree, the simulator's forward step is the direct call. -/
theorem fwdStep2_eq_fStep (x : SpState Dg E C) (s : FState Msg Dg E C)
    (h : disagree P s x = false) : fwdStep2 P x s = fStep x s := by
  obtain ⟨σ, c⟩ := s
  simp only [disagree] at h
  simp only [fwdStep2]
  rcases hy : forwardLookup σ.edges x with _ | y
  · simp only [hy, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      rootedFinal] at h
    obtain ⟨h1, -⟩ := h
    simp only
    rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
    · rfl
    · simp only [hch, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1
      simp only [h1]
  · simp only [hy, decide_eq_false_iff_not, not_not] at h
    simp only [fStep, roStep_of_some h, map_pure, replayStep, hy]

theorem bookUpd_flag (NF : (Dg × E) → Prop) [DecidablePred NF]
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C) (a)
    (b : Book (SpState Dg E C)) (hb : b.flag = true) : (bookUpd P iv NF t s a b).flag = true := by
  rcases t with n | m | (x | y) | x
  · exact hb
  · exact hb
  · simp only [bookUpd]; split_ifs <;> exact hb
  · simp only [bookUpd]; split_ifs <;> exact hb
  · simp [bookUpd, hb]

theorem aug_flag_mono (NF : (Dg × E) → Prop) [DecidablePred NF]
    (impl : QueryImpl (dSpec2 Msg Dg (SpState Dg E C)) (StateT (FState Msg Dg E C) ProbComp))
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C × Book (SpState Dg E C))
    (hs : s.2.flag = true) :
    ∀ z ∈ support (((augImpl impl (bookUpd P iv NF)) t).run s), z.2.2.flag = true := by
  intro z hz
  rw [augImpl_run, support_map] at hz
  obtain ⟨w, -, rfl⟩ := hz
  exact bookUpd_flag P iv NF t _ _ _ hs

/-- **The worlds agree on every step from a state without disagreement.** -/
theorem aug_agree (NF : (Dg × E) → Prop) [DecidablePred NF]
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C × Book (SpState Dg E C))
    (q : (dSpec2 Msg Dg (SpState Dg E C)).Range t × (FState Msg Dg E C × Book (SpState Dg E C)) →
      Prop) :
    Pr{let z ← ((aug1 P iv NF) t).run s}[q z ∧ ¬z.2.2.flag = true] =
      Pr{let z ← ((aug2 P iv NF) t).run s}[q z ∧ ¬z.2.2.flag = true] := by
  by_cases ht : ∃ x, t = .inr (.inr (.inr x))
  · obtain ⟨x, rfl⟩ := ht
    simp only [aug1, aug2, augImpl_run, ideal1F_F_run, shadow_F_run]
    cases hd : disagree P s.1 x
    · rw [fwdStep2_eq_fStep P x s.1 hd]
    · rw [prEvent_map, prEvent_map,
        prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h ↦ h.2 (by simp [bookUpd, hd]),
        prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h ↦ h.2 (by simp [bookUpd, hd])]
  · push Not at ht
    simp only [aug1, aug2, augImpl_run, shadow_eq_ideal1F P t ht]

/-- **The world with `F` and the shadow world are identical until disagreement.** -/
theorem ideal1F_le_shadow (NF : (Dg × E) → Prop) [DecidablePred NF] {α : Type}
    (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α) (p : α → Prop) :
    Pr{let a ← (simulateQ (foldRO (ideal1FImpl P)) D).run' (SimState.init iv, ∅)}[p a] ≤
        Pr{let a ← (simulateQ (foldRO (shadowImpl P)) D).run' (SimState.init iv, ∅)}[p a] +
          Pr{let z ← ((simulateQ (aug2 P iv NF) D).run
            ((SimState.init iv, ∅), Book.init))}[z.2.2.flag = true] ∧
      Pr{let a ← (simulateQ (foldRO (shadowImpl P)) D).run' (SimState.init iv, ∅)}[p a] ≤
        Pr{let a ← (simulateQ (foldRO (ideal1FImpl P)) D).run' (SimState.init iv, ∅)}[p a] +
          Pr{let z ← ((simulateQ (aug2 P iv NF) D).run
            ((SimState.init iv, ∅), Book.init))}[z.2.2.flag = true] := by
  let s₀ : FState Msg Dg E C × Book (SpState Dg E C) := ((SimState.init iv, ∅), Book.init)
  have hagree := fun t s (_ : ¬ s.2.flag = true) q ↦ aug_agree P iv NF t s q
  have hm1 := fun t s hs ↦ aug_flag_mono P iv NF (foldRO (ideal1FImpl P)) t s hs
  have hm2 := fun t s hs ↦ aug_flag_mono P iv NF (foldRO (shadowImpl P)) t s hs
  have h1 := prEvent_run_le_add_bad (aug1 P iv NF) (aug2 P iv NF) (fun s ↦ s.2.flag = true)
    hagree hm1 hm2 D s₀ p
  have h2 := prEvent_run_le_add_bad (aug2 P iv NF) (aug1 P iv NF) (fun s ↦ s.2.flag = true)
    (fun t s hs q ↦ (hagree t s hs q).symm) hm2 hm1 D s₀ p
  have heq := ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq (aug1 P iv NF) (aug2 P iv NF)
    (fun s ↦ s.2.flag = true) hagree hm1 hm2 D s₀
  rw [heq] at h2
  have e1 : Pr{let z ← (simulateQ (aug1 P iv NF) D).run s₀}[p z.1] =
      Pr{let a ← (simulateQ (foldRO (ideal1FImpl P)) D).run' (SimState.init iv, ∅)}[p a] :=
    prEvent_augImpl _ _ D _ _ p
  have e2 : Pr{let z ← (simulateQ (aug2 P iv NF) D).run s₀}[p z.1] =
      Pr{let a ← (simulateQ (foldRO (shadowImpl P)) D).run' (SimState.init iv, ∅)}[p a] :=
    prEvent_augImpl _ _ D _ _ p
  rw [e1, e2] at h1 h2
  exact ⟨h1, h2⟩

end Setting

end Common
end

end

-- Common/TwoOracle/Bad.lean
section

@[expose] public section

/-!
# The two-oracle model: disagreement needs a capacity collision

In the shadow world, the worlds disagree only at a direct call breaking the duplex discipline
(the violation flag) or after a **capacity collision** among the initial state and the fresh
draws (`B0`): an admissible direct call absorbs a non-final block into the initial state or into
an earlier answer of `F`, while a disagreement needs its input to be an inverse answer or to end
a sponge path from another rooted state of the same capacity (`SInv.flag`). Under the duplex
discipline the violation flag stays down (`viol_false`), and each fresh draw collides with
probability at most `q / |C|` (`prEvent_b0_le`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## The runs of the shadow world -/

theorem shadow_inl_run (n : ℕ) (s : FState Msg Dg E C) :
    ((foldRO (shadowImpl P)) (.inl n)).run s =
      (fun u ↦ (u, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [shadow_eq_ideal1F P _ (by simp), foldRO_run, ideal1F_inl_run]
  simp [Functor.map_map]

theorem shadow_hash_run (m : Msg) (s : FState Msg Dg E C) :
    ((foldRO (shadowImpl P)) (.inr (.inl m))).run s =
      (fun w ↦ (w.1, (s.1, w.2))) <$>
        roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inl m) s.2 := by
  rw [shadow_eq_ideal1F P _ (by simp), foldRO_run, ideal1F_hash_run]
  simp [Functor.map_map]

theorem shadow_perm_run (q : PermutationQuery (SpState Dg E C)) (s : FState Msg Dg E C) :
    ((foldRO (shadowImpl P)) (.inr (.inr (.inl q)))).run s =
      match q with
      | .forward x => fwdStep2 P x s
      | .inverse y => invStep2 y s := by
  rw [shadow_eq_ideal1F P _ (by simp)]
  exact ideal1F_fwd_run P q s

/-! ## Capacity collisions -/

/-- The capacities of the initial state and of the fresh draws. -/
def capsOf (b : Book (SpState Dg E C)) : List C := ((iv :: b.dF) ++ b.dI).map Prod.snd

/-- **A capacity collision** among the initial state and the fresh draws. -/
def B0 (b : Book (SpState Dg E C)) : Prop := ¬ (capsOf iv b).Nodup

instance (b : Book (SpState Dg E C)) : Decidable (B0 iv b) := by
  unfold B0; infer_instance

variable {iv}

theorem b0_mono {b b' : Book (SpState Dg E C)} (hF : b.dF.Sublist b'.dF)
    (hI : b.dI.Sublist b'.dI) (h : B0 iv b) : B0 iv b' := fun h' ↦
  h (h'.sublist (((hF.cons_cons iv).append hI).map Prod.snd))

theorem b0_of_cross {b : Book (SpState Dg E C)} {u v : SpState Dg E C}
    (hu : u = iv ∨ u ∈ b.dF) (hv : v ∈ b.dI) (h : u.2 = v.2) : B0 iv b := by
  intro hn
  simp only [capsOf, List.map_append] at hn
  have hdis := (List.nodup_append.mp hn).2.2
  have hu' : u.2 ∈ (iv :: b.dF).map Prod.snd := List.mem_map.mpr ⟨u, by
    rcases hu with rfl | hu
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hu, rfl⟩
  exact hdis _ hu' _ (List.mem_map.mpr ⟨v, hv, rfl⟩) h

theorem b0_of_ne {b : Book (SpState Dg E C)} {u v : SpState Dg E C}
    (hu : u = iv ∨ u ∈ b.dF) (hv : v = iv ∨ v ∈ b.dF) (hne : u ≠ v) (h : u.2 = v.2) :
    B0 iv b := by
  intro hn
  simp only [capsOf, List.map_append] at hn
  have hn' := (List.nodup_append.mp hn).1
  have hmem : ∀ {w}, (w = iv ∨ w ∈ b.dF) → w ∈ iv :: b.dF := fun hw ↦ by
    rcases hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hw
  exact hne (List.inj_on_of_nodup_map hn' (hmem hu) (hmem hv) h)

theorem cap_mem_of_b0_dF {b : Book (SpState Dg E C)} (a : SpState Dg E C) (hb : ¬ B0 iv b)
    (h : B0 iv { b with dF := a :: b.dF }) : a.2 ∈ capsOf iv b := by
  by_contra ha
  apply h
  have hp : capsOf iv { b with dF := a :: b.dF } = iv.2 :: a.2 :: (b.dF ++ b.dI).map Prod.snd := by
    simp [capsOf]
  rw [hp]
  have hp2 : (iv.2 :: a.2 :: (b.dF ++ b.dI).map Prod.snd).Perm (a.2 :: capsOf iv b) := by
    simp only [capsOf, List.cons_append, List.map_cons]
    exact List.Perm.swap _ _ _
  exact hp2.nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, not_not.mp hb⟩)

theorem cap_mem_of_b0_dI {b : Book (SpState Dg E C)} (a : SpState Dg E C) (hb : ¬ B0 iv b)
    (h : B0 iv { b with dI := a :: b.dI }) : a.2 ∈ capsOf iv b := by
  by_contra ha
  apply h
  have hp : (capsOf iv { b with dI := a :: b.dI }).Perm (a.2 :: capsOf iv b) := by
    simp only [capsOf, List.map_append, List.map_cons]
    exact List.perm_middle
  exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, not_not.mp hb⟩)

/-! ## The bookkeeping invariant -/

variable (iv) in
/-- The structure of the shadow world's state relative to the fresh draws `dF` (forward and `F`
answers) and `dI` (inverse answers). -/
structure SStruct (NF : (Dg × E) → Prop) (s : FState Msg Dg E C)
    (dF dI : List (SpState Dg E C)) : Prop where
  /-- `F` has been queried at recorded inputs only. -/
  fdom : FDom s.1 s.2
  /-- `F`'s answers are fresh draws. -/
  cv : ∀ x y, s.2 (.inr x) = some y → y ∈ dF
  /-- Rooted states are the initial state or fresh draws. -/
  chains : ∀ p ∈ s.1.chains, p.1 = iv ∨ p.1 ∈ dF
  /-- An edge is `F`'s, starts at an inverse answer, or ends a sponge path from a rooted state
  of the same capacity. -/
  edges : ∀ p ∈ s.1.edges, s.2 (.inr p.1) = some p.2 ∨ p.1 ∈ dI ∨
    ∃ r, (r = iv ∨ r ∈ dF) ∧ r.2 = p.1.2 ∧ ¬ NF (blockTo r p.1)

variable (iv) in
/-- **The bookkeeping invariant of the shadow world.** -/
structure SInv (NF : (Dg × E) → Prop) (s : FState Msg Dg E C × Book (SpState Dg E C)) :
    Prop where
  st : SStruct iv NF s.1 s.2.dF s.2.dI
  hist : ∀ y ∈ s.2.hist, y ∈ s.2.dF
  flag : s.2.flag = true → B0 iv s.2 ∨ s.2.viol = true

theorem SStruct.mono_lists {NF : (Dg × E) → Prop} {s : FState Msg Dg E C}
    {dF dI dF' dI' : List (SpState Dg E C)} (h : SStruct iv NF s dF dI) (hF : dF ⊆ dF')
    (hI : dI ⊆ dI') : SStruct iv NF s dF' dI' := by
  refine ⟨h.fdom, fun x y hxy ↦ hF (h.cv x y hxy), fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases h.chains p hp with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (hF h1)
  · rcases h.edges p hp with h1 | h1 | ⟨r, hr, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hI h1))
    · refine Or.inr (Or.inr ⟨r, ?_, h2, h3⟩)
      rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (hF hr)

theorem replayStep_fwd_cases (σ : SimState Dg E C) (x y : SpState Dg E C) :
    replayStep σ (.forward x, y) = σ ∨ (forwardLookup σ.edges x = none ∧
      (replayStep σ (.forward x, y)).edges = (x, y) :: σ.edges ∧
      ∀ p ∈ (replayStep σ (.forward x, y)).chains, p ∈ σ.chains ∨ p.1 = y) := by
  simp only [replayStep]
  split
  · exact Or.inl rfl
  · next hy =>
    right
    refine ⟨hy, ?_, ?_⟩
    · split <;> rfl
    · split
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr rfl
        · exact Or.inl hp
      · exact fun p hp ↦ Or.inl hp

/-- A direct call to `F` keeps the structure, with its answer among the draws. -/
theorem SStruct.fStep {NF : (Dg × E) → Prop} {σ : SimState Dg E C}
    {c : HCache Msg Dg (SpState Dg E C)} {dF dI dF' dI' : List (SpState Dg E C)}
    (h : SStruct iv NF (σ, c) dF dI) (x : SpState Dg E C)
    {w} (hw : w ∈ support (roStep (hs := hfSpec Msg Dg (SpState Dg E C)) (.inr x) c))
    (hnew : c (.inr x) = none → w.1 ∈ dF') (hF : dF ⊆ dF') (hI : dI ⊆ dI') :
    w.1 ∈ dF' ∧ SStruct iv NF (replayStep σ (.forward x, w.1), w.2) dF' dI' := by
  obtain ⟨hle, hwx, hother⟩ := roStep_support _ _ hw
  have hw1 : w.1 ∈ dF' := by
    rcases hc : c (.inr x) with _ | v
    · exact hnew hc
    · have := hle hc
      rw [hwx] at this
      cases this
      exact hF (h.cv x _ hc)
  have h' := h.mono_lists hF hI
  refine ⟨hw1, fDom_replayStep h.fdom _ fun x' hx' ↦ ?_, fun x' y hxy ↦ ?_, ?_, ?_⟩
  · by_cases hx : x' = x
    · exact Or.inr (by rw [hx])
    · exact Or.inl (by rwa [← hother (.inr x') (by simpa using hx)])
  · by_cases hx : x' = x
    · subst hx
      rw [hwx] at hxy
      cases hxy
      exact hw1
    · rw [hother (.inr x') (by simpa using hx)] at hxy
      exact h'.cv x' y hxy
  · intro p hp
    rcases replayStep_fwd_cases σ x w.1 with hr | ⟨-, -, hch⟩
    · rw [hr] at hp; exact h'.chains p hp
    · rcases hch p hp with hp | hp
      · exact h'.chains p hp
      · exact Or.inr (hp ▸ hw1)
  · intro p hp
    rcases replayStep_fwd_cases σ x w.1 with hr | ⟨-, hed, -⟩
    · rw [hr] at hp
      rcases h'.edges p hp with h1 | h1
      · exact Or.inl (hle h1)
      · exact Or.inr h1
    · rw [hed] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl hwx
      · rcases h'.edges p hp with h1 | h1
        · exact Or.inl (hle h1)
        · exact Or.inr h1

/-- The last block of a padded message is final. -/
theorem not_nf_of_unpad {NF : (Dg × E) → Prop}
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B) {β : List (Dg × E)} {B : Dg × E}
    (h : (P.unpad (β ++ [B])).isSome = true) : ¬ NF B := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  exact hNF m β B ((P.unpad_eq_some_iff _ _).mp hm)

/-- A forward step of the simulator ending a sponge path keeps the structure. -/
theorem SStruct.rootedFinal {NF : (Dg × E) → Prop}
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B) {σ : SimState Dg E C}
    {c c' : HCache Msg Dg (SpState Dg E C)} {dF dI : List (SpState Dg E C)}
    (h : SStruct iv NF (σ, c) dF dI) {x r : SpState Dg E C} {β : List (Dg × E)}
    (hy : forwardLookup σ.edges x = none) (hch : chainOf σ.chains x = some (r, β))
    (hm : (P.unpad (β ++ [blockTo r x])).isSome = true)
    (hinr : ∀ x', c' (.inr x') = c (.inr x')) (a : SpState Dg E C) :
    SStruct iv NF (replayStep σ (.forward x, a), c') (a :: dF) dI := by
  have h' := h.mono_lists (List.subset_cons_self a dF) (fun _ h ↦ h)
  obtain ⟨hrβ, hrx⟩ := chainOf_some hch
  have hrep : replayStep σ (.forward x, a) =
      ⟨(x, a) :: σ.edges, (a, β ++ [blockTo r x]) :: σ.chains⟩ := by
    simp [replayStep, hy, hch]
  rw [hrep]
  refine ⟨fun x' hx' ↦ ?_, fun x' y hxy ↦ h'.cv x' y (by rwa [← hinr x']), fun p hp ↦ ?_,
    fun p hp ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (h.fdom x' (by rwa [← hinr x']))
    exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr List.mem_cons_self
    · exact h'.chains p hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr (Or.inr ⟨r, h'.chains _ hrβ, hrx, not_nf_of_unpad P hNF hm⟩)
    · rcases h'.edges p hp with h1 | h1
      · exact Or.inl (by rw [hinr]; exact h1)
      · exact Or.inr h1

/-- **A disagreement at an admissible direct call needs a capacity collision.** -/
theorem b0_of_disagree {NF : (Dg × E) → Prop}
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B) {s : FState Msg Dg E C}
    {b : Book (SpState Dg E C)} (h : SStruct iv NF s b.dF b.dI) (hH : ∀ y ∈ b.hist, y ∈ b.dF)
    {x : SpState Dg E C} (hadm : Admissible iv NF b.hist x) (hd : disagree P s x = true) :
    B0 iv b := by
  obtain ⟨base, hbase, hcap, hnf⟩ : ∃ base, (base = iv ∨ base ∈ b.dF) ∧ base.2 = x.2 ∧
      NF (blockTo base x) := by
    rcases hadm with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
    · exact ⟨iv, Or.inl rfl, h1.symm, h2⟩
    · exact ⟨y, Or.inr (hH y hy), h1.symm, h2⟩
  have key : ∀ r, (r = iv ∨ r ∈ b.dF) → r.2 = x.2 → ¬ NF (blockTo r x) → B0 iv b :=
    fun r hr hrx hrnf ↦ b0_of_ne hr hbase (fun hrb ↦ hrnf (hrb ▸ hnf)) (hrx.trans hcap.symm)
  obtain ⟨σ, c⟩ := s
  simp only [disagree] at hd
  rcases hy : forwardLookup σ.edges x with _ | y
  · simp only [hy, Bool.or_eq_true, rootedFinal] at hd
    rcases hd with hd | hd
    · rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
      · simp [hch] at hd
      · simp only [hch] at hd
        obtain ⟨hrβ, hrx⟩ := chainOf_some hch
        exact key r (h.chains _ hrβ) hrx (not_nf_of_unpad P hNF hd)
    · exact absurd (h.fdom x (by simpa [Option.isSome_iff_ne_none] using hd))
        (fwdLookup_eq_none_iff.mp hy)
  · simp only [hy, decide_eq_true_eq] at hd
    rcases h.edges _ (mem_of_fwdLookup_eq_some hy) with h1 | h1 | ⟨r, hr, hrx, hrnf⟩
    · exact absurd h1 hd
    · exact b0_of_cross hbase h1 hcap
    · exact key r hr hrx hrnf

/-- **Every step of the shadow world keeps the bookkeeping invariant.** -/
theorem sInv_step {NF : (Dg × E) → Prop} [DecidablePred NF]
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B)
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C × Book (SpState Dg E C))
    (hs : SInv iv NF s) {z} (hz : z ∈ support (((aug2 P iv NF) t).run s)) :
    SInv iv NF z.2 := by
  obtain ⟨⟨σ, c⟩, b⟩ := s
  rw [aug2, augImpl_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rcases t with n | m | (x | y) | x
  · rw [shadow_inl_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact hs
  · rw [shadow_hash_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    obtain ⟨hle, -, hother⟩ := roStep_support _ _ hw'
    have hinr : ∀ x', w'.2 (.inr x') = c (.inr x') := fun x' ↦ hother _ (by simp)
    refine ⟨⟨fun x' hx' ↦ hs.st.fdom x' (by rwa [← hinr x']),
      fun x' y hxy ↦ hs.st.cv x' y (by rwa [← hinr x']), hs.st.chains, fun p hp ↦ ?_⟩,
      hs.hist, hs.flag⟩
    rcases hs.st.edges p hp with h1 | h1
    · exact Or.inl (by rw [hinr]; exact h1)
    · exact Or.inr h1
  · rw [shadow_perm_run] at hw
    simp only [fwdStep2] at hw
    split at hw
    · next y' hy =>
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simpa [bookUpd, hy] using hs
    · next hy =>
      split at hw
      · next r β hch =>
        split at hw
        · next m' hm =>
          simp only [mem_support_bind_iff, support_uniformSample, Set.mem_univ, true_and,
            support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨w', hw', ec, rfl⟩ := hw
          obtain ⟨hle, -, hother⟩ := roStep_support _ _ hw'
          have hrf : rootedFinal P σ x = true := by simp [rootedFinal, hch, hm]
          have hmS : (P.unpad (β ++ [blockTo r x])).isSome = true := by simp [hm]
          simp only [bookUpd, hy, hrf, true_or, and_self, ite_true]
          refine ⟨hs.st.rootedFinal P hNF hy hch hmS (fun x' ↦ hother _ (by simp)) _,
            fun y hy' ↦ List.mem_cons_of_mem _ (hs.hist y hy'), fun hf ↦ ?_⟩
          rcases hs.flag hf with h1 | h1
          · exact Or.inl (b0_mono (List.sublist_cons_self _ _) (List.Sublist.refl _) h1)
          · exact Or.inr h1
        · next hm =>
          simp only [fStep, support_map, Set.mem_image] at hw
          obtain ⟨w', hw', rfl⟩ := hw
          have hc : c (.inr x) = none := by
            by_contra hc
            exact fwdLookup_eq_none_iff.mp hy (hs.st.fdom x hc)
          have hrf : rootedFinal P σ x = false := by simp [rootedFinal, hch, hm]
          simp only [bookUpd, hy, hc, or_true, and_self, ite_true]
          obtain ⟨-, hst⟩ := hs.st.fStep x hw' (fun _ ↦ List.mem_cons_self)
            (List.subset_cons_self _ _) (fun _ h ↦ h)
          refine ⟨hst, fun y hy' ↦ List.mem_cons_of_mem _ (hs.hist y hy'), fun hf ↦ ?_⟩
          rcases hs.flag hf with h1 | h1
          · exact Or.inl (b0_mono (List.sublist_cons_self _ _) (List.Sublist.refl _) h1)
          · exact Or.inr h1
      · next hch =>
        simp only [fStep, support_map, Set.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        have hc : c (.inr x) = none := by
          by_contra hc
          exact fwdLookup_eq_none_iff.mp hy (hs.st.fdom x hc)
        simp only [bookUpd, hy, hc, or_true, and_self, ite_true]
        obtain ⟨-, hst⟩ := hs.st.fStep x hw' (fun _ ↦ List.mem_cons_self)
          (List.subset_cons_self _ _) (fun _ h ↦ h)
        refine ⟨hst, fun y hy' ↦ List.mem_cons_of_mem _ (hs.hist y hy'), fun hf ↦ ?_⟩
        rcases hs.flag hf with h1 | h1
        · exact Or.inl (b0_mono (List.sublist_cons_self _ _) (List.Sublist.refl _) h1)
        · exact Or.inr h1
  · rw [shadow_perm_run] at hw
    simp only [invStep2] at hw
    split at hw
    · next x' hx =>
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simpa [bookUpd, hx] using hs
    · next hx =>
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨a, -, rfl⟩ := hw
      simp only [bookUpd, hx, ite_true]
      have hrep : replayStep σ (.inverse y, a) = ⟨(a, y) :: σ.edges, σ.chains⟩ := by
        simp [replayStep, hx]
      have h' := hs.st.mono_lists (dF' := b.dF) (fun _ h ↦ h) (List.subset_cons_self a b.dI)
      refine ⟨?_, hs.hist, fun hf ↦ ?_⟩
      · simp only [hrep]
        refine ⟨fun x' hx' ↦ ?_, h'.cv, h'.chains, fun p hp ↦ ?_⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hs.st.fdom x' hx')
          exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact h'.edges p hp
      · rcases hs.flag hf with h1 | h1
        · exact Or.inl (b0_mono (b := b) (List.Sublist.refl _) (List.sublist_cons_self _ _) h1)
        · exact Or.inr h1
  · rw [shadow_F_run] at hw
    simp only [fStep, support_map, Set.mem_image] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    simp only [bookUpd]
    set dF' := if c (.inr x) = none then w'.1 :: b.dF else b.dF with hdF'
    have hsub : b.dF.Sublist dF' := by
      rw [hdF']; split_ifs
      · exact List.sublist_cons_self _ _
      · exact List.Sublist.refl _
    obtain ⟨hw1, hst⟩ := hs.st.fStep x hw' (fun hc ↦ by simp [hdF', hc]) hsub.subset
      (fun _ h ↦ h)
    refine ⟨hst, fun y hy' ↦ ?_, fun hf ↦ ?_⟩
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · exact hw1
      · exact hsub.subset (hs.hist y hy')
    · simp only [Bool.or_eq_true] at hf ⊢
      rcases hf with hf | hd
      · rcases hs.flag hf with h1 | h1
        · exact Or.inl (b0_mono hsub (List.Sublist.refl _) h1)
        · exact Or.inr (Or.inl h1)
      · by_cases hadm : Admissible iv NF b.hist x
        · exact Or.inl (b0_mono hsub (List.Sublist.refl _)
            (b0_of_disagree P hNF hs.st hs.hist hadm hd))
        · exact Or.inr (Or.inr (by simpa using hadm))

end Setting

end Common
end

end

-- Common/TwoOracle/Bound.lean
section

@[expose] public section

/-!
# The two-oracle model: the disagreement bound

Under the duplex discipline the violation flag stays down (`viol_false`); each fresh draw has a
uniform capacity, which collides with the at most `q` earlier capacities with probability at most
`q / |C|` (`prEvent_b0_le`). So the worlds disagree with probability at most `q² / |C|`
(`prEvent_disagree_le`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## The violation flag -/

theorem bookUpd_hist_viol (NF : (Dg × E) → Prop) [DecidablePred NF]
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (ht : ∀ x, t ≠ .inr (.inr (.inr x)))
    (s : FState Msg Dg E C) (a) (b : Book (SpState Dg E C)) :
    (bookUpd P iv NF t s a b).hist = b.hist ∧ (bookUpd P iv NF t s a b).viol = b.viol := by
  rcases t with n | m | (x | y) | x
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp only [bookUpd]; split_ifs <;> exact ⟨rfl, rfl⟩
  · simp only [bookUpd]; split_ifs <;> exact ⟨rfl, rfl⟩
  · exact absurd rfl (ht x)

/-- **Under the duplex discipline the violation flag stays down.** -/
theorem viol_false (NF : (Dg × E) → Prop) [DecidablePred NF] {α : Type}
    (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α) (hist : List (SpState Dg E C))
    (hD : DuplexOK iv NF D hist) (s : FState Msg Dg E C) (b : Book (SpState Dg E C))
    (hb : b.hist = hist) (hv : b.viol = false) :
    ∀ z ∈ support ((simulateQ (aug2 P iv NF) D).run (s, b)), z.2.2.viol = false := by
  induction D using OracleComp.inductionOn generalizing hist s b with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hv
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    rw [aug2, augImpl_run, support_map] at hus
    obtain ⟨w, -, rfl⟩ := hus
    by_cases ht : ∃ x, t = .inr (.inr (.inr x))
    · obtain ⟨x, rfl⟩ := ht
      obtain ⟨hadm, hk⟩ := (duplexOK_query_bind_F iv NF x k hist).mp hD
      refine ih w.1 (w.1 :: hist) (hk w.1) _ _ (by simp [bookUpd, hb]) ?_ z hz
      simp [bookUpd, hv, hb, hadm]
    · push Not at ht
      obtain ⟨h1, h2⟩ := bookUpd_hist_viol P iv NF t ht s w.1 b
      exact ih w.1 hist ((duplexOK_query_bind_other iv NF t ht k hist).mp hD w.1) _ _
        (h1.trans hb) (h2.trans hv) z hz

/-! ## Capacity collisions -/

/-- The number of fresh draws. -/
def bookSize (b : Book (SpState Dg E C)) : ℕ := b.dF.length + b.dI.length

theorem bookSize_bookUpd (NF : (Dg × E) → Prop) [DecidablePred NF]
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C) (a)
    (b : Book (SpState Dg E C)) :
    bookSize (bookUpd P iv NF t s a b) ≤ bookSize b + queryCost2 (Dg := Dg) P t := by
  rcases t with n | m | (x | y) | x
  · simp [bookUpd]
  · simp [bookUpd]
  · simp only [bookUpd, queryCost2]
    split_ifs
    all_goals (simp only [bookSize, List.length_cons]; omega)
  · simp only [bookUpd, queryCost2]
    split_ifs
    all_goals (simp only [bookSize, List.length_cons]; omega)
  · simp only [bookUpd, queryCost2, bookSize]
    split_ifs
    all_goals (try simp only [List.length_cons])
    all_goals omega

theorem length_capsOf (b : Book (SpState Dg E C)) : (capsOf iv b).length = bookSize b + 1 := by
  simp [capsOf, bookSize]

theorem prEvent_cap_ec_le (L : List C) :
    Pr{let ec ← $ᵗ (E × C)}[ec.2 ∈ L] ≤ L.length / (Fintype.card C : ℝ≥0∞) :=
  SampleableType.prEvent_uniformSample_prod_le_of_forall_fst (fun ec : E × C ↦ ec.2 ∈ L)
    fun _ ↦ prEvent_uniform_mem_le L

/-- A direct call's event that needs a fresh `F` answer with a capacity in `L`. -/
theorem prEvent_fStep_le (x : SpState Dg E C) (s : FState Msg Dg E C) (L : List C)
    (g : SpState Dg E C × FState Msg Dg E C → Prop)
    (hg : ∀ z, g z → s.2 (.inr x) = none ∧ z.1.2 ∈ L) :
    Pr{let z ← fStep x s}[g z] ≤ L.length / (Fintype.card C : ℝ≥0∞) := by
  rcases hc : s.2 (.inr x) with _ | v
  · simp only [fStep, roStep_of_none hc, bind_pure_comp, prEvent_map]
    exact (prEvent_mono _ _ (fun u : SpState Dg E C ↦ u.2 ∈ L) fun u hu ↦ (hg _ hu).2).trans
      (prEvent_cap_mem_le L)
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h ↦ absurd (hg z h).1 (by simp [hc])]
    exact zero_le

/-- **A step creates a capacity collision with probability at most its cost times `N / |C|`.** -/
theorem prEvent_b0_step (NF : (Dg × E) → Prop) [DecidablePred NF] (N : ℕ)
    (t : (dSpec2 Msg Dg (SpState Dg E C)).Domain) (s : FState Msg Dg E C × Book (SpState Dg E C))
    (hb : ¬ B0 iv s.2) (hN : bookSize s.2 + queryCost2 (Dg := Dg) P t ≤ N) :
    Pr{let z ← ((aug2 P iv NF) t).run s}[B0 iv z.2.2] ≤
      queryCost2 (Dg := Dg) P t * (N / (Fintype.card C : ℝ≥0∞)) := by
  obtain ⟨⟨σ, c⟩, b⟩ := s
  rw [aug2, augImpl_run, prEvent_map]
  have hL : bookSize b + 1 ≤ N →
      ((capsOf iv b).length : ℝ≥0∞) / (Fintype.card C) ≤ N / (Fintype.card C : ℝ≥0∞) :=
    fun h ↦ by
      gcongr
      rw [length_capsOf]
      exact_mod_cast h
  rcases t with n | m | (x | y) | x
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h ↦ hb (by simpa [bookUpd] using h)]
    exact zero_le
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z _ h ↦ hb (by simpa [bookUpd] using h)]
    exact zero_le
  · simp only [queryCost2, Nat.cast_one, one_mul] at hN ⊢
    replace hL := hL hN
    rw [shadow_perm_run]
    simp only [fwdStep2]
    split
    · next y hy =>
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
      · exact zero_le
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb (by simpa [bookUpd, hy] using h)
    · next hy =>
      split
      · next r β hch =>
        split
        · next m' hm =>
          have hrf : rootedFinal P σ x = true := by simp [rootedFinal, hch, hm]
          refine (prEvent_bind_le_of_forall_le _ _ _ fun w ↦ ?_).trans hL
          rw [bind_pure_comp, prEvent_map]
          refine (prEvent_mono _ _ _ fun ec h ↦ ?_).trans (prEvent_cap_ec_le _)
          simp only [bookUpd, hy, hrf, true_or, and_self, ite_true] at h
          exact cap_mem_of_b0_dF _ hb h
        · next hm =>
          have hrf : rootedFinal P σ x = false := by simp [rootedFinal, hch, hm]
          refine (prEvent_fStep_le x (σ, c) _ _ fun z h ↦ ?_).trans hL
          simp only [bookUpd, hy, hrf, Bool.false_eq_true, false_or, true_and] at h
          split_ifs at h with hc
          · exact ⟨hc, cap_mem_of_b0_dF _ hb h⟩
          · exact absurd h hb
      · next hch =>
        have hrf : rootedFinal P σ x = false := by simp [rootedFinal, hch]
        refine (prEvent_fStep_le x (σ, c) _ _ fun z h ↦ ?_).trans hL
        simp only [bookUpd, hy, hrf, Bool.false_eq_true, false_or, true_and] at h
        split_ifs at h with hc
        · exact ⟨hc, cap_mem_of_b0_dF _ hb h⟩
        · exact absurd h hb
  · simp only [queryCost2, Nat.cast_one, one_mul] at hN ⊢
    replace hL := hL hN
    rw [shadow_perm_run]
    simp only [invStep2]
    split
    · next x' hx =>
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
      · exact zero_le
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb (by simpa [bookUpd, hx] using h)
    · next hx =>
      rw [prEvent_map]
      refine (prEvent_mono _ _ _ fun a h ↦ ?_).trans ((prEvent_cap_mem_le _).trans hL)
      simp only [bookUpd, hx, ite_true] at h
      exact cap_mem_of_b0_dI _ hb h
  · simp only [queryCost2, Nat.cast_one, one_mul] at hN ⊢
    replace hL := hL hN
    rw [shadow_F_run]
    refine (prEvent_fStep_le x (σ, c) _ _ fun z h ↦ ?_).trans hL
    simp only [bookUpd] at h
    split_ifs at h with hc
    · exact ⟨hc, cap_mem_of_b0_dF (b := b) _ hb
        (by simpa [B0, capsOf] using h)⟩
    · exact (hb (by simpa [B0, capsOf] using h)).elim

/-- **Capacity collisions are unlikely**: for a game of cost at most `q`, at most `q² / |C|`. -/
theorem prEvent_b0_le (NF : (Dg × E) → Prop) [DecidablePred NF] {α : Type}
    (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α) (q : ℕ)
    (hD : QueryCostAtMost D (queryCost2 (Dg := Dg) P) q) :
    Pr{let z ← ((simulateQ (aug2 P iv NF) D).run
      ((SimState.init iv, ∅), Book.init))}[B0 iv z.2.2] ≤ q * (q / (Fintype.card C : ℝ≥0∞)) := by
  have h := prEvent_run_bad_le (aug2 P iv NF) (fun s ↦ B0 iv s.2) (fun _ ↦ True)
    (queryCost2 (Dg := Dg) P) (fun s ↦ bookSize s.2) q (q / (Fintype.card C : ℝ≥0∞))
    (fun _ _ _ _ _ ↦ trivial)
    (fun t s _ z hz ↦ by
      rw [aug2, augImpl_run, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact bookSize_bookUpd P iv NF t _ _ _)
    (fun t s _ hb hN ↦ prEvent_b0_step P iv NF q t s hb hN) D q hD
    ((SimState.init iv, ∅), Book.init) trivial (by simp [bookSize, Book.init])
  have h0 : ¬ B0 iv (Book.init : Book (SpState Dg E C)) := by simp [B0, capsOf, Book.init]
  simpa [h0] using h

/-! ## The disagreement bound -/

theorem sInv_init (NF : (Dg × E) → Prop) :
    SInv iv NF (((SimState.init iv : SimState Dg E C), (∅ : HCache Msg Dg (SpState Dg E C))),
      Book.init) := by
  refine ⟨⟨fun x hx ↦ absurd rfl hx, fun x y h ↦ by simp at h, fun p hp ↦ ?_,
    fun p hp ↦ by simp [SimState.init] at hp⟩, fun y hy ↦ by simp [Book.init] at hy,
    fun h ↦ by simp [Book.init] at h⟩
  simp only [SimState.init, List.mem_singleton] at hp
  subst hp
  exact Or.inl rfl

/-- **The worlds disagree with probability at most `q² / |C|`** in a game of cost at most `q`
whose direct calls follow the duplex discipline. -/
theorem prEvent_disagree_le (NF : (Dg × E) → Prop) [DecidablePred NF]
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B) {α : Type}
    (D : OracleComp (dSpec2 Msg Dg (SpState Dg E C)) α) (hD : DuplexOK iv NF D [])
    (q : ℕ) (hq : QueryCostAtMost D (queryCost2 (Dg := Dg) P) q) :
    Pr{let z ← ((simulateQ (aug2 P iv NF) D).run
      ((SimState.init iv, ∅), Book.init))}[z.2.2.flag = true] ≤
      q * (q / (Fintype.card C : ℝ≥0∞)) := by
  refine (prEvent_mono_of_support _ _ _ fun z hz hf ↦ ?_).trans (prEvent_b0_le P iv NF D q hq)
  have hI := simulateQ_run_preserves_inv_of_query (aug2 P iv NF) (SInv iv NF)
    (fun t s hs z hz ↦ sInv_step P hNF t s hs hz) D _ (sInv_init iv NF) z hz
  rcases hI.flag hf with h | h
  · exact h
  · rw [viol_false P iv NF D [] hD _ _ rfl rfl z hz] at h
    exact absurd h Bool.false_ne_true

end Setting

end Common
end

end
