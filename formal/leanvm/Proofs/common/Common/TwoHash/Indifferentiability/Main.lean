module

public import Common.TwoHash.Indifferentiability.Games
public import Common.TwoHash.Indifferentiability.Support
public import Common.Fold

section

@[expose] public section

/-! # Indifferentiability: exact projections between the games

The combined game's ideal side is the visible game once the full view is forgotten
(`map_run_combIdeal`), and the visible game without the sponge's path queries is the simulator
over path values once the hashed messages and the collision flag are forgotten
(`map_run_visImpl_false`). Both are equalities of oracle computations.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The full view's walk makes the queries of `skel`. -/
theorem map_allWalk (used : List (Dg × E) → Bool) (pre : List (Dg × E)) (s : SpState Dg E C)
    (A : PermutationEdges (SpState Dg E C)) (bs : List (Dg × E)) :
    (fun _ ↦ ()) <$> allWalk (Msg := Msg) P used pre s A bs = skel (C := C) P pre bs := by
  induction bs generalizing pre s A with
  | nil => simp [allWalk, skel]
  | cons B bs ih =>
    simp only [allWalk, skel, map_bind]
    refine bind_congr fun v ↦ bind_congr fun u ↦ ?_
    split <;> exact ih _ _ _

/-- One step of the combined game's ideal side, projected to the visible state, is one step of
the visible game with the sponge's path queries. -/
theorem combIdeal_proj (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (cs : CState Dg E C Msg) :
    Prod.map id CState.vis <$> (combIdeal P iv t).run cs = (visImpl P iv true t).run cs.vis := by
  rcases t with n | m | x | y
  · simp [combIdeal, combStep, visImpl, CState.vis]
  · simp only [combIdeal, combStep, combHash, visImpl, StateT.run_map, StateT.run_mk,
      map_bind, map_pure, ite_true]
    rw [← map_allWalk P (usedPath P cs.sim.chains cs.hashed) [] iv cs.all (P.pad m)]
    simp only [bind_map_left]
    rfl
  · simp only [combIdeal, combStep, combFwd, visImpl, StateT.run_map, StateT.run_mk,
      map_bind, map_pure]
    rfl
  · simp only [combIdeal, combStep, combInv, visImpl, StateT.run_map, StateT.run_mk,
      map_bind, map_pure]
    rfl

/-- The combined game's ideal side is the visible game once the full view is forgotten. -/
theorem map_run_combIdeal {α : Type} (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (cs : CState Dg E C Msg) :
    Prod.map id CState.vis <$> (simulateQ (combIdeal P iv) oa).run cs =
      (simulateQ (visImpl P iv true) oa).run cs.vis :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _ (combIdeal_proj P iv) oa cs

/-- One step of the visible game without path queries, projected to the simulator state, is one
step of the simulator over path values. -/
theorem visImpl_false_proj (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (vs : VState Dg E C Msg) :
    Prod.map id Prod.fst <$> (visImpl P iv false t).run vs = (idealTImpl P t).run vs.1 := by
  rcases t with n | m | x | y
  · simp [visImpl, idealTImpl]
  · simp [visImpl, idealTImpl]
  · simp [visImpl, idealTImpl]
  · simp [visImpl, idealTImpl]

/-- The visible game without path queries is the simulator over path values once the hashed
messages and the collision flag are forgotten. -/
theorem map_run_visImpl_false {α : Type} (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (vs : VState Dg E C Msg) :
    Prod.map id Prod.fst <$> (simulateQ (visImpl P iv false) oa).run vs =
      (simulateQ (idealTImpl P) oa).run vs.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _ (visImpl_false_proj P iv) oa vs

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the invariant of the combined game

The combined game's two views answer alike as long as two things have not happened:

* **a visible collision** (`CState.bad`): some simulator draw (a fresh answer, forward or
  inverse) has a capacity already visible (`knownC`): the initial capacity, or a capacity of
  either end of an earlier simulator edge;
* **a hidden collision** (`EC`): the value of a *hidden* path (a prefix of a hashed message's
  padding that the simulator has not rooted) has the capacity of a visible state or of another
  hidden path's value.

`Inv` is the invariant of the combined game: unconditional bookkeeping facts (`Struct`), and,
when neither collision has happened, the agreement facts (`Cons`): the full view is the visible
edges together with the hidden edges (`allMem`), the visible edges are a partial bijection whose
unrooted inputs have no rooted capacity, the rooted capacities are distinct, and no answer has
differed yet.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The simulator's rooted paths, the empty path included. -/
def vPaths (σ : SimState Dg E C) : List (List (Dg × E)) := σ.chains.map Prod.snd

/-- The prefixes of the hashed messages' paddings. -/
def hPaths (hashed : List Msg) : List (List (Dg × E)) :=
  hashed.flatMap fun m ↦ prefixesOf (P.pad m)

/-- A hidden path: a prefix of a hashed message's padding that the simulator has not rooted. -/
def Hidden (vs : VState Dg E C Msg) (β : List (Dg × E)) : Prop :=
  β ∈ hPaths P vs.2.1 ∧ β ∉ vPaths vs.1

/-- The state at the end of a path: `iv` for the empty path, the path's value otherwise. -/
def svC (c : ACache Msg Dg E C) (β : List (Dg × E)) : Option (SpState Dg E C) :=
  if β = [] then some iv else valC P c β

/-- A hidden collision: the value of a hidden path has a visible capacity, or the capacity of
another hidden path's value. -/
def EC (vs : VState Dg E C Msg) (c : ACache Msg Dg E C) : Prop :=
  ∃ β v, Hidden P vs β ∧ valC P c β = some v ∧
    (v.2 ∈ knownC iv vs.1 ∨ ∃ γ w, Hidden P vs γ ∧ γ ≠ β ∧ valC P c γ = some w ∧ w.2 = v.2)

/-- A hidden edge: the sponge's edge into the value of a hidden path. -/
def HiddenEdge (vs : VState Dg E C Msg) (c : ACache Msg Dg E C)
    (e : SpState Dg E C × SpState Dg E C) : Prop :=
  ∃ β B s v, Hidden P vs (β ++ [B]) ∧ svC P iv c β = some s ∧
    valC P c (β ++ [B]) = some v ∧ e = (absorb s B, v)

/-- A rooted simulator edge: from a rooted node to the rooted state of its path. -/
def RootedEdge (σ : SimState Dg E C) (e : SpState Dg E C × SpState Dg E C) : Prop :=
  ∃ s β B, (s, β) ∈ σ.chains ∧ (e.2, β ++ [B]) ∈ σ.chains ∧ e.1 = absorb s B

/-- The edges the full view should hold: the visible ones and the hidden ones. -/
def GEdge (cs : CState Dg E C Msg) (c : ACache Msg Dg E C)
    (e : SpState Dg E C × SpState Dg E C) : Prop :=
  e ∈ cs.sim.edges ∨ HiddenEdge P iv cs.vis c e

/-- The bookkeeping facts of the combined game, which hold unconditionally. -/
structure Struct (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) : Prop where
  root : (iv, []) ∈ cs.sim.chains
  chainVal : ∀ p ∈ cs.sim.chains, svC P iv c p.2 = some p.1
  chainEdge : ∀ p ∈ cs.sim.chains, p.2 ≠ [] → ∃ q ∈ cs.sim.chains, ∃ B,
    p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ cs.sim.edges
  hCached : ∀ β ∈ hPaths P cs.hashed, valC P c β ≠ none

/-- The agreement facts about the simulator's state, while no collision has happened. -/
structure VisCons (σ : SimState Dg E C) : Prop where
  chainCap : (σ.chains.map fun p ↦ p.1.2).Nodup
  vKeys : (σ.edges.map Prod.fst).Nodup
  vVals : (σ.edges.map Prod.snd).Nodup
  vClass : ∀ e ∈ σ.edges, RootedEdge σ e ∨ ∀ p ∈ σ.chains, p.1.2 ≠ e.1.2

/-- The agreement facts of the combined game, while no collision has happened. -/
structure Cons (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) : Prop where
  vis : VisCons cs.sim
  allMem : ∀ e, e ∈ cs.all ↔ GEdge P iv cs c e
  noDiff : cs.diff = false

/-- The invariant of the combined game: `Struct`, and `Cons` until a visible collision
(`CState.bad`) or a hidden collision (`EC`). -/
def Inv (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) : Prop :=
  Struct P iv cs c ∧ (cs.bad = false → ¬ EC P iv cs.vis c → Cons P iv cs c)

/-! ## Lists and lookups -/

omit [DecidableEq E] [DecidableEq C] [DecidableEq Msg] in
/-- A prefix of a padding's prefix is a prefix of the padding, or empty. -/
theorem init_mem_prefixesOf {bs β : List (Dg × E)} {B : Dg × E}
    (h : β ++ [B] ∈ prefixesOf bs) : β = [] ∨ β ∈ prefixesOf bs := by
  simp only [prefixesOf, List.mem_map, List.mem_range] at h ⊢
  obtain ⟨i, hi, hβ⟩ := h
  have hlen := congrArg List.length hβ
  simp only [List.length_take, List.length_append, List.length_singleton] at hlen
  rcases i with _ | i
  · left
    exact List.length_eq_zero_iff.mp (by omega)
  · right
    refine ⟨i, by omega, ?_⟩
    calc bs.take (i + 1) = (bs.take (i + 1 + 1)).take (i + 1) := by
          rw [List.take_take]; congr 1; omega
      _ = (β ++ [B]).take (i + 1) := by rw [hβ]
      _ = β := by rw [List.take_left' (by omega)]

omit [DecidableEq E] [DecidableEq C] [DecidableEq Msg] in
/-- The prefixes of a list are its nonempty `take`s. -/
theorem mem_prefixesOf {bs β : List (Dg × E)} :
    β ∈ prefixesOf bs ↔ ∃ i < bs.length, β = bs.take (i + 1) := by
  simp only [prefixesOf, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- A forward lookup finds the output of a recorded edge whose input is unique. -/
theorem fwdLookup_eq_some_of_mem {A : PermutationEdges (SpState Dg E C)} {x y : SpState Dg E C}
    (h : (x, y) ∈ A) (huniq : ∀ e ∈ A, e.1 = x → e.2 = y) : forwardLookup A x = some y := by
  induction A with
  | nil => simp at h
  | cons e A ih =>
    obtain ⟨a, b⟩ := e
    by_cases hax : a = x
    · subst hax
      simp only [forwardLookup, ↓reduceIte]
      exact congrArg some (huniq (a, b) List.mem_cons_self rfl)
    · simp only [forwardLookup, hax, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm hax
      · exact ih h fun e he ↦ huniq e (List.mem_cons_of_mem _ he)

/-- An inverse lookup finds the input of a recorded edge whose output is unique. -/
theorem invLookup_eq_some_of_mem {A : PermutationEdges (SpState Dg E C)} {x y : SpState Dg E C}
    (h : (x, y) ∈ A) (huniq : ∀ e ∈ A, e.2 = y → e.1 = x) : inverseLookup A y = some x := by
  induction A with
  | nil => simp at h
  | cons e A ih =>
    obtain ⟨a, b⟩ := e
    by_cases hby : b = y
    · subst hby
      simp only [inverseLookup, ↓reduceIte]
      exact congrArg some (huniq (a, b) List.mem_cons_self rfl)
    · simp only [inverseLookup, hby, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hby
      · exact ih h fun e he ↦ huniq e (List.mem_cons_of_mem _ he)

/-- The rooted state of `chainOf` is a chain with the node's capacity. -/
theorem _root_.Common.chainOf_some {VC : List (SpState Dg E C × List (Dg × E))} {x s : SpState Dg E C}
    {β : List (Dg × E)} (h : chainOf VC x = some (s, β)) : (s, β) ∈ VC ∧ s.2 = x.2 := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2⟩

/-- Without a `chainOf`, no chain has the node's capacity. -/
theorem chainOf_none {VC : List (SpState Dg E C × List (Dg × E))} {x : SpState Dg E C}
    (h : chainOf VC x = none) : ∀ p ∈ VC, p.1.2 ≠ x.2 := by
  intro p hp hpx
  have := List.find?_eq_none.mp h p hp
  simp [hpx] at this

/-! ## Visible capacities -/

/-- Membership in the visible capacities. -/
theorem mem_knownC {σ : SimState Dg E C} {k : C} :
    k ∈ knownC iv σ ↔ k = iv.2 ∨ ∃ e ∈ σ.edges, k = e.1.2 ∨ k = e.2.2 := by
  simp [knownC]

theorem iv_mem_knownC (σ : SimState Dg E C) : iv.2 ∈ knownC iv σ :=
  (mem_knownC iv).mpr (Or.inl rfl)

theorem fst_mem_knownC {σ : SimState Dg E C} {e : SpState Dg E C × SpState Dg E C}
    (he : e ∈ σ.edges) : e.1.2 ∈ knownC iv σ :=
  (mem_knownC iv).mpr (Or.inr ⟨e, he, Or.inl rfl⟩)

theorem snd_mem_knownC {σ : SimState Dg E C} {e : SpState Dg E C × SpState Dg E C}
    (he : e ∈ σ.edges) : e.2.2 ∈ knownC iv σ :=
  (mem_knownC iv).mpr (Or.inr ⟨e, he, Or.inr rfl⟩)

/-- Visible capacities after recording an edge. -/
theorem mem_knownC_cons {σ : SimState Dg E C} {x y : SpState Dg E C}
    {VC : List (SpState Dg E C × List (Dg × E))} {k : C} :
    k ∈ knownC iv ⟨(x, y) :: σ.edges, VC⟩ ↔ k ∈ knownC iv σ ∨ k = x.2 ∨ k = y.2 := by
  simp only [mem_knownC, List.mem_cons]
  constructor
  · rintro (h | ⟨e, he | he, h⟩)
    · exact Or.inl (Or.inl h)
    · subst he; exact Or.inr h
    · exact Or.inl (Or.inr ⟨e, he, h⟩)
  · rintro ((h | ⟨e, he, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inr he, h⟩
    · exact Or.inr ⟨(x, y), Or.inl rfl, h⟩

/-- A rooted state's capacity is visible. -/
theorem chain_cap_mem_knownC {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hS : Struct P iv cs c) {p : SpState Dg E C × List (Dg × E)} (hp : p ∈ cs.sim.chains) :
    p.1.2 ∈ knownC iv cs.sim := by
  by_cases h : p.2 = []
  · have := hS.chainVal p hp
    simp only [svC, h, ↓reduceIte, Option.some.injEq] at this
    rw [← this]; exact iv_mem_knownC iv _
  · obtain ⟨q, -, B, -, he⟩ := hS.chainEdge p hp h
    exact snd_mem_knownC iv he

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: consequences of the invariant

Without collisions, the states at the end of the rooted and hidden paths have distinct
capacities (`sv_cap_inj`), so distinct paths have distinct sponge nodes (`node_inj`), and the
edges the full view should hold form a partial bijection (`gEdge_fst_inj`, `gEdge_snd_inj`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- A path the analysis keeps track of: rooted by the simulator, or hidden. -/
def KnownPath (cs : CState Dg E C Msg) (β : List (Dg × E)) : Prop :=
  β ∈ vPaths cs.sim ∨ Hidden P cs.vis β

variable {P iv} {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}

omit [DecidableEq E] [DecidableEq C] [DecidableEq Msg] in
/-- Prefixes of paddings are nonempty. -/
theorem ne_nil_of_mem_prefixesOf {bs β : List (Dg × E)} (h : β ∈ prefixesOf bs) : β ≠ [] := by
  rw [mem_prefixesOf] at h
  obtain ⟨i, hi, rfl⟩ := h
  rcases bs with _ | ⟨b, bs⟩
  · simp at hi
  · simp

theorem ne_nil_of_mem_hPaths {L : List Msg} {β : List (Dg × E)} (h : β ∈ hPaths P L) :
    β ≠ [] := by
  simp only [hPaths, List.mem_flatMap] at h
  obtain ⟨m, -, h⟩ := h
  exact ne_nil_of_mem_prefixesOf h

/-- The state at the end of a nonempty path is its value. -/
theorem svC_of_ne_nil {β : List (Dg × E)} (h : β ≠ []) : svC P iv c β = valC P c β := by
  simp [svC, h]

/-- The state at the end of a hidden path is its value. -/
theorem svC_of_hidden {β : List (Dg × E)} (h : Hidden P cs.vis β) :
    svC P iv c β = valC P c β := svC_of_ne_nil (ne_nil_of_mem_hPaths h.1)

/-- The prefixes of hashed messages are closed under dropping the last block. -/
theorem hPaths_init {L : List Msg} {β : List (Dg × E)} {B : Dg × E}
    (h : β ++ [B] ∈ hPaths P L) : β = [] ∨ β ∈ hPaths P L := by
  simp only [hPaths, List.mem_flatMap] at h ⊢
  obtain ⟨m, hm, h⟩ := h
  rcases init_mem_prefixesOf h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, h⟩

/-- A rooted path has its rooted state. -/
theorem exists_chain_of_mem_vPaths {β : List (Dg × E)} (h : β ∈ vPaths cs.sim) :
    ∃ s, (s, β) ∈ cs.sim.chains := by
  simp only [vPaths, List.mem_map] at h
  obtain ⟨⟨s, β'⟩, hp, rfl⟩ := h
  exact ⟨s, hp⟩

/-- The empty path is rooted. -/
theorem nil_mem_vPaths (hS : Struct P iv cs c) : ([] : List (Dg × E)) ∈ vPaths cs.sim :=
  List.mem_map.mpr ⟨(iv, []), hS.root, rfl⟩

/-- Known paths are closed under dropping the last block. -/
theorem knownPath_init (hS : Struct P iv cs c) {β : List (Dg × E)} {B : Dg × E}
    (h : KnownPath P cs (β ++ [B])) : KnownPath P cs β := by
  rcases h with h | h
  · obtain ⟨v, hv⟩ := exists_chain_of_mem_vPaths h
    obtain ⟨q, hq, B', hβ, -⟩ := hS.chainEdge _ hv (by simp)
    have : β = q.2 := (List.append_inj' hβ rfl).1
    exact Or.inl (List.mem_map.mpr ⟨q, hq, this.symm⟩)
  · rcases hPaths_init h.1 with h' | h'
    · subst h'; exact Or.inl (nil_mem_vPaths hS)
    · by_cases hv : β ∈ vPaths cs.sim
      · exact Or.inl hv
      · exact Or.inr ⟨h', hv⟩

/-- Rooted states with the same capacity are the same chain. -/
theorem chain_eq_of_cap (hC : VisCons cs.sim) {p q : SpState Dg E C × List (Dg × E)}
    (hp : p ∈ cs.sim.chains) (hq : q ∈ cs.sim.chains) (h : p.1.2 = q.1.2) : p = q :=
  List.inj_on_of_nodup_map hC.chainCap hp hq h

/-- Rooted states with the same path are the same chain. -/
theorem chain_eq_of_path (hS : Struct P iv cs c) (hC : VisCons cs.sim)
    {p q : SpState Dg E C × List (Dg × E)} (hp : p ∈ cs.sim.chains) (hq : q ∈ cs.sim.chains)
    (h : p.2 = q.2) : p = q := by
  have h1 := hS.chainVal p hp
  have h2 := hS.chainVal q hq
  rw [h] at h1
  rw [h1] at h2
  exact chain_eq_of_cap hC hp hq (by rw [Option.some.inj h2])

/-- Without collisions, the end states of distinct known paths have distinct capacities. -/
theorem sv_cap_inj (hS : Struct P iv cs c) (hC : VisCons cs.sim) (hEC : ¬ EC P iv cs.vis c)
    {β γ : List (Dg × E)} {s s' : SpState Dg E C} (hβ : KnownPath P cs β)
    (hγ : KnownPath P cs γ) (hs : svC P iv c β = some s) (hs' : svC P iv c γ = some s')
    (h : s.2 = s'.2) : β = γ := by
  have hid_vis : ∀ {β γ : List (Dg × E)} {s s' : SpState Dg E C}, Hidden P cs.vis β →
      γ ∈ vPaths cs.sim → svC P iv c β = some s → svC P iv c γ = some s' → s.2 = s'.2 →
      False := by
    intro β γ s s' hβ hγ hs hs' h
    obtain ⟨t, ht⟩ := exists_chain_of_mem_vPaths hγ
    have := hS.chainVal _ ht
    rw [hs'] at this
    obtain rfl := Option.some.inj this
    refine hEC ⟨β, s, hβ, (svC_of_hidden hβ) ▸ hs, Or.inl ?_⟩
    rw [h]
    exact chain_cap_mem_knownC P iv hS ht
  rcases hβ with hβ | hβ <;> rcases hγ with hγ | hγ
  · obtain ⟨t, ht⟩ := exists_chain_of_mem_vPaths hβ
    obtain ⟨t', ht'⟩ := exists_chain_of_mem_vPaths hγ
    have e1 := hS.chainVal _ ht
    have e2 := hS.chainVal _ ht'
    simp only at e1 e2
    rw [hs] at e1; rw [hs'] at e2
    obtain rfl := Option.some.inj e1
    obtain rfl := Option.some.inj e2
    have := chain_eq_of_cap hC ht ht' h
    simp only [Prod.mk.injEq] at this
    exact this.2
  · exact (hid_vis hγ hβ hs' hs h.symm).elim
  · exact (hid_vis hβ hγ hs hs' h).elim
  · by_contra hne
    refine hEC ⟨β, s, hβ, (svC_of_hidden hβ) ▸ hs, Or.inr ⟨γ, s', hγ, Ne.symm hne,
      (svC_of_hidden hγ) ▸ hs', h.symm⟩⟩

/-- Without collisions, distinct known paths have distinct sponge nodes. -/
theorem node_inj (hS : Struct P iv cs c) (hC : VisCons cs.sim) (hEC : ¬ EC P iv cs.vis c)
    {β γ : List (Dg × E)} {B B' : Dg × E} {s s' : SpState Dg E C}
    (hβ : KnownPath P cs (β ++ [B])) (hγ : KnownPath P cs (γ ++ [B']))
    (hs : svC P iv c β = some s) (hs' : svC P iv c γ = some s')
    (h : absorb s B = absorb s' B') : β = γ ∧ B = B' := by
  have hcap : s.2 = s'.2 := by
    have := congrArg Prod.snd h
    simpa using this
  have hβγ := sv_cap_inj hS hC hEC (knownPath_init hS hβ) (knownPath_init hS hγ) hs hs' hcap
  subst hβγ
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  exact ⟨rfl, absorb_injective s h⟩

/-- A rooted simulator edge is the edge into the value of its rooted path. -/
theorem rootedEdge_spec (hS : Struct P iv cs c) {e : SpState Dg E C × SpState Dg E C}
    (h : RootedEdge cs.sim e) :
    ∃ β B s, (β ++ [B]) ∈ vPaths cs.sim ∧ svC P iv c β = some s ∧
      valC P c (β ++ [B]) = some e.2 ∧ e.1 = absorb s B := by
  obtain ⟨s, β, B, hs, hv, he⟩ := h
  refine ⟨β, B, s, List.mem_map.mpr ⟨_, hv, rfl⟩, hS.chainVal _ hs, ?_, he⟩
  have := hS.chainVal _ hv
  simpa [svC] using this

/-- An unrooted simulator edge's input is no node of a known path. -/
theorem unrooted_ne_node (hS : Struct P iv cs c) (hEC : ¬ EC P iv cs.vis c)
    {e : SpState Dg E C × SpState Dg E C} (he : e ∈ cs.sim.edges)
    (hun : ∀ p ∈ cs.sim.chains, p.1.2 ≠ e.1.2) {β : List (Dg × E)} {B : Dg × E}
    {s : SpState Dg E C} (hβ : KnownPath P cs β) (hs : svC P iv c β = some s) :
    e.1 ≠ absorb s B := by
  intro hx
  have hcap : e.1.2 = s.2 := by rw [hx]; rfl
  rcases hβ with hβ | hβ
  · obtain ⟨t, ht⟩ := exists_chain_of_mem_vPaths hβ
    have := hS.chainVal _ ht
    rw [hs] at this
    obtain rfl := Option.some.inj this
    exact hun _ ht hcap.symm
  · refine hEC ⟨β, s, hβ, (svC_of_hidden hβ) ▸ hs, Or.inl ?_⟩
    rw [← hcap]
    exact fst_mem_knownC iv he

/-- A hidden value has no visible capacity. -/
theorem hidden_cap_notMem (hEC : ¬ EC P iv cs.vis c) {β : List (Dg × E)}
    {v : SpState Dg E C} (hβ : Hidden P cs.vis β) (hv : valC P c β = some v) :
    v.2 ∉ knownC iv cs.sim := fun h ↦ hEC ⟨β, v, hβ, hv, Or.inl h⟩

/-- The edges the full view should hold have distinct inputs. -/
theorem gEdge_fst_inj (hS : Struct P iv cs c) (hC : VisCons cs.sim) (hEC : ¬ EC P iv cs.vis c)
    {e e' : SpState Dg E C × SpState Dg E C} (he : GEdge P iv cs c e)
    (he' : GEdge P iv cs c e') (h : e.1 = e'.1) : e = e' := by
  have node_eq : ∀ {β β' : List (Dg × E)} {B B' : Dg × E} {s s' v v' : SpState Dg E C},
      KnownPath P cs (β ++ [B]) → KnownPath P cs (β' ++ [B']) →
      svC P iv c β = some s → svC P iv c β' = some s' →
      valC P c (β ++ [B]) = some v → valC P c (β' ++ [B']) = some v' →
      absorb s B = absorb s' B' → v = v' := by
    intro β β' B B' s s' v v' hk hk' hs hs' hv hv' hx
    obtain ⟨rfl, rfl⟩ := node_inj hS hC hEC hk hk' hs hs' hx
    rw [hv] at hv'
    exact Option.some.inj hv'
  rcases he with he | ⟨β, B, s, v, hβ, hs, hv, rfl⟩ <;>
    rcases he' with he' | ⟨β', B', s', v', hβ', hs', hv', rfl⟩
  · exact List.inj_on_of_nodup_map hC.vKeys he he' h
  · rcases hC.vClass e he with hr | hun
    · obtain ⟨γ, G, t, hγ, ht, hv₀, hx⟩ := rootedEdge_spec hS hr
      obtain ⟨rfl, rfl⟩ := node_inj hS hC hEC (Or.inl hγ) (Or.inr hβ') ht hs' (hx ▸ h)
      exact absurd hγ hβ'.2
    · exact absurd h (unrooted_ne_node hS hEC he hun (knownPath_init hS (Or.inr hβ')) hs')
  · rcases hC.vClass e' he' with hr | hun
    · obtain ⟨γ, G, t, hγ, ht, hv₀, hx⟩ := rootedEdge_spec hS hr
      obtain ⟨rfl, rfl⟩ := node_inj hS hC hEC (Or.inl hγ) (Or.inr hβ) ht hs (hx ▸ h.symm)
      exact absurd hγ hβ.2
    · exact absurd h.symm (unrooted_ne_node hS hEC he' hun (knownPath_init hS (Or.inr hβ)) hs)
  · obtain ⟨rfl, rfl⟩ := node_inj hS hC hEC (Or.inr hβ) (Or.inr hβ') hs hs' h
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    rw [hv] at hv'
    obtain rfl := Option.some.inj hv'
    rfl

/-- The edges the full view should hold have distinct outputs. -/
theorem gEdge_snd_inj (hS : Struct P iv cs c) (hC : VisCons cs.sim) (hEC : ¬ EC P iv cs.vis c)
    {e e' : SpState Dg E C × SpState Dg E C} (he : GEdge P iv cs c e)
    (he' : GEdge P iv cs c e') (h : e.2 = e'.2) : e = e' := by
  rcases he with he | ⟨β, B, s, v, hβ, hs, hv, rfl⟩ <;>
    rcases he' with he' | ⟨β', B', s', v', hβ', hs', hv', rfl⟩
  · exact List.inj_on_of_nodup_map hC.vVals he he' h
  · have hk := snd_mem_knownC iv he
    simp only at h
    rw [h] at hk
    exact absurd hk (hidden_cap_notMem hEC hβ' hv')
  · have hk := snd_mem_knownC iv he'
    simp only at h
    rw [← h] at hk
    exact absurd hk (hidden_cap_notMem hEC hβ hv)
  · simp only at h
    subst h
    have hp := sv_cap_inj hS hC hEC (Or.inr hβ) (Or.inr hβ')
      ((svC_of_hidden hβ).trans hv) ((svC_of_hidden hβ').trans hv') rfl
    obtain ⟨rfl, hBB⟩ := List.append_inj' hp rfl
    obtain rfl : B = B' := List.singleton_inj.mp hBB
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    rfl

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the forward step keeps the invariant

A forward query `π x` of the combined game keeps `Inv`, and while no collision happens, the full
view's answer is the simulator's (`inv_combFwd`). Three cases: `x` is a recorded simulator
input; `x` is a fresh rooted node, whose path is hidden (the distinguisher reaches a node the
sponge has already been through) or new; `x` is a fresh unrooted node.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  {P : Padding Msg (Dg × E)} [P.Lawful] {iv : SpState Dg E C}

/-! ## Monotonicity -/

/-- States at the ends of paths stay put as the cache grows. -/
theorem svC_mono {c c' : ACache Msg Dg E C} (h : c ≤ c') {β : List (Dg × E)}
    {s : SpState Dg E C} (hs : svC P iv c β = some s) : svC P iv c' β = some s := by
  unfold svC at hs ⊢
  split at hs
  · simp_all
  · simp only [*, ite_false]
    exact valC_mono P h hs

/-- Hidden edges persist when hidden paths persist and the cache grows. -/
theorem hiddenEdge_mono {vs vs' : VState Dg E C Msg} {c c' : ACache Msg Dg E C} (hc : c ≤ c')
    (hH : ∀ β, Hidden P vs β → Hidden P vs' β) {e : SpState Dg E C × SpState Dg E C}
    (he : HiddenEdge P iv vs c e) : HiddenEdge P iv vs' c' e := by
  obtain ⟨β, B, s, v, hβ, hs, hv, rfl⟩ := he
  exact ⟨β, B, s, v, hH _ hβ, svC_mono hc hs, valC_mono P hc hv, rfl⟩

/-- A known path's end state is cached. -/
theorem svC_known {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (hS : Struct P iv cs c)
    {β : List (Dg × E)} (h : KnownPath P cs β) : ∃ s, svC P iv c β = some s := by
  rcases h with h | h
  · obtain ⟨s, hs⟩ := exists_chain_of_mem_vPaths h
    exact ⟨s, hS.chainVal _ hs⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hS.hCached β h.1)
    exact ⟨v, (svC_of_hidden h).trans hv⟩

/-- The value of a path cached before a step is the value after. -/
theorem valC_eq_of_le {c c' : ACache Msg Dg E C} (h : c ≤ c') {β : List (Dg × E)}
    {v v' : SpState Dg E C} (hv : valC P c β = some v) (hv' : valC P c' β = some v') :
    v = v' := by
  rw [valC_mono P h hv] at hv'; exact Option.some.inj hv'

/-- The end state of a path cached before a step is the end state after. -/
theorem svC_eq_of_le {c c' : ACache Msg Dg E C} (h : c ≤ c') {β : List (Dg × E)}
    {v v' : SpState Dg E C} (hv : svC P iv c β = some v) (hv' : svC P iv c' β = some v') :
    v = v' := by
  rw [svC_mono h hv] at hv'; exact Option.some.inj hv'

/-! ## Lookups in the full view -/

/-- The full view answers a forward query with the edge it should hold. -/
theorem fwdLookup_all {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hS : Struct P iv cs c) (hC : Cons P iv cs c) (hEC : ¬ EC P iv cs.vis c)
    {x y : SpState Dg E C} (h : GEdge P iv cs c (x, y)) : forwardLookup cs.all x = some y :=
  fwdLookup_eq_some_of_mem ((hC.allMem _).mpr h) fun e he hex ↦ by
    have := gEdge_fst_inj hS hC.vis hEC ((hC.allMem e).mp he) h hex
    rw [this]

/-- The full view answers an inverse query with the edge it should hold. -/
theorem invLookup_all {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hS : Struct P iv cs c) (hC : Cons P iv cs c) (hEC : ¬ EC P iv cs.vis c)
    {x y : SpState Dg E C} (h : GEdge P iv cs c (x, y)) : inverseLookup cs.all y = some x :=
  invLookup_eq_some_of_mem ((hC.allMem _).mpr h) fun e he hey ↦ by
    have := gEdge_snd_inj hS hC.vis hEC ((hC.allMem e).mp he) h hey
    rw [this]

/-- The full view has no forward answer where it should hold no edge. -/
theorem fwdLookup_all_none {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hC : Cons P iv cs c) {x : SpState Dg E C} (h : ∀ y, ¬ GEdge P iv cs c (x, y)) :
    forwardLookup cs.all x = none := by
  rw [fwdLookup_eq_none_iff]
  intro hx
  obtain ⟨⟨x', y⟩, he, rfl⟩ := List.mem_map.mp hx
  exact h y ((hC.allMem _).mp he)

/-- The full view has no inverse answer where it should hold no edge. -/
theorem invLookup_all_none {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hC : Cons P iv cs c) {y : SpState Dg E C} (h : ∀ x, ¬ GEdge P iv cs c (x, y)) :
    inverseLookup cs.all y = none := by
  rw [invLookup_eq_none_iff]
  intro hy
  obtain ⟨⟨x, y'⟩, he, rfl⟩ := List.mem_map.mp hy
  exact h x ((hC.allMem _).mp he)

/-! ## The visible state after a new edge -/

/-- Recording a fresh simulator edge whose answer has no visible capacity keeps the simulator's
state consistent, given how the edge is classified. -/
theorem visCons_cons {σ : SimState Dg E C} (hV : VisCons σ) {x y : SpState Dg E C}
    {VC : List (SpState Dg E C × List (Dg × E))}
    (hx : x ∉ σ.edges.map Prod.fst) (hy : y ∉ σ.edges.map Prod.snd)
    (hVC : VC = σ.chains ∨ ∃ β, VC = (y, β) :: σ.chains ∧ y.2 ∉ σ.chains.map fun p ↦ p.1.2)
    (hnew : RootedEdge ⟨(x, y) :: σ.edges, VC⟩ (x, y) ∨ ∀ p ∈ VC, p.1.2 ≠ x.2)
    (hold : ∀ e ∈ σ.edges, ∀ p ∈ VC, p ∉ σ.chains → p.1.2 ≠ e.1.2) :
    VisCons ⟨(x, y) :: σ.edges, VC⟩ := by
  have hsub : ∀ p ∈ σ.chains, p ∈ VC := by
    rcases hVC with rfl | ⟨β, rfl, -⟩
    · exact fun p hp ↦ hp
    · exact fun p hp ↦ List.mem_cons_of_mem _ hp
  refine ⟨?_, List.nodup_cons.mpr ⟨hx, hV.vKeys⟩, List.nodup_cons.mpr ⟨hy, hV.vVals⟩, ?_⟩
  · rcases hVC with rfl | ⟨β, rfl, hcap⟩
    · exact hV.chainCap
    · exact List.nodup_cons.mpr ⟨hcap, hV.chainCap⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hnew
    · rcases hV.vClass e he with ⟨s, β, B, hs, hb, h⟩ | hun
      · exact Or.inl ⟨s, β, B, hsub _ hs, hsub _ hb, h⟩
      · refine Or.inr fun p hp ↦ ?_
        by_cases hpo : p ∈ σ.chains
        · exact hun p hpo
        · exact hold e he p hp hpo

/-- `Struct` only reads the simulator's state and the hashed messages. -/
theorem Struct.of_eq {cs cs' : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (h : Struct P iv cs c) (h1 : cs'.sim = cs.sim) (h2 : cs'.hashed = cs.hashed) :
    Struct P iv cs' c := by
  obtain ⟨a, b, d, e⟩ := h
  exact ⟨h1 ▸ a, h1 ▸ b, h1 ▸ d, h2 ▸ e⟩

/-! ## The three cases -/

variable (u : SpState Dg E C)

/-- **Recorded input.** -/
theorem inv_fwd_recorded {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hI : Inv P iv cs c) {x y : SpState Dg E C} (hy : forwardLookup cs.sim.edges x = some y) :
    Inv P iv (fwdOut P iv cs x u (y, cs.sim, none)).2 c := by
  obtain ⟨hS, hcond⟩ := hI
  refine ⟨hS.of_eq rfl rfl, fun hbad hEC ↦ ?_⟩
  simp only [fwdOut, hy, Option.isNone_some, Bool.false_and, Bool.or_false] at hbad hEC ⊢
  have hC := hcond hbad hEC
  have hxy : GEdge P iv cs c (x, y) := Or.inl (mem_of_fwdLookup_eq_some hy)
  have hA := fwdLookup_all hS hC hEC hxy
  simp only [hA]
  refine ⟨hC.vis, hC.allMem, ?_⟩
  simp [hC.noDiff]

/-- **Fresh unrooted node.** -/
theorem inv_fwd_unrooted {cs : CState Dg E C Msg} {c : ACache Msg Dg E C}
    (hI : Inv P iv cs c) {x : SpState Dg E C} (hy : forwardLookup cs.sim.edges x = none)
    (hch : chainOf cs.sim.chains x = none) :
    Inv P iv (fwdOut P iv cs x u (u, ⟨(x, u) :: cs.sim.edges, cs.sim.chains⟩, none)).2 c := by
  obtain ⟨hS, hcond⟩ := hI
  set cs' := (fwdOut P iv cs x u (u, ⟨(x, u) :: cs.sim.edges, cs.sim.chains⟩, none)).2 with hcs'
  have hsim : cs'.sim = ⟨(x, u) :: cs.sim.edges, cs.sim.chains⟩ := rfl
  have hhashed : cs'.hashed = cs.hashed := rfl
  have hvP : vPaths cs'.sim = vPaths cs.sim := rfl
  have hHid : ∀ β, Hidden P cs'.vis β ↔ Hidden P cs.vis β := fun β ↦ Iff.rfl
  have hS' : Struct P iv cs' c :=
    ⟨hS.root, hS.chainVal, fun p hp hne ↦ by
      obtain ⟨q, hq, B, h1, h2⟩ := hS.chainEdge p hp hne
      exact ⟨q, hq, B, h1, List.mem_cons_of_mem _ h2⟩, hS.hCached⟩
  refine ⟨hS', fun hbad hEC' ↦ ?_⟩
  have hbad0 : cs.bad = false ∧ u.2 ∉ knownC iv cs.sim := by
    simpa [hcs', fwdOut, hy] using hbad
  have hEC : ¬ EC P iv cs.vis c := by
    rintro ⟨β, v, hβ, hv, h⟩
    refine hEC' ⟨β, v, (hHid β).mpr hβ, hv, ?_⟩
    rcases h with h | ⟨γ, w, hγ, hne, hw, hwv⟩
    · exact Or.inl ((mem_knownC_cons iv).mpr (Or.inl h))
    · exact Or.inr ⟨γ, w, (hHid γ).mpr hγ, hne, hw, hwv⟩
  have hC := hcond hbad0.1 hEC
  have hnoG : ∀ y, ¬ GEdge P iv cs c (x, y) := by
    rintro y (h | ⟨β, B, s, v, hβ, hs, hv, hxy⟩)
    · exact (fwdLookup_eq_none_iff.mp hy) (List.mem_map.mpr ⟨(x, y), h, rfl⟩)
    · simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      rcases knownPath_init hS (Or.inr hβ) with hk | hk
      · obtain ⟨t, ht⟩ := exists_chain_of_mem_vPaths hk
        have := hS.chainVal _ ht
        rw [hs] at this
        obtain rfl := Option.some.inj this
        exact chainOf_none hch _ ht rfl
      · refine hEC' ⟨β, s, (hHid β).mpr hk, (svC_of_hidden hk) ▸ hs, Or.inl ?_⟩
        exact (mem_knownC_cons iv).mpr (Or.inr (Or.inl rfl))
  have hA := fwdLookup_all_none hC hnoG
  have hcap : ∀ p ∈ cs.sim.chains, p.1.2 ∈ knownC iv cs.sim := fun p hp ↦
    chain_cap_mem_knownC P iv hS hp
  refine ⟨?_, fun e ↦ ?_, ?_⟩
  · exact visCons_cons hC.vis (fwdLookup_eq_none_iff.mp hy)
      (fun h ↦ by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact hbad0.2 (snd_mem_knownC iv he))
      (Or.inl rfl) (Or.inr (chainOf_none hch)) (fun e _ p hp hpo ↦ absurd hp hpo)
  · simp only [hcs', fwdOut, hA, GEdge, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl (Or.inl rfl)
      · rcases (hC.allMem e).mp h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr ((hC.allMem e).mpr (Or.inl h))
      · exact Or.inr ((hC.allMem e).mpr (Or.inr h))
  · simp [hcs', fwdOut, hA, hC.noDiff]

/-- Hidden edges after a step were hidden edges before, when hidden paths after were hidden
before and the cache grew. -/
theorem hiddenEdge_back {cs : CState Dg E C Msg} {vs' : VState Dg E C Msg}
    {c c' : ACache Msg Dg E C} (hS : Struct P iv cs c) (hc : c ≤ c')
    (hH : ∀ δ, Hidden P vs' δ → Hidden P cs.vis δ) {e : SpState Dg E C × SpState Dg E C}
    (he : HiddenEdge P iv vs' c' e) : HiddenEdge P iv cs.vis c e := by
  obtain ⟨γ, G, t, w, hδ, ht, hw, rfl⟩ := he
  have hδ0 := hH _ hδ
  obtain ⟨w₀, hw₀⟩ := Option.ne_none_iff_exists'.mp (hS.hCached _ hδ0.1)
  obtain ⟨t₀, ht₀⟩ := svC_known hS (knownPath_init hS (Or.inr hδ0))
  obtain rfl := valC_eq_of_le hc hw₀ hw
  obtain rfl := svC_eq_of_le hc ht₀ ht
  exact ⟨γ, G, t₀, w₀, hδ0, ht₀, hw₀, rfl⟩

/-- **Fresh rooted node.** -/
theorem inv_fwd_rooted {cs : CState Dg E C Msg} {c c' : ACache Msg Dg E C}
    (hI : Inv P iv cs c) {x s v : SpState Dg E C} {β : List (Dg × E)}
    (hy : forwardLookup cs.sim.edges x = none) (hch : chainOf cs.sim.chains x = some (s, β))
    (hv : (v, c') ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      (val P (β ++ [blockTo s x]))).run c)) :
    Inv P iv (fwdOut P iv cs x u (v, ⟨(x, v) :: cs.sim.edges,
      (v, β ++ [blockTo s x]) :: cs.sim.chains⟩, some (β ++ [blockTo s x], v))).2 c' := by
  obtain ⟨hS, hcond⟩ := hI
  obtain ⟨hsβ, hsx⟩ := chainOf_some hch
  set B := blockTo s x with hB
  have hxB : absorb s B = x := absorb_blockTo hsx
  obtain ⟨hcc, hvv, -⟩ := val_support P (β ++ [B]) c hv
  simp only at hcc hvv
  set cs' := (fwdOut P iv cs x u (v, ⟨(x, v) :: cs.sim.edges,
    (v, β ++ [B]) :: cs.sim.chains⟩, some (β ++ [B], v))).2 with hcs'
  have hsim : cs'.sim = ⟨(x, v) :: cs.sim.edges, (v, β ++ [B]) :: cs.sim.chains⟩ := rfl
  have hhashed : cs'.hashed = cs.hashed := rfl
  have hvP : vPaths cs'.sim = (β ++ [B]) :: vPaths cs.sim := rfl
  have hne : β ++ [B] ≠ [] := by simp
  have hS' : Struct P iv cs' c' := by
    refine ⟨List.mem_cons_of_mem _ hS.root, fun p hp ↦ ?_, fun p hp hpne ↦ ?_,
      fun δ hδ ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · simpa [svC, hne] using hvv
      · exact svC_mono hcc (hS.chainVal p hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨(s, β), List.mem_cons_of_mem _ hsβ, B, rfl, by
          rw [hxB]; exact List.mem_cons_self⟩
      · obtain ⟨q, hq, B', h1, h2⟩ := hS.chainEdge p hp hpne
        exact ⟨q, List.mem_cons_of_mem _ hq, B', h1, List.mem_cons_of_mem _ h2⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (hS.hCached δ hδ)
      rw [valC_mono P hcc hw]; simp
  refine ⟨hS', fun hbad hEC' ↦ ?_⟩
  have hbad0 : cs.bad = false ∧ v.2 ∉ knownC iv cs.sim := by
    simpa [hcs', fwdOut, hy] using hbad
  have hvK' : v.2 ∈ knownC iv cs'.sim :=
    (mem_knownC_cons iv).mpr (Or.inr (Or.inr rfl))
  have hK' : ∀ k, k ∈ knownC iv cs.sim → k ∈ knownC iv cs'.sim := fun k hk ↦
    (mem_knownC_cons iv).mpr (Or.inl hk)
  have hHid' : ∀ δ, Hidden P cs'.vis δ ↔ Hidden P cs.vis δ ∧ δ ≠ β ++ [B] := by
    intro δ
    simp only [Hidden, CState.vis, hhashed, hvP, List.mem_cons, not_or]
    tauto
  have hEC : ¬ EC P iv cs.vis c := by
    rintro ⟨β₀, v₀, hβ₀, hv₀, h⟩
    have hv₀' := valC_mono P hcc hv₀
    by_cases h0 : β₀ = β ++ [B]
    · subst h0
      obtain rfl := valC_eq_of_le hcc hv₀ hvv
      rcases h with h | ⟨γ, w, hγ, hγne, hw, hwv⟩
      · exact hbad0.2 h
      · refine hEC' ⟨γ, w, (hHid' γ).mpr ⟨hγ, hγne⟩, valC_mono P hcc hw, Or.inl ?_⟩
        rw [hwv]; exact hvK'
    · refine hEC' ⟨β₀, v₀, (hHid' β₀).mpr ⟨hβ₀, h0⟩, hv₀', ?_⟩
      rcases h with h | ⟨γ, w, hγ, hγne, hw, hwv⟩
      · exact Or.inl (hK' _ h)
      · by_cases hγ0 : γ = β ++ [B]
        · subst hγ0
          obtain rfl := valC_eq_of_le hcc hw hvv
          exact Or.inl (hwv ▸ hvK')
        · exact Or.inr ⟨γ, w, (hHid' γ).mpr ⟨hγ, hγ0⟩, hγne, valC_mono P hcc hw, hwv⟩
  have hC := hcond hbad0.1 hEC
  have hnotV : β ++ [B] ∉ vPaths cs.sim := by
    intro h
    obtain ⟨v₀, hv₀⟩ := exists_chain_of_mem_vPaths h
    obtain ⟨q, hq, B', h1, h2⟩ := hS.chainEdge _ hv₀ hne
    obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
    obtain rfl : B = B' := List.singleton_inj.mp h4
    have := chain_eq_of_path hS hC.vis hq hsβ h3.symm
    subst this
    exact (fwdLookup_eq_none_iff.mp hy) (List.mem_map.mpr ⟨_, h2, by simp [hxB]⟩)
  have hcap : ∀ p ∈ cs.sim.chains, p.1.2 ∈ knownC iv cs.sim := fun p hp ↦
    chain_cap_mem_knownC P iv hS hp
  have hvis : VisCons cs'.sim :=
    visCons_cons hC.vis (fwdLookup_eq_none_iff.mp hy)
      (fun h ↦ by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact hbad0.2 (snd_mem_knownC iv he))
      (Or.inr ⟨β ++ [B], rfl, fun h ↦ by
        obtain ⟨p, hp, hpv⟩ := List.mem_map.mp h
        exact hbad0.2 (hpv ▸ hcap p hp)⟩)
      (Or.inl ⟨s, β, B, List.mem_cons_of_mem _ hsβ, List.mem_cons_self, hxB.symm⟩)
      (fun e he p hp hpo ↦ by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact fun h ↦ hbad0.2 (h ▸ fst_mem_knownC iv he)
        · exact absurd hp hpo)
  have hHE : ∀ e, HiddenEdge P iv cs'.vis c' e ↔
      HiddenEdge P iv cs.vis c e ∧ e ≠ (x, v) := by
    intro e
    constructor
    · intro he
      refine ⟨hiddenEdge_back hS hcc (fun δ hδ ↦ ((hHid' δ).mp hδ).1) he, ?_⟩
      rintro rfl
      obtain ⟨γ, G, t, w, hδ, ht, hw, hxe⟩ := he
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨hxe, rfl⟩ := hxe
      have hδ0 := (hHid' _).mp hδ
      obtain ⟨t₀, ht₀⟩ := svC_known hS (knownPath_init hS (Or.inr hδ0.1))
      obtain rfl := svC_eq_of_le hcc ht₀ ht
      have hk : KnownPath P cs (γ ++ [G]) := Or.inr hδ0.1
      have htx : t₀.2 = x.2 := by rw [hxe]; rfl
      have := sv_cap_inj hS hC.vis hEC (knownPath_init hS hk) (Or.inl (List.mem_map.mpr
        ⟨_, hsβ, rfl⟩)) ht₀ (hS.chainVal _ hsβ) (by simp only; rw [htx, hsx])
      subst this
      rw [hS.chainVal _ hsβ] at ht₀
      obtain rfl := Option.some.inj ht₀
      obtain rfl := absorb_injective s (hxe.symm.trans hxB.symm)
      exact hδ0.2 rfl
    · rintro ⟨he, hne'⟩
      obtain ⟨γ, G, t, w, hδ, ht, hw, rfl⟩ := he
      refine ⟨γ, G, t, w, (hHid' _).mpr ⟨hδ, ?_⟩, svC_mono hcc ht, valC_mono P hcc hw, rfl⟩
      intro hδB
      obtain ⟨rfl, hGB⟩ := List.append_inj' hδB rfl
      obtain rfl : G = B := List.singleton_inj.mp hGB
      rw [hS.chainVal _ hsβ] at ht
      obtain rfl := Option.some.inj ht
      obtain rfl := valC_eq_of_le hcc hw hvv
      exact hne' (by rw [hxB])
  have hxv_eq : ∀ w, HiddenEdge P iv cs.vis c (x, w) → Hidden P cs.vis (β ++ [B]) := by
    rintro w ⟨γ, G, t, w', hδ, ht, hw, hxe⟩
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hxe, rfl⟩ := hxe
    obtain ⟨t₀, ht₀⟩ := svC_known hS (knownPath_init hS (Or.inr hδ))
    rw [ht] at ht₀
    obtain rfl := Option.some.inj ht₀
    have htx : t.2 = x.2 := by rw [hxe]; rfl
    have := sv_cap_inj hS hC.vis hEC (knownPath_init hS (Or.inr hδ)) (Or.inl (List.mem_map.mpr
      ⟨_, hsβ, rfl⟩)) ht (hS.chainVal _ hsβ) (by simp only; rw [htx, hsx])
    subst this
    have hts : t = s := Option.some.inj (ht.symm.trans (hS.chainVal _ hsβ))
    have hGB : absorb s G = absorb s B := by rw [hxB, ← hts]; exact hxe.symm
    rw [absorb_injective s hGB] at hδ
    exact hδ
  by_cases hH : β ++ [B] ∈ hPaths P cs.hashed
  · -- the distinguisher reaches a node of a hashed path: the full view already holds it
    have hHB : Hidden P cs.vis (β ++ [B]) := ⟨hH, hnotV⟩
    obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp (hS.hCached _ hH)
    obtain rfl := valC_eq_of_le hcc hv₀ hvv
    have hG : GEdge P iv cs c (x, v₀) :=
      Or.inr ⟨β, B, s, v₀, hHB, hS.chainVal _ hsβ, hv₀, by rw [hxB]⟩
    have hA := fwdLookup_all hS hC hEC hG
    have hall' : cs'.all = cs.all := by simp [hcs', fwdOut, hA]
    refine ⟨hvis, fun e ↦ ?_, ?_⟩
    · show e ∈ cs'.all ↔ e ∈ cs'.sim.edges ∨ HiddenEdge P iv cs'.vis c' e
      rw [hall', hHE e, hC.allMem e, hsim]
      simp only [GEdge, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases hex : e = (x, v₀)
          · exact Or.inl (Or.inl hex)
          · exact Or.inr ⟨h, hex⟩
      · rintro ((rfl | h) | ⟨h, -⟩)
        · exact hG
        · exact Or.inl h
        · exact Or.inr h
    · simp [hcs', fwdOut, hA, hC.noDiff]
  · -- the path is not hidden: neither view holds the node
    have hnoG : ∀ y, ¬ GEdge P iv cs c (x, y) := by
      rintro y (h | h)
      · exact (fwdLookup_eq_none_iff.mp hy) (List.mem_map.mpr ⟨(x, y), h, rfl⟩)
      · exact hH (hxv_eq y h).1
    have hA := fwdLookup_all_none hC hnoG
    have hU : usedPath P cs.sim.chains cs.hashed (β ++ [B]) = false := by
      simp only [usedPath, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
      refine ⟨hnotV, fun m hm hmem ↦ hH ?_⟩
      simp only [decide_eq_true_eq] at hmem
      exact List.mem_flatMap.mpr ⟨m, hm, hmem⟩
    have hall' : cs'.all = (x, v) :: cs.all := by simp [hcs', fwdOut, hA, hU]
    refine ⟨hvis, fun e ↦ ?_, ?_⟩
    · show e ∈ cs'.all ↔ e ∈ cs'.sim.edges ∨ HiddenEdge P iv cs'.vis c' e
      rw [hall', hHE e, hsim]
      simp only [List.mem_cons]
      rw [hC.allMem e]
      constructor
      · rintro (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨h, fun hex ↦ hH (hxv_eq v (hex ▸ h)).1⟩
      · rintro ((rfl | h) | ⟨h, -⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · simp [hcs', fwdOut, hA, hU, hC.noDiff]

omit u in
/-- The forward step keeps the invariant. -/
theorem inv_combFwd {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (hI : Inv P iv cs c)
    (x : SpState Dg E C)
    {z : ((SpState Dg E C × SpState Dg E C) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((combFwd P iv x).run cs)).run c)) : Inv P iv z.1.2 z.2 := by
  obtain ⟨u, r, hr, hz1⟩ := combFwd_support P iv x cs c hz
  rw [hz1]
  rcases visFwd_support P x u cs.sim c hr with ⟨y, hy, hrz⟩ | ⟨s, β, hy, hch, hv, hrz⟩ |
      ⟨hy, hch, hrz⟩
  · simp only [Prod.mk.injEq] at hrz
    obtain ⟨rfl, hc⟩ := hrz
    rw [hc]
    exact inv_fwd_recorded u hI hy
  · simp only at hrz hv
    rw [hrz]
    exact inv_fwd_rooted u hI hy hch hv
  · simp only [Prod.mk.injEq] at hrz
    obtain ⟨rfl, hc⟩ := hrz
    rw [hc]
    exact inv_fwd_unrooted u hI hy hch

/-- The inverse step keeps the invariant. -/
theorem inv_invOut {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (hI : Inv P iv cs c)
    (y : SpState Dg E C) : Inv P iv (invOut iv cs y u).2 c := by
  obtain ⟨hS, hcond⟩ := hI
  rcases hx : inverseLookup cs.sim.edges y with _ | x
  · -- a fresh inverse query
    set cs' := (invOut iv cs y u).2 with hcs'
    have hsim : cs'.sim = ⟨(u, y) :: cs.sim.edges, cs.sim.chains⟩ := by
      simp [hcs', invOut, visInv, hx]
    have hhashed : cs'.hashed = cs.hashed := rfl
    have hHid : ∀ β, Hidden P cs'.vis β ↔ Hidden P cs.vis β := by
      intro β; simp [Hidden, CState.vis, hsim, hhashed, vPaths]
    have hS' : Struct P iv cs' c := by
      refine ⟨?_, ?_, fun p hp hne ↦ ?_, hhashed ▸ hS.hCached⟩
      · rw [hsim]; exact hS.root
      · rw [hsim]; exact hS.chainVal
      · rw [hsim] at hp ⊢
        obtain ⟨q, hq, B, h1, h2⟩ := hS.chainEdge p hp hne
        exact ⟨q, hq, B, h1, List.mem_cons_of_mem _ h2⟩
    refine ⟨hS', fun hbad hEC' ↦ ?_⟩
    have hbad0 : cs.bad = false ∧ u.2 ∉ knownC iv cs.sim := by
      simpa [hcs', invOut, hx] using hbad
    have hK' : ∀ k, k ∈ knownC iv cs.sim → k ∈ knownC iv cs'.sim := fun k hk ↦ by
      rw [hsim]; exact (mem_knownC_cons iv).mpr (Or.inl hk)
    have hEC : ¬ EC P iv cs.vis c := by
      rintro ⟨β, v, hβ, hv, h⟩
      refine hEC' ⟨β, v, (hHid β).mpr hβ, hv, ?_⟩
      rcases h with h | ⟨γ, w, hγ, hne, hw, hwv⟩
      · exact Or.inl (hK' _ h)
      · exact Or.inr ⟨γ, w, (hHid γ).mpr hγ, hne, hw, hwv⟩
    have hC := hcond hbad0.1 hEC
    have hnoG : ∀ x, ¬ GEdge P iv cs c (x, y) := by
      rintro x (h | ⟨β, B, s, v, hβ, hs, hv, hxy⟩)
      · exact (invLookup_eq_none_iff.mp hx) (List.mem_map.mpr ⟨(x, y), h, rfl⟩)
      · simp only [Prod.mk.injEq] at hxy
        obtain ⟨-, rfl⟩ := hxy
        refine hEC' ⟨β ++ [B], y, (hHid _).mpr hβ, hv, Or.inl ?_⟩
        show y.2 ∈ knownC iv cs'.sim
        rw [hsim]
        exact (mem_knownC_cons iv).mpr (Or.inr (Or.inr rfl))
    have hA := invLookup_all_none hC hnoG
    have hall' : cs'.all = (u, y) :: cs.all := by simp [hcs', invOut, hA]
    have hcap : ∀ p ∈ cs.sim.chains, p.1.2 ∈ knownC iv cs.sim := fun p hp ↦
      chain_cap_mem_knownC P iv hS hp
    refine ⟨?_, fun e ↦ ?_, ?_⟩
    · rw [hsim]
      exact visCons_cons hC.vis
        (fun h ↦ by
          obtain ⟨e, he, he'⟩ := List.mem_map.mp h
          exact hbad0.2 (he' ▸ fst_mem_knownC iv he))
        (invLookup_eq_none_iff.mp hx) (Or.inl rfl)
        (Or.inr fun p hp h ↦ hbad0.2 (h ▸ hcap p hp)) (fun e _ p hp hpo ↦ absurd hp hpo)
    · show e ∈ cs'.all ↔ e ∈ cs'.sim.edges ∨ HiddenEdge P iv cs'.vis c e
      have hHE : ∀ e, HiddenEdge P iv cs'.vis c e ↔ HiddenEdge P iv cs.vis c e := by
        intro e
        simp only [HiddenEdge, hHid]
      rw [hall', hHE e, hsim]
      simp only [List.mem_cons]
      rw [hC.allMem e]
      simp only [GEdge]
      tauto
    · simp [hcs', invOut, hA, hx, hC.noDiff, visInv]
  · -- a recorded inverse query
    refine ⟨hS.of_eq (by simp [invOut, visInv, hx]) rfl, fun hbad hEC ↦ ?_⟩
    simp only [invOut, visInv, hx, Option.isNone_some, Bool.false_and, Bool.or_false]
      at hbad hEC ⊢
    have hC := hcond hbad hEC
    have hG : GEdge P iv cs c (x, y) := Or.inl (mem_of_invLookup_eq_some hx)
    have hA := invLookup_all hS hC hEC hG
    simp only [hA]
    refine ⟨hC.vis, hC.allMem, ?_⟩
    simp [hC.noDiff]

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the hash step keeps the invariant

A hash query `H m` of the combined game keeps `Inv`: while no collision happens, the full view's
walk along the padded message goes through the values of its padded prefixes, so the digests it
reads back for the messages of `P.outs m` are the random oracle's (`inv_combHash`). The walk is analysed through `detWalk_spec`: when the
target edge set is a partial function containing the walk's nodes, the walk follows exactly
these nodes.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  {P : Padding Msg (Dg × E)} [P.Lawful] {iv : SpState Dg E C}

/-- The state reached after `i` blocks of `bs` from `s`, reading path values from `vf`. -/
def walkState (vf : List (Dg × E) → SpState Dg E C) (pre : List (Dg × E)) (s : SpState Dg E C)
    (bs : List (Dg × E)) (i : ℕ) : SpState Dg E C :=
  if i = 0 then s else vf (pre ++ bs.take i)

/-- One block further along the walk. -/
theorem walkState_cons (vf : List (Dg × E) → SpState Dg E C) (pre : List (Dg × E))
    (s y : SpState Dg E C) (B : Dg × E) (bs : List (Dg × E)) (i : ℕ)
    (hy : y = vf (pre ++ [B])) :
    walkState vf (pre ++ [B]) y bs i = walkState vf pre s (B :: bs) (i + 1) := by
  rcases i with _ | i <;> simp [walkState, hy, List.take_succ_cons]

theorem pathStates_getD (A : PermutationEdges (SpState Dg E C))
    (vf : List (Dg × E) → SpState Dg E C) :
    ∀ (bs pre : List (Dg × E)) (s : SpState Dg E C),
      (∀ i (h : i < bs.length), forwardLookup A (absorb (walkState vf pre s bs i) bs[i]) =
        some (vf (pre ++ bs.take (i + 1)))) →
      ∀ j < bs.length, ∀ d, (pathStates A s bs).getD j d = vf (pre ++ bs.take (j + 1)) := by
  intro bs
  induction bs with
  | nil => intro pre s _ j hj; simp at hj
  | cons B bs ih =>
    intro pre s h j hj d
    have h0 := h 0 (by simp)
    simp only [walkState, ↓reduceIte, List.getElem_cons_zero, List.take_succ_cons,
      List.take_zero] at h0
    simp only [pathStates, h0]
    rcases j with _ | j
    · simp
    · have := ih (pre ++ [B]) (vf (pre ++ [B])) (fun i hi ↦ by
        have := h (i + 1) (by simp; omega)
        rw [walkState_cons vf pre s _ B bs i rfl]
        simpa [List.take_succ_cons] using this) j (by simpa using hj) d
      simpa [List.take_succ_cons] using this

omit [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E] [DecidableEq Dg] [DecidableEq E]
  [DecidableEq C] [DecidableEq Msg] [Fintype Dg] [Fintype E] [Fintype C] [SampleableType Dg]
  [SampleableType E] [SampleableType C] in
theorem map_eq_of_forall₂ {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {l : List α} {ds : List β}, List.Forall₂ R l ds → (∀ a ∈ l, ∀ d, R a d → f a = d) →
      l.map f = ds
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hf => by
    rw [List.map_cons, hf _ List.mem_cons_self _ h,
      map_eq_of_forall₂ t fun a ha d hd ↦ hf a (List.mem_cons_of_mem _ ha) d hd]

/-- If the target edge set `G` is a partial function, holds every recorded edge and every node
edge of the walk, and every used path's node edge is recorded, the walk ends in the value of the
whole path, records only target edges, keeps the recorded edges, and records every node edge. -/
theorem detWalk_spec (used : List (Dg × E) → Bool) (vf : List (Dg × E) → SpState Dg E C)
    (G : SpState Dg E C × SpState Dg E C → Prop)
    (hfun : ∀ x y y', G (x, y) → G (x, y') → y = y') (A₀ : PermutationEdges (SpState Dg E C)) :
    ∀ (bs pre : List (Dg × E)) (s : SpState Dg E C) (A : PermutationEdges (SpState Dg E C))
      (us : List (SpState Dg E C)),
      (∀ e ∈ A, G e) → (∀ e ∈ A₀, e ∈ A) →
      (∀ i (h : i < bs.length),
        G (absorb (walkState vf pre s bs i) bs[i], vf (pre ++ bs.take (i + 1)))) →
      (∀ i (h : i < bs.length), used (pre ++ bs.take (i + 1)) = true →
        (absorb (walkState vf pre s bs i) bs[i], vf (pre ++ bs.take (i + 1))) ∈ A₀) →
      (detWalk used vf pre s A bs us).1 = (if bs = [] then s else vf (pre ++ bs)) ∧
      (∀ e ∈ (detWalk used vf pre s A bs us).2, G e) ∧
      (∀ e ∈ A, e ∈ (detWalk used vf pre s A bs us).2) ∧
      (∀ i (h : i < bs.length), (absorb (walkState vf pre s bs i) bs[i],
        vf (pre ++ bs.take (i + 1))) ∈ (detWalk used vf pre s A bs us).2) := by
  intro bs
  induction bs with
  | nil =>
    intro pre s A us hA _ _ _
    exact ⟨by simp [detWalk], fun e he ↦ hA e he, fun e he ↦ he, fun i h ↦ absurd h (by simp)⟩
  | cons B bs ih =>
    intro pre s A us hA hA₀ hpath hused
    have h0 := hpath 0 (by simp)
    simp only [walkState, ↓reduceIte, List.getElem_cons_zero, List.take_succ_cons,
      List.take_zero] at h0
    have hpath' : ∀ y, y = vf (pre ++ [B]) → ∀ i (h : i < bs.length),
        G (absorb (walkState vf (pre ++ [B]) y bs i) bs[i],
          vf (pre ++ [B] ++ bs.take (i + 1))) := by
      intro y hy i hi
      have := hpath (i + 1) (by simp; omega)
      rw [walkState_cons vf pre s y B bs i hy]
      simpa [List.take_succ_cons] using this
    have hused' : ∀ y, y = vf (pre ++ [B]) → ∀ i (h : i < bs.length),
        used (pre ++ [B] ++ bs.take (i + 1)) = true →
        (absorb (walkState vf (pre ++ [B]) y bs i) bs[i],
          vf (pre ++ [B] ++ bs.take (i + 1))) ∈ A₀ := by
      intro y hy i hi hu
      have := hused (i + 1) (by simp; omega) (by simpa [List.take_succ_cons] using hu)
      rw [walkState_cons vf pre s y B bs i hy]
      simpa [List.take_succ_cons] using this
    have hlook : ∀ y, forwardLookup A (absorb s B) = some y → y = vf (pre ++ [B]) := by
      intro y hy
      exact hfun _ _ _ (hA _ (mem_of_fwdLookup_eq_some hy)) h0
    have hfirst : ∀ (A' : PermutationEdges (SpState Dg E C)), (absorb s B, vf (pre ++ [B])) ∈ A' →
        ∀ (us' : List (SpState Dg E C)), (∀ e ∈ A', G e) →
        (∀ e ∈ A₀, e ∈ A') → (∀ e ∈ A, e ∈ A') →
        (detWalk used vf (pre ++ [B]) (vf (pre ++ [B])) A' bs us').1 =
            (if B :: bs = [] then s else vf (pre ++ B :: bs)) ∧
          (∀ e ∈ (detWalk used vf (pre ++ [B]) (vf (pre ++ [B])) A' bs us').2, G e) ∧
          (∀ e ∈ A, e ∈ (detWalk used vf (pre ++ [B]) (vf (pre ++ [B])) A' bs us').2) ∧
          (∀ i (h : i < (B :: bs).length), (absorb (walkState vf pre s (B :: bs) i) (B :: bs)[i],
            vf (pre ++ (B :: bs).take (i + 1))) ∈
              (detWalk used vf (pre ++ [B]) (vf (pre ++ [B])) A' bs us').2) := by
      intro A' hmem us' hA' hA₀' hAA'
      obtain ⟨h1, h2, h3, h4⟩ := ih (pre ++ [B]) (vf (pre ++ [B])) A' us' hA' hA₀'
        (hpath' _ rfl) (hused' _ rfl)
      refine ⟨?_, h2, fun e he ↦ h3 e (hAA' e he), fun i hi ↦ ?_⟩
      · rw [h1]
        rcases bs with _ | ⟨b, bs⟩ <;> simp
      · rcases i with _ | i
        · simp only [walkState, ↓reduceIte, List.getElem_cons_zero, List.take_succ_cons,
            List.take_zero]
          exact h3 _ hmem
        · have := h4 i (by simp at hi; omega)
          rw [walkState_cons vf pre s _ B bs i rfl] at this
          simpa [List.take_succ_cons] using this
    simp only [detWalk]
    split
    · next y hy =>
      obtain rfl := hlook y hy
      exact hfirst A (mem_of_fwdLookup_eq_some hy) us.tail hA hA₀ fun _ h ↦ h
    · next hy =>
      have hnu : used (pre ++ [B]) = false := by
        by_contra hu
        have hmem := hA₀ _ (by
          have := hused 0 (by simp) (by simpa using hu)
          simpa [walkState] using this)
        have := fwdLookup_eq_some_of_mem hmem fun e he hex ↦ hfun _ _ _
          (by rw [← hex]; exact hA e he) h0
        rw [hy] at this
        exact absurd this (by simp)
      simp only [hnu, Bool.false_eq_true, ↓reduceIte]
      exact hfirst _ List.mem_cons_self us.tail
        (fun e he ↦ by
          rcases List.mem_cons.mp he with rfl | he
          · exact h0
          · exact hA e he)
        (fun e he ↦ List.mem_cons_of_mem _ (hA₀ e he))
        (fun e he ↦ List.mem_cons_of_mem _ he)

/-- The prefixes of a hashed message's padding, as `take`s. -/
theorem take_succ_eq_append {bs : List (Dg × E)} {i : ℕ} (h : i < bs.length) :
    bs.take (i + 1) = bs.take i ++ [bs[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

/-- The hashed prefixes after hashing `m`. -/
theorem mem_hPaths_cons {L : List Msg} {m : Msg} {β : List (Dg × E)} :
    β ∈ hPaths P (m :: L) ↔ β ∈ prefixesOf (P.pad m) ∨ β ∈ hPaths P L := by
  simp [hPaths]

/-- The hash step keeps the invariant. -/
theorem inv_combHash {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (hI : Inv P iv cs c)
    (m : Msg) {z : ((List Dg × List Dg) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((combHash P iv m).run cs)).run c)) : Inv P iv z.1.2 z.2 := by
  obtain ⟨hS, hcond⟩ := hI
  obtain ⟨w, c₁, ds, hw, hd, hz1⟩ := combHash_support P iv m cs c hz
  obtain ⟨hcc₁, hcached, -, us, hdet⟩ := allWalk_support P _ [] iv cs.all (P.pad m) c hw
  obtain ⟨hc₁c', hd', -⟩ := hAll_support (P.outs m) c₁ hd
  simp only [List.nil_append] at hcached hdet
  set c' := z.2 with hc'
  have hcc' : c ≤ c' := le_trans hcc₁ hc₁c'
  rw [hz1]
  set cs' := (hashOut P iv cs m w ds).2 with hcs'
  have hsim : cs'.sim = cs.sim := rfl
  have hhashed : cs'.hashed = m :: cs.hashed := rfl
  set pm := P.pad m with hpm
  have hpm0 : pm ≠ [] := P.pad_ne_nil m
  set vf : List (Dg × E) → SpState Dg E C := fun β ↦ (valC P c' β).getD iv with hvf
  have hvfc : ∀ i < pm.length, valC P c' (pm.take (i + 1)) = some (vf (pm.take (i + 1))) := by
    intro i hi
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hcached i hi)
    have h' := valC_mono P hc₁c' hv
    rw [h']
    simp [hvf, h']
  have hw_eq : w = detWalk (usedPath P cs.sim.chains cs.hashed) vf [] iv cs.all pm us :=
    hdet vf fun i hi ↦ by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hcached i hi)
      rw [hv]
      have := hvfc i hi
      rw [valC_mono P hc₁c' hv] at this
      exact this
  have hsv : ∀ i ≤ pm.length, svC P iv c' (pm.take i) = some (walkState vf [] iv pm i) := by
    intro i hi
    rcases i with _ | i
    · simp [svC, walkState]
    · rw [svC_of_ne_nil (by simp [List.take_eq_nil_iff, hpm0]), hvfc i (by omega)]
      simp [walkState]
  have hS' : Struct P iv cs' c' := by
    refine ⟨hS.root, fun p hp ↦ svC_mono hcc' (hS.chainVal p hp), hS.chainEdge, fun β hβ ↦ ?_⟩
    rcases mem_hPaths_cons.mp (hhashed ▸ hβ) with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_prefixesOf.mp h
      rw [hvfc i hi]; simp
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hS.hCached β h)
      rw [valC_mono P hcc' hv]; simp
  refine ⟨hS', fun hbad hEC' ↦ ?_⟩
  have hHid : ∀ β, Hidden P cs.vis β → Hidden P cs'.vis β := fun β hβ ↦
    ⟨by rw [show cs'.vis.2.1 = m :: cs.hashed from rfl]; exact mem_hPaths_cons.mpr (Or.inr hβ.1),
      hβ.2⟩
  have hEC : ¬ EC P iv cs.vis c := by
    rintro ⟨β, v, hβ, hv, h⟩
    refine hEC' ⟨β, v, hHid β hβ, valC_mono P hcc' hv, ?_⟩
    rcases h with h | ⟨γ, w', hγ, hne, hw', hwv⟩
    · exact Or.inl h
    · exact Or.inr ⟨γ, w', hHid γ hγ, hne, valC_mono P hcc' hw', hwv⟩
  have hC := hcond hbad hEC
  have hV' : VisCons cs'.sim := hC.vis
  set G := GEdge P iv cs' c' with hG
  have hGmono : ∀ e, GEdge P iv cs c e → G e := by
    rintro e (h | h)
    · exact Or.inl h
    · exact Or.inr (hiddenEdge_mono hcc' hHid h)
  have hfun : ∀ x y y', G (x, y) → G (x, y') → y = y' := fun x y y' h h' ↦ by
    have := gEdge_fst_inj hS' hV' hEC' h h' rfl
    simp only [Prod.mk.injEq] at this
    exact this.2
  have hvisEdge : ∀ i (hi : i < pm.length), pm.take (i + 1) ∈ vPaths cs.sim →
      (absorb (walkState vf [] iv pm i) pm[i], vf (pm.take (i + 1))) ∈ cs.sim.edges := by
    intro i hi hvis
    obtain ⟨v₀, hv₀⟩ := exists_chain_of_mem_vPaths hvis
    obtain ⟨q, hq, B, h1, h2⟩ := hS.chainEdge _ hv₀ (by simp [List.take_eq_nil_iff, hpm0])
    rw [take_succ_eq_append hi] at h1
    obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
    obtain rfl : pm[i] = B := List.singleton_inj.mp h4
    have hq1 := svC_mono hcc' (hS.chainVal q hq)
    rw [← h3, hsv i (by omega)] at hq1
    have hv1 := svC_mono hcc' (hS.chainVal _ hv₀)
    simp only at hv1
    rw [svC_of_ne_nil (by simp [List.take_eq_nil_iff, hpm0]), hvfc i hi] at hv1
    rw [Option.some.inj hq1, Option.some.inj hv1]
    exact h2
  have hpath : ∀ i (hi : i < pm.length),
      G (absorb (walkState vf [] iv pm i) pm[i], vf ([] ++ pm.take (i + 1))) := by
    intro i hi
    rw [List.nil_append]
    by_cases hvis : pm.take (i + 1) ∈ vPaths cs.sim
    · exact Or.inl (hvisEdge i hi hvis)
    · refine Or.inr ⟨pm.take i, pm[i], _, _,
        ⟨?_, by rw [← take_succ_eq_append hi]; exact hvis⟩, hsv i (by omega), ?_, rfl⟩
      · rw [show cs'.vis.2.1 = m :: cs.hashed from rfl, ← take_succ_eq_append hi]
        exact mem_hPaths_cons.mpr (Or.inl (mem_prefixesOf.mpr ⟨i, hi, rfl⟩))
      · rw [← take_succ_eq_append hi]; exact hvfc i hi
  have hused : ∀ i (hi : i < pm.length),
      usedPath P cs.sim.chains cs.hashed ([] ++ pm.take (i + 1)) = true →
      (absorb (walkState vf [] iv pm i) pm[i], vf ([] ++ pm.take (i + 1))) ∈ cs.all := by
    intro i hi hu
    rw [List.nil_append] at hu ⊢
    by_cases hvis : pm.take (i + 1) ∈ vPaths cs.sim
    · exact (hC.allMem _).mpr (Or.inl (hvisEdge i hi hvis))
    · have hH : pm.take (i + 1) ∈ hPaths P cs.hashed := by
        simp only [usedPath, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hu
        rcases hu with hu | ⟨m', hm', hu⟩
        · exact absurd hu hvis
        · exact List.mem_flatMap.mpr ⟨m', hm', hu⟩
      have hhid : Hidden P cs.vis (pm.take i ++ [pm[i]]) := by
        rw [← take_succ_eq_append hi]; exact ⟨hH, hvis⟩
      obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp (hS.hCached _ hhid.1)
      obtain ⟨s₀, hs₀⟩ := svC_known hS (knownPath_init hS (Or.inr hhid))
      obtain rfl := svC_eq_of_le hcc' hs₀ (hsv i (by omega))
      have := hvfc i hi
      rw [take_succ_eq_append hi] at this
      obtain rfl := valC_eq_of_le hcc' hv₀ this
      refine (hC.allMem _).mpr (Or.inr ⟨pm.take i, pm[i], _, _, hhid, hs₀, hv₀, ?_⟩)
      rw [take_succ_eq_append hi]
  obtain ⟨hw1, hwG, hwA, hwN⟩ := detWalk_spec (usedPath P cs.sim.chains cs.hashed) vf G hfun
    cs.all pm [] iv cs.all us (fun e he ↦ hGmono e ((hC.allMem e).mp he)) (fun _ h ↦ h)
    hpath hused
  rw [← hw_eq] at hw1 hwG hwA hwN
  simp only [hpm0, ↓reduceIte, List.nil_append] at hw1
  have hlook : ∀ i (hi : i < pm.length),
      forwardLookup w.2 (absorb (walkState vf [] iv pm i) pm[i]) =
        some (vf ([] ++ pm.take (i + 1))) := fun i hi ↦
    fwdLookup_eq_some_of_mem (hwN i hi) fun e he hex ↦
      hfun _ _ _ (by rw [← hex]; exact hwG e he) (hwG _ (hwN i hi))
  have hdig : realOuts P iv w.2 m = ds := by
    unfold realOuts readOuts
    refine map_eq_of_forall₂ hd' fun m' hm' d hd ↦ ?_
    have hpre : P.pad m' <+: pm := P.outs_prefix hm'
    have hlen : 0 < (P.pad m').length := List.length_pos_iff.mpr (P.pad_ne_nil m')
    have hle : (P.pad m').length ≤ pm.length := hpre.length_le
    have htake : pm.take ((P.pad m').length - 1 + 1) = P.pad m' := by
      rw [Nat.sub_add_cancel hlen]; exact (List.prefix_iff_eq_take.mp hpre).symm
    rw [pathStates_getD w.2 vf pm [] iv hlook _ (by omega), List.nil_append, htake]
    have hv := hvfc ((P.pad m').length - 1) (by omega)
    rw [htake] at hv
    simp only [valC, P.unpad_pad, hd] at hv
    simp only [Option.bind_some, Option.map_eq_some_iff] at hv
    obtain ⟨t, -, ht⟩ := hv
    rw [← ht]
  refine ⟨hV', fun e ↦ ⟨fun he ↦ hwG e he, fun he ↦ ?_⟩, ?_⟩
  · rcases he with he | ⟨γ, G', t, v, hδ, ht, hv, rfl⟩
    · exact hwA _ ((hC.allMem _).mpr (Or.inl he))
    · rcases mem_hPaths_cons.mp hδ.1 with h | h
      · obtain ⟨i, hi, hγ⟩ := mem_prefixesOf.mp h
        change i < pm.length at hi
        rw [take_succ_eq_append hi] at hγ
        obtain ⟨rfl, hGG⟩ := List.append_inj' hγ rfl
        obtain rfl : G' = pm[i] := List.singleton_inj.mp hGG
        rw [hsv i (by omega)] at ht
        obtain rfl := Option.some.inj ht
        have := hvfc i hi
        rw [take_succ_eq_append hi, hv] at this
        obtain rfl := Option.some.inj this
        have := hwN i hi
        rw [take_succ_eq_append hi] at this
        exact this
      · have hhid : Hidden P cs.vis (γ ++ [G']) := ⟨h, hδ.2⟩
        obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp (hS.hCached _ h)
        obtain ⟨s₀, hs₀⟩ := svC_known hS (knownPath_init hS (Or.inr hhid))
        obtain rfl := svC_eq_of_le hcc' hs₀ ht
        obtain rfl := valC_eq_of_le hcc' hv₀ hv
        exact hwA _ ((hC.allMem _).mpr (Or.inr ⟨γ, G', _, _, hhid, hs₀, hv₀, rfl⟩))
  · simp [hcs', hashOut, hdig, hC.noDiff]

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the invariant holds along every run

Every step of the combined game keeps `Inv` (`inv_combStep`), the initial state satisfies it
(`inv_init`), so every reachable state of the combined game, run in the random oracle model,
satisfies it. In particular, an answer of the full view differs from the simulator's only after a
visible or a hidden collision (`diff_imp_bad_or_EC`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The initial state satisfies the invariant. -/
theorem inv_init : Inv P iv (CState.init iv : CState Dg E C Msg) ∅ := by
  refine ⟨⟨List.mem_singleton_self _, fun p hp ↦ ?_, fun p hp hne ↦ ?_, fun β hβ ↦ ?_⟩,
    fun _ _ ↦ ⟨⟨by simp [CState.init, SimState.init], by simp [CState.init, SimState.init],
      by simp [CState.init, SimState.init], by simp [CState.init, SimState.init]⟩,
      fun e ↦ ?_, rfl⟩⟩
  · simp only [CState.init, SimState.init, List.mem_singleton] at hp
    subst hp; simp [svC]
  · simp only [CState.init, SimState.init, List.mem_singleton] at hp
    subst hp; exact absurd rfl hne
  · simp [CState.init, hPaths] at hβ
  · simp only [CState.init, SimState.init, GEdge, List.not_mem_nil, false_or, false_iff]
    rintro ⟨β, B, s, v, hβ, -⟩
    simp [Hidden, CState.vis, hPaths] at hβ

/-- A coin of the combined game leaves the state and the cache alone. -/
theorem combStep_inl_run (n : ℕ) (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((combStep P iv (.inl n)).run cs)).run c =
      (fun u ↦ (((u, u), cs), c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  have h := unifFwdImpl.simulateQ_run (hashSpec := aSpec Msg Dg E C)
    (unifSpec.query n : ProbComp (Fin (n + 1))) c
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map] at h
  simp only [combStep, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure]
  rw [simulateQ_bind, StateT.run_bind]
  simp [h]

/-- Every step of the combined game keeps the invariant. -/
theorem inv_combStep (t : (dSpec Msg Dg (SpState Dg E C)).Domain) {cs : CState Dg E C Msg}
    {c : ACache Msg Dg E C} (hI : Inv P iv cs c)
    {z : ((_ × _) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((combStep P iv t).run cs)).run c)) : Inv P iv z.1.2 z.2 := by
  rcases t with n | m | x | y
  · rw [combStep_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hI
  · exact inv_combHash hI m hz
  · exact inv_combFwd hI x hz
  · simp only [combStep] at hz
    obtain ⟨u, rfl⟩ := combInv_support iv y cs c hz
    exact inv_invOut u hI y

/-- The folded combined game answering with the simulator. -/
noncomputable abbrev foldIdeal : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (StateT (CState Dg E C Msg × ACache Msg Dg E C) ProbComp) :=
  foldRO (combIdeal P iv)

/-- The folded combined game answering with the full view. -/
noncomputable abbrev foldReal : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (StateT (CState Dg E C Msg × ACache Msg Dg E C) ProbComp) :=
  foldRO (combReal P iv)

/-- The steps of either answer of the combined game reach the states of the combined step. -/
theorem mem_support_fold_comb (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : CState Dg E C Msg × ACache Msg Dg E C) {z}
    (sel : (t : (dSpec Msg Dg (SpState Dg E C)).Domain) →
      (dSpec Msg Dg (SpState Dg E C)).Range t × (dSpec Msg Dg (SpState Dg E C)).Range t →
        (dSpec Msg Dg (SpState Dg E C)).Range t)
    (hz : z ∈ support ((foldRO (fun t ↦ sel t <$> combStep P iv t) t).run s)) :
    ∃ w ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((combStep P iv t).run s.1)).run s.2), z.2 = (w.1.2, w.2) := by
  rw [foldRO_run] at hz
  simp only [StateT.run_map, simulateQ_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', rfl⟩ := hw
  exact ⟨w', hw', rfl⟩

/-- The invariant holds on every reachable state of the folded combined game, with either
answer. -/
theorem inv_fold_step (sel : (t : (dSpec Msg Dg (SpState Dg E C)).Domain) →
      (dSpec Msg Dg (SpState Dg E C)).Range t × (dSpec Msg Dg (SpState Dg E C)).Range t →
        (dSpec Msg Dg (SpState Dg E C)).Range t)
    (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : CState Dg E C Msg × ACache Msg Dg E C) (hs : Inv P iv s.1 s.2)
    {z} (hz : z ∈ support ((foldRO (fun t ↦ sel t <$> combStep P iv t) t).run s)) :
    Inv P iv z.2.1 z.2.2 := by
  obtain ⟨w, hw, hz2⟩ := mem_support_fold_comb P iv t s sel hz
  rw [hz2]
  exact inv_combStep P iv t hs hw

/-- On every reachable state of the folded combined game run from the initial state, a differing
answer implies a visible or a hidden collision. -/
theorem diff_imp_bad_or_EC (sel : (t : (dSpec Msg Dg (SpState Dg E C)).Domain) →
      (dSpec Msg Dg (SpState Dg E C)).Range t × (dSpec Msg Dg (SpState Dg E C)).Range t →
        (dSpec Msg Dg (SpState Dg E C)).Range t) {α : Type}
    (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    {z} (hz : z ∈ support ((simulateQ (foldRO (fun t ↦ sel t <$> combStep P iv t)) oa).run
      ((CState.init iv : CState Dg E C Msg), ∅))) :
    z.2.1.diff = true → z.2.1.bad = true ∨ EC P iv z.2.1.vis z.2.2 := by
  have hI := simulateQ_run_preserves_inv_of_query (spec' := unifSpec) _ (fun s ↦ Inv P iv s.1 s.2)
    (fun t s hs z hz ↦ inv_fold_step P iv sel t s hs hz) oa _ (inv_init P iv) z hz
  intro hdiff
  by_contra h
  push Not at h
  have hC := hI.2 (by simpa using h.1) h.2
  rw [hC.noDiff] at hdiff
  exact Bool.false_ne_true hdiff

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: postponing the sponge's path queries

The visible game with the sponge's path queries (`visImpl P iv true`) and without them
(`visImpl P iv false`) give the same joint distribution of output, visible state and final
random-oracle cache, once both are followed by the *end phase* (`endPhase`): the path queries of
every hashed message, made after the distinguisher stops (`visRun_true_evalDistEq_false`). The
path queries' answers are never used, and random-oracle queries commute
(`run_bind_bind_comm`); after the end phase the postponed queries are cache hits. Without the
path queries, the values of hidden paths are first drawn in the end phase, fresh: this is what
the hidden-collision bound uses.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The end phase, after the distinguisher stops: the path queries of every hashed message. -/
noncomputable def endPhase : List Msg → OracleComp (unifSpec + aSpec Msg Dg E C) Unit
  | [] => pure ()
  | m :: ms => do
    skel (C := C) P [] (P.pad m)
    endPhase ms

/-- The visible game followed by the end phase. -/
noncomputable def visRun (pre : Bool) {α : Type}
    (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) (vs : VState Dg E C Msg) :
    OracleComp (unifSpec + aSpec Msg Dg E C) (α × VState Dg E C Msg) :=
  (simulateQ (visImpl P iv pre) oa).run vs >>= fun z ↦ endPhase P z.2.2.1 >>= fun _ ↦ pure z

/-- The path queries cache the values of all their paths, and keep the cache. -/
theorem skel_support (pre bs : List (Dg × E)) (c : ACache Msg Dg E C)
    {z : Unit × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl (skel (C := C) P pre bs)).run c)) :
    c ≤ z.2 ∧ ∀ i < bs.length, valC P z.2 (pre ++ bs.take (i + 1)) ≠ none := by
  rw [← map_allWalk (Msg := Msg) P (fun _ ↦ false) pre (Classical.arbitrary _) [] bs, simulateQ_map,
    StateT.run_map] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2, -⟩ := allWalk_support P _ pre _ [] bs c hw
  exact ⟨h1, h2⟩

/-- Path queries at cached paths change nothing. -/
theorem skel_run_of_cached (pre bs : List (Dg × E)) (c : ACache Msg Dg E C)
    (h : ∀ i < bs.length, valC P c (pre ++ bs.take (i + 1)) ≠ none) :
    (simulateQ (aSpec Msg Dg E C).romImpl (skel (C := C) P pre bs)).run c =ᵈ
      (pure ((), c) : ProbComp (Unit × ACache Msg Dg E C)) := by
  induction bs generalizing pre with
  | nil => simp [skel]
  | cons B bs ih =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (h 0 (by simp))
    simp only [List.take_succ_cons, List.take_zero] at hv
    simp only [skel, simulateQ_bind, StateT.run_bind, val_run_of_valC P _ c hv, pure_bind,
      drawSt_run, bind_map_left]
    refine (EvalDistEq.bind_right _ fun u ↦ ih (pre ++ [B]) fun i hi ↦ ?_).trans ?_
    · simpa [List.take_succ_cons] using h (i + 1) (by simp; omega)
    · exact EvalDistEq.bind_const _ _

/-- After the end phase, the values of all paths of the hashed messages are cached. -/
theorem endPhase_support (ms : List Msg) (c : ACache Msg Dg E C)
    {z : Unit × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl (endPhase (C := C) P ms)).run c)) :
    c ≤ z.2 ∧ ∀ m ∈ ms, ∀ i < (P.pad m).length, valC P z.2 ((P.pad m).take (i + 1)) ≠ none := by
  induction ms generalizing c with
  | nil =>
    simp only [endPhase, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz; exact ⟨le_rfl, by simp⟩
  | cons m ms ih =>
    simp only [endPhase, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2⟩ := skel_support P [] (P.pad m) c hw
    obtain ⟨h3, h4⟩ := ih w.2 hz
    refine ⟨le_trans h1 h3, fun m' hm' i hi ↦ ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (h2 i hi)
      simp only [List.nil_append] at hv
      rw [valC_mono P h3 hv]; simp
    · exact h4 m' hm' i hi

/-- Hashed messages are never forgotten by the visible game. -/
theorem visImpl_hashed_mono (pre : Bool) {α : Type}
    (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) (vs : VState Dg E C Msg) (m : Msg)
    (hm : m ∈ vs.2.1) {z : α × VState Dg E C Msg}
    (hz : z ∈ support ((simulateQ (visImpl P iv pre) oa).run vs)) : m ∈ z.2.2.1 := by
  refine simulateQ_run_preserves_inv_of_query (spec' := unifSpec + aSpec Msg Dg E C)
    (visImpl P iv pre) (fun vs ↦ m ∈ vs.2.1) (fun t s hs z hz ↦ ?_) oa _ hm z hz
  rcases t with n | m' | x | y
  · simp only [visImpl] at hz
    rw [StateT.run_monadLift] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [visImpl, StateT.run_mk] at hz
    split at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨-, -, d, -, rfl⟩ := hz
      exact List.mem_cons_of_mem _ hs
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, -, rfl⟩ := hz
      exact List.mem_cons_of_mem _ hs
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, r, -, rfl⟩ := hz
    exact hs
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs

/-- An output reachable in the random oracle model is reachable with arbitrary answers. -/
theorem fst_mem_support_of_mem_support_run {β : Type}
    {X : OracleComp (unifSpec + aSpec Msg Dg E C) β} {c : ACache Msg Dg E C}
    {z : β × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl X).run c)) : z.1 ∈ support X :=
  support_simulateQ_run'_subset (aSpec Msg Dg E C).romImpl X c (by
    rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)

/-- The visible game's hash step with path queries is the path queries, then the step without. -/
theorem visImpl_true_hash (m : Msg) (vs : VState Dg E C Msg) :
    (visImpl P iv true (.inr (.inl m))).run vs =
      (skel (C := C) P [] (P.pad m) >>= fun _ ↦ (visImpl P iv false (.inr (.inl m))).run vs) := by
  simp [visImpl]

/-- The visible game's hash step records the message. -/
theorem visImpl_hash_support (pre : Bool) (m : Msg) (vs : VState Dg E C Msg)
    {z : List Dg × VState Dg E C Msg}
    (hz : z ∈ support ((visImpl P iv pre (.inr (.inl m))).run vs)) :
    z.2.2.1 = m :: vs.2.1 := by
  simp only [visImpl, StateT.run_mk] at hz
  split at hz
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨-, -, d, -, rfl⟩ := hz
    rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, -, rfl⟩ := hz
    rfl

/-- A visible-game run with its end phase. -/
theorem visRun_query_bind (pre : Bool) {α : Type}
    (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (k : (dSpec Msg Dg (SpState Dg E C)).Range t → OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (vs : VState Dg E C Msg) :
    visRun P iv pre ((liftM ((dSpec Msg Dg (SpState Dg E C)).query t) :
      OracleComp (dSpec Msg Dg (SpState Dg E C)) _) >>= k) vs =
      ((visImpl P iv pre t).run vs >>= fun p ↦ visRun P iv pre (k p.1) p.2) := by
  simp [visRun, simulateQ_bind, StateT.run_bind, bind_assoc]

/-- With its end phase, the visible game with the sponge's path queries gives the joint
distribution of output, visible state and cache of the visible game without them. -/
theorem visRun_true_evalDistEq_false {α : Type}
    (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl (visRun P iv true oa vs)).run c =ᵈ
      (simulateQ (aSpec Msg Dg E C).romImpl (visRun P iv false oa vs)).run c := by
  induction oa using OracleComp.inductionOn generalizing vs c with
  | pure a => simp [visRun]
  | query_bind t k ih =>
    rw [visRun_query_bind, visRun_query_bind]
    rcases t with n | m | x | y
    · simp only [simulateQ_bind, StateT.run_bind]
      exact EvalDistEq.bind_right _ fun p ↦ ih p.1.1 p.1.2 p.2
    · rw [visImpl_true_hash, bind_assoc]
      set Y := ((visImpl P iv false (.inr (.inl m))).run vs >>= fun p ↦
        visRun P iv false (k p.1) p.2) with hY
      calc (simulateQ (aSpec Msg Dg E C).romImpl (skel (C := C) P [] (P.pad m) >>= fun _ ↦
            (visImpl P iv false (.inr (.inl m))).run vs >>= fun p ↦
              visRun P iv true (k p.1) p.2)).run c
          =ᵈ (simulateQ (aSpec Msg Dg E C).romImpl (skel (C := C) P [] (P.pad m) >>= fun _ ↦
            Y >>= fun r ↦ pure r)).run c := by
            simp only [hY, bind_pure, simulateQ_bind, StateT.run_bind]
            exact EvalDistEq.bind_right _ fun w ↦ EvalDistEq.bind_right _ fun p ↦
              ih p.1.1 p.1.2 p.2
        _ =ᵈ (simulateQ (aSpec Msg Dg E C).romImpl (Y >>= fun r ↦
            skel (C := C) P [] (P.pad m) >>= fun _ ↦ pure r)).run c :=
            run_bind_bind_comm _ Y (fun _ r ↦ pure r) c
        _ =ᵈ (simulateQ (aSpec Msg Dg E C).romImpl Y).run c := by
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
            conv_rhs => rw [← bind_pure ((simulateQ (aSpec Msg Dg E C).romImpl Y).run c)]
            refine EvalDistEq.bind_congr_of_support _ fun z hz ↦ ?_
            have hcached : ∀ i < (P.pad m).length,
                valC P z.2 ([] ++ (P.pad m).take (i + 1)) ≠ none := by
              intro i hi
              simp only [hY, visRun, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
                simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨p, hp, w, hw, e, he, rfl⟩ := hz
              have hpm := visImpl_hash_support P iv false m vs
                (fst_mem_support_of_mem_support_run hp)
              have hwm := visImpl_hashed_mono P iv false (k p.1.1) p.1.2 m
                (by rw [hpm]; exact List.mem_cons_self) (fst_mem_support_of_mem_support_run hw)
              simpa using (endPhase_support P w.1.2.2.1 w.2 he).2 m hwm i hi
            refine (EvalDistEq.bind_left (skel_run_of_cached P [] (P.pad m) z.2 hcached)
              _).trans ?_
            simp
    · simp only [simulateQ_bind, StateT.run_bind]
      exact EvalDistEq.bind_right _ fun p ↦ ih p.1.1 p.1.2 p.2
    · simp only [simulateQ_bind, StateT.run_bind]
      exact EvalDistEq.bind_right _ fun p ↦ ih p.1.1 p.1.2 p.2

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the simulator's path oracle is queried only at rooted paths

Along a run of the simulator over path values (`idealTImpl`, and so of the visible game without
path queries), the path oracle `T` is queried only at the paths of rooted states, each at most
once: `VStruct` records that the rooted paths are distinct, that the `T` cache holds only rooted
paths, and how rooted states hang off each other. So a fresh rooted node's value is a fresh
uniform draw, and so are the hidden paths' values drawn in the end phase.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The bookkeeping of the simulator over path values: rooted paths are distinct, and the path
oracle `T` is cached at rooted paths only. -/
structure VStruct (σ : SimState Dg E C) (c : ACache Msg Dg E C) : Prop where
  root : (iv, []) ∈ σ.chains
  chainVal : ∀ p ∈ σ.chains, svC P iv c p.2 = some p.1
  chainEdge : ∀ p ∈ σ.chains, p.2 ≠ [] → ∃ q ∈ σ.chains, ∃ B,
    p.2 = q.2 ++ [B] ∧ (absorb q.1 B, p.1) ∈ σ.edges
  pathsNodup : (σ.chains.map Prod.snd).Nodup
  tFresh : ∀ β, c (.inr β) ≠ none → β ∈ σ.chains.map Prod.snd

variable {P iv}

/-- A fresh rooted node's path is not yet rooted. -/
theorem rootedPath_notMem {σ : SimState Dg E C} {c : ACache Msg Dg E C}
    (hV : VStruct P iv σ c) {x s : SpState Dg E C} {β : List (Dg × E)}
    (hy : forwardLookup σ.edges x = none) (hch : chainOf σ.chains x = some (s, β)) :
    β ++ [blockTo s x] ∉ σ.chains.map Prod.snd := by
  intro h
  obtain ⟨hsβ, hsx⟩ := chainOf_some hch
  obtain ⟨⟨v₀, β'⟩, hv₀, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, B, h1, h2⟩ := hV.chainEdge _ hv₀ (by simp)
  obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
  obtain rfl := List.singleton_inj.mp h4
  have := List.inj_on_of_nodup_map hV.pathsNodup hq hsβ h3.symm
  subst this
  exact (fwdLookup_eq_none_iff.mp hy) (List.mem_map.mpr ⟨_, h2, by simp [absorb_blockTo hsx]⟩)

/-- The initial state satisfies the bookkeeping. -/
theorem vStruct_init : VStruct P iv (SimState.init iv) (∅ : ACache Msg Dg E C) := by
  refine ⟨List.mem_singleton_self _, fun p hp ↦ ?_, fun p hp hne ↦ ?_, by simp [SimState.init],
    fun β hβ ↦ by simp at hβ⟩
  · simp only [SimState.init, List.mem_singleton] at hp
    subst hp; simp [svC]
  · simp only [SimState.init, List.mem_singleton] at hp
    subst hp; exact absurd rfl hne

/-- The bookkeeping survives a growing cache that adds no path-oracle answer and new edges. -/
theorem VStruct.mono {σ σ' : SimState Dg E C} {c c' : ACache Msg Dg E C}
    (hV : VStruct P iv σ c) (hc : c ≤ c') (hT : ∀ β, c' (.inr β) = c (.inr β))
    (hch : σ'.chains = σ.chains) (hed : ∀ e ∈ σ.edges, e ∈ σ'.edges) :
    VStruct P iv σ' c' := by
  refine ⟨hch ▸ hV.root, fun p hp ↦ svC_mono hc (hV.chainVal p (hch ▸ hp)),
    fun p hp hne ↦ ?_, hch ▸ hV.pathsNodup, fun β hβ ↦ ?_⟩
  · obtain ⟨q, hq, B, h1, h2⟩ := hV.chainEdge p (hch ▸ hp) hne
    exact ⟨q, hch ▸ hq, B, h1, hed _ h2⟩
  · rw [hch]; exact hV.tFresh β (by rwa [← hT β])

/-- **The forward step of the simulator over path values keeps the bookkeeping.** -/
theorem vStruct_visFwd {σ : SimState Dg E C} {c : ACache Msg Dg E C} (hV : VStruct P iv σ c)
    (x u : SpState Dg E C) {z} (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      (visFwd P x u σ)).run c)) : VStruct P iv z.1.2.1 z.2 := by
  rcases visFwd_support P x u σ c hz with ⟨y, hy, rfl⟩ | ⟨s, β, hy, hch, hv, hrz⟩ |
      ⟨hy, hch, rfl⟩
  · exact hV
  · rw [hrz]
    obtain ⟨hsβ, hsx⟩ := chainOf_some hch
    obtain ⟨hcc, hvv, hagree⟩ := val_support P _ c hv
    simp only at hcc hvv hagree
    have hnot := rootedPath_notMem hV hy hch
    refine ⟨List.mem_cons_of_mem _ hV.root, fun p hp ↦ ?_, fun p hp hne ↦ ?_,
      List.nodup_cons.mpr ⟨hnot, hV.pathsNodup⟩, fun γ hγ ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · simpa [svC] using hvv
      · exact svC_mono hcc (hV.chainVal p hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨(s, β), List.mem_cons_of_mem _ hsβ, _, rfl, by
          rw [absorb_blockTo hsx]; exact List.mem_cons_self⟩
      · obtain ⟨q, hq, B, h1, h2⟩ := hV.chainEdge p hp hne
        exact ⟨q, List.mem_cons_of_mem _ hq, B, h1, List.mem_cons_of_mem _ h2⟩
    · by_cases hγβ : γ = β ++ [blockTo s x]
      · subst hγβ; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (hV.tFresh γ ?_)
        rwa [← hagree (.inr γ) (by simpa [ValPt] using hγβ)]
  · exact hV.mono le_rfl (fun _ ↦ rfl) rfl fun e he ↦ List.mem_cons_of_mem _ he

variable (P) in
/-- A coin of the simulator over path values. -/
theorem idealT_inl_run (n : ℕ) (σ : SimState Dg E C) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((idealTImpl P (.inl n)).run σ)).run c =
      (fun u ↦ ((u, σ), c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  have h := unifFwdImpl.simulateQ_run (hashSpec := aSpec Msg Dg E C)
    (unifSpec.query n : ProbComp (Fin (n + 1))) c
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map] at h
  simp only [idealTImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind]
  simp [h]

variable (P) in
/-- A hash query of the simulator over path values. -/
theorem idealT_hash_run (m : Msg) (σ : SimState Dg E C) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((idealTImpl P (.inr (.inl m))).run σ)).run c =
      (fun w ↦ ((w.1, σ), w.2)) <$>
        (simulateQ (aSpec Msg Dg E C).romImpl (hOuts (C := C) P m)).run c := by
  simp only [idealTImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind]
  simp [map_eq_bind_pure_comp]

variable (P) in
/-- An inverse query of the simulator over path values. -/
theorem idealT_inv_run (y : SpState Dg E C) (σ : SimState Dg E C) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((idealTImpl P (.inr (.inr (.inverse y)))).run σ)).run c =
      (fun u ↦ (visInv y u σ, c)) <$> ($ᵗ (SpState Dg E C)) := by
  simp only [idealTImpl, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

variable (P) in
/-- A forward query of the simulator over path values. -/
theorem idealT_fwd_run (x : SpState Dg E C) (σ : SimState Dg E C) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((idealTImpl P (.inr (.inr (.forward x)))).run σ)).run c =
      ($ᵗ (SpState Dg E C)) >>= fun u ↦ (fun w ↦ ((w.1.1, w.1.2.1), w.2)) <$>
        (simulateQ (aSpec Msg Dg E C).romImpl (visFwd P x u σ)).run c := by
  simp only [idealTImpl, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

/-- **Every step of the simulator over path values keeps the bookkeeping.** -/
theorem vStruct_idealT (t : (dSpec Msg Dg (SpState Dg E C)).Domain) {σ : SimState Dg E C}
    {c : ACache Msg Dg E C} (hV : VStruct P iv σ c) {z}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((idealTImpl P t).run σ)).run c)) : VStruct P iv z.1.2 z.2 := by
  rcases t with n | m | x | y
  · rw [idealT_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hV
  · rw [idealT_hash_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨hc, -, hagree⟩ := hAll_support (P.outs m) c hw
    exact hV.mono hc (fun β ↦ hagree _ (by simp)) rfl fun e he ↦ he
  · rw [idealT_fwd_run] at hz
    simp only [mem_support_bind_iff, support_uniformSample, Set.mem_univ, true_and,
      support_map, Set.mem_image] at hz
    obtain ⟨u, w, hw, rfl⟩ := hz
    exact vStruct_visFwd hV x u hw
  · rw [idealT_inv_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    simp only [visInv]
    split
    · exact hV
    · exact hV.mono le_rfl (fun _ ↦ rfl) rfl fun e he ↦ List.mem_cons_of_mem _ he

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the simulator over path values is the simulator

The simulator over path values (`idealTImpl`) draws a rooted node's value from the path oracle
`T`; the simulator (`simulator`) draws it uniformly. Since `T` is queried at most once per path
(`VStruct`), the two agree in distribution once the path oracle's cache is forgotten
(`idealTGame_evalDistEq_idealGame`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common

section RoPart

variable {Msg Dg τ : Type} [DecidableEq Msg] [DecidableEq τ] [SampleableType Dg]
  {O : OracleSpec.{0, 0} τ} [∀ t, SampleableType (O.Range t)]

/-- The random oracle part of a cache of the random oracle and another oracle `O`. -/
def roPart (c : (roSpec Msg Dg + O).QueryCache) : (roSpec Msg Dg).QueryCache :=
  QueryCache.ofFn fun m ↦ c (.inl m)

@[simp] theorem roPart_apply (c : (roSpec Msg Dg + O).QueryCache) (m : Msg) :
    roPart c m = c (.inl m) := rfl

/-- Recording a random-oracle answer commutes with forgetting `O`. -/
theorem roPart_cacheQuery_inl (c : (roSpec Msg Dg + O).QueryCache) (m : Msg) (d : Dg) :
    roPart (c.cacheQuery (.inl m) d) = (roPart c).cacheQuery m d := by
  refine QueryCache.ext fun m' ↦ ?_
  by_cases h : m' = m
  · subst h; simp
  · rw [roPart_apply, QueryCache.cacheQuery_of_ne _ _ (by simpa using h),
      QueryCache.cacheQuery_of_ne _ _ h, roPart_apply]

/-- Recording an answer of `O` is invisible to the random oracle part. -/
theorem roPart_cacheQuery_inr (c : (roSpec Msg Dg + O).QueryCache) (x : τ) (t : O.Range x) :
    roPart (c.cacheQuery (.inr x) t) = roPart c := by
  refine QueryCache.ext fun m' ↦ ?_
  rw [roPart_apply, QueryCache.cacheQuery_of_ne _ _ (by simp), roPart_apply]

/-- A random-oracle step, seen through the random oracle part. -/
theorem roPart_roStep_inl (m : Msg) (c : (roSpec Msg Dg + O).QueryCache) :
    (fun w ↦ (w.1, roPart w.2)) <$> roStep (hs := roSpec Msg Dg + O) (.inl m) c =
      roStep (hs := roSpec Msg Dg) m (roPart c) := by
  rcases h : c (.inl m) with _ | d
  · rw [roStep_of_none h, roStep_of_none (by simpa using h)]
    simp [roPart_cacheQuery_inl]
  · rw [roStep_of_some h, roStep_of_some (by simpa using h)]
    simp

end RoPart

end Common

namespace Common.TwoHash

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The rest of the rate and the capacity of a uniform state are uniform. -/
theorem uniform_rest_evalDistEq {β : Type} (f : E × C → ProbComp β) :
    (($ᵗ (SpState Dg E C)) >>= fun t ↦ f (t.1.2, t.2)) =ᵈ (($ᵗ (E × C)) >>= f) := by
  rw [SampleableType.uniformSample_prod_eq_bind, SampleableType.uniformSample_prod_eq_bind,
    SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_const _ _

/-- A coin of the ideal world. -/
theorem ideal_inl_run (n : ℕ) (σ : SimState Dg E C) (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl ((idealImpl P (.inl n)).run σ)).run c =
      (fun u ↦ ((u, σ), c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [idealImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind, roSim.run_liftM]
  simp

/-- The run of a random-oracle query of the ideal world. -/
theorem ro_run_hq (m : Msg) (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl
      ((roSpec Msg Dg).query m : OracleComp (unifSpec + roSpec Msg Dg) Dg)).run c =
      roStep (hs := roSpec Msg Dg) m c :=
  run_hq (hs := roSpec Msg Dg) m c

omit [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E] [DecidableEq Dg] [DecidableEq E]
  [DecidableEq C] [Fintype Dg] [Fintype E] [Fintype C] [SampleableType E] [SampleableType C] in
theorem roAll_nil : roAll ([] : List Msg) = pure ([] : List Dg) := by
  simp [roAll]

omit [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E] [DecidableEq Dg] [DecidableEq E]
  [DecidableEq C] [Fintype Dg] [Fintype E] [Fintype C] [SampleableType E] [SampleableType C] in
theorem roAll_cons (m : Msg) (ms : List Msg) :
    roAll (Dg := Dg) (m :: ms) = (hq (hs := roSpec Msg Dg) m >>= fun d ↦
      roAll ms >>= fun ds ↦ pure (d :: ds)) := by
  simp [roAll]

omit [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E] [DecidableEq C] [Fintype Dg] [Fintype E]
  [Fintype C] in
theorem roPart_hAll (ms : List Msg) (c : ACache Msg Dg E C) :
    (fun w ↦ (w.1, roPart w.2)) <$>
        (simulateQ (aSpec Msg Dg E C).romImpl (hAll (E := E) (C := C) ms)).run c =
      (simulateQ (roSpec Msg Dg).romImpl (roAll ms)).run (roPart c) := by
  induction ms generalizing c with
  | nil => simp [hAll_nil, roAll_nil]
  | cons m ms ih =>
    simp only [hAll_cons, roAll_cons, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
      StateT.run_pure, map_bind, map_pure]
    rw [← roPart_roStep_inl (O := tSpec Dg E C) m c, bind_map_left]
    refine bind_congr fun w ↦ ?_
    rw [← ih w.2, bind_map_left]

/-- A hash query of the ideal world. -/
theorem ideal_hash_run (m : Msg) (σ : SimState Dg E C) (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl ((idealImpl P (.inr (.inl m))).run σ)).run c =
      (fun w ↦ ((w.1, σ), w.2)) <$>
        (simulateQ (roSpec Msg Dg).romImpl (roOuts (Dg := Dg) P m)).run c := by
  simp only [idealImpl, StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind]
  simp [map_eq_bind_pure_comp]

/-- The simulator's rooted answer for a padded message. -/
theorem rootedAnswer_run_some {β : List (Dg × E)} {m : Msg} (hm : P.unpad β = some m)
    (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl (rootedAnswer (C := C) P β)).run c =
      (roStep (hs := roSpec Msg Dg) m c >>= fun w ↦
        ($ᵗ (E × C)) >>= fun ec ↦ pure (((w.1, ec.1), ec.2), w.2)) := by
  simp only [rootedAnswer, hm]
  rw [simulateQ_bind, StateT.run_bind, ro_run_hq]
  simp [simulateQ_romImpl_liftM_run]

/-- The simulator's rooted answer for a path that pads no message. -/
theorem rootedAnswer_run_none {β : List (Dg × E)} (hm : P.unpad β = none)
    (c : (roSpec Msg Dg).QueryCache) :
    (simulateQ (roSpec Msg Dg).romImpl (rootedAnswer (C := C) P β)).run c =
      (fun y ↦ (y, c)) <$> ($ᵗ (SpState Dg E C)) := by
  simp only [rootedAnswer, hm]
  exact simulateQ_romImpl_liftM_run _ _

/-- The path value of a path whose oracle point is fresh. -/
theorem val_run_fresh_some {β : List (Dg × E)} {m : Msg} (hm : P.unpad β = some m)
    (c : ACache Msg Dg E C) (hβ : c (.inr β) = none) :
    (simulateQ (aSpec Msg Dg E C).romImpl (val P β)).run c =
      (roStep (hs := aSpec Msg Dg E C) (.inl m) c >>= fun w ↦ ($ᵗ (SpState Dg E C)) >>= fun t ↦
        pure (((w.1, t.1.2), t.2), w.2.cacheQuery (.inr β) t)) := by
  simp only [val, hm, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure, StateT.run_pure]
  rcases h : c (.inl m) with _ | d
  · rw [roStep_of_none h]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun d ↦ ?_
    rw [roStep_of_none (by rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]; exact hβ)]
    simp
  · rw [roStep_of_some h]
    simp only [pure_bind]
    rw [roStep_of_none hβ]
    simp

/-- The path value of a path that pads no message, at a fresh oracle point. -/
theorem val_run_fresh_none {β : List (Dg × E)} (hm : P.unpad β = none)
    (c : ACache Msg Dg E C) (hβ : c (.inr β) = none) :
    (simulateQ (aSpec Msg Dg E C).romImpl (val P β)).run c =
      (($ᵗ (SpState Dg E C)) >>= fun t ↦ pure (t, c.cacheQuery (.inr β) t)) := by
  simp only [val, hm, run_hq]
  rw [roStep_of_none hβ]
  rfl

/-- The state projection forgetting the path oracle. -/
def projT (s : SimState Dg E C × ACache Msg Dg E C) :
    SimState Dg E C × (roSpec Msg Dg).QueryCache := (s.1, roPart s.2)

/-- **One step of the simulator over path values is one step of the simulator**, in
distribution, once the path oracle is forgotten. -/
theorem idealT_step_evalDistEq (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (σ : SimState Dg E C) (c : ACache Msg Dg E C) (hV : VStruct P iv σ c) :
    Prod.map id projT <$> ((foldRO (idealTImpl P)) t).run (σ, c) =ᵈ
      ((foldRO (idealImpl P)) t).run (projT (σ, c)) := by
  rw [foldRO_run, foldRO_run]
  rcases t with n | m | x | y
  · rw [idealT_inl_run, ideal_inl_run]
    simp [projT, Functor.map_map]
  · rw [idealT_hash_run, ideal_hash_run, projT, roOuts, hOuts, ← roPart_hAll]
    simp [projT, Functor.map_map]
  · rw [idealT_fwd_run]
    simp only [projT, idealImpl, simulator, StateT.run_mk]
    rcases hy : forwardLookup σ.edges x with _ | y
    · rcases hch : chainOf σ.chains x with _ | ⟨s, β⟩
      · -- a fresh unrooted node
        simp only [visFwd, hy, hch]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run]
        simp [Functor.map_map, projT]
      · -- a fresh rooted node: its path value is fresh
        have hfresh : c (.inr (β ++ [blockTo s x])) = none := by
          by_contra h
          exact rootedPath_notMem hV hy hch (hV.tFresh _ h)
        simp only [visFwd, hy, hch, simulateQ_bind, StateT.run_bind, simulateQ_pure,
          StateT.run_pure]
        rcases hm : P.unpad (β ++ [blockTo s x]) with _ | m
        · rw [val_run_fresh_none P hm c hfresh, rootedAnswer_run_none P hm]
          simp only [bind_assoc, pure_bind, map_bind, map_pure]
          refine (EvalDistEq.bind_const _ _).trans ?_
          simp [roPart_cacheQuery_inr, projT]
        · rw [val_run_fresh_some P hm c hfresh, rootedAnswer_run_some P hm, ← roPart_roStep_inl]
          simp only [bind_assoc, pure_bind, map_bind, map_pure, bind_map_left]
          refine (EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_right _ fun w ↦ ?_)
          simp only [Prod.map_apply, id_eq, projT, roPart_cacheQuery_inr]
          exact uniform_rest_evalDistEq (fun ec ↦ pure ((((w.1, ec.1), ec.2),
            (⟨(x, ((w.1, ec.1), ec.2)) :: σ.edges,
              (((w.1, ec.1), ec.2), β ++ [blockTo s x]) :: σ.chains⟩ : SimState Dg E C),
              roPart w.2)))
    · -- a recorded input
      simp only [visFwd, hy, simulateQ_pure, StateT.run_pure]
      simp only [map_bind, map_pure]
      exact EvalDistEq.bind_const _ _
  · rw [idealT_inv_run]
    simp only [projT, idealImpl, simulator, StateT.run_mk, visInv]
    rcases hx : inverseLookup σ.edges y with _ | x
    · rw [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run]
      simp [Functor.map_map, projT]
    · simp only [simulateQ_pure, StateT.run_pure, Functor.map_map]
      exact EvalDistEq.map_const _ _

/-- **The simulator over path values is the simulator**, on the whole run, once the path
oracle is forgotten. -/
theorem idealT_run_evalDistEq {α : Type} (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    (simulateQ (foldRO (idealTImpl P)) oa).run' (SimState.init iv, ∅) =ᵈ
      (simulateQ (foldRO (idealImpl P)) oa).run' (SimState.init iv, ∅) := by
  have h := run'_simulateQ_evalDistEq_of_inv (foldRO (idealTImpl P)) (foldRO (idealImpl P))
    (fun s ↦ VStruct P iv s.1 s.2) projT
    (fun t s hs z hz ↦ by
      rw [foldRO_run] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact vStruct_idealT t hs hw)
    (fun t s hs ↦ idealT_step_evalDistEq P iv t s.1 s.2 hs) oa (SimState.init iv, ∅)
    vStruct_init
  have h0 : projT ((SimState.init iv : SimState Dg E C), (∅ : ACache Msg Dg E C)) =
      (SimState.init iv, ∅) := by
    simp only [projT, Prod.mk.injEq, true_and]
    exact QueryCache.ext fun m ↦ rfl
  rwa [h0] at h

/-- The simulator over path values, run in the random oracle model, gives the ideal world. -/
theorem idealTGame_evalDistEq_idealGame {α : Type}
    (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    (simulateQ (aSpec Msg Dg E C).romImpl
      ((simulateQ (idealTImpl P) oa).run' (SimState.init iv))).run' ∅ =ᵈ idealGame P iv oa := by
  rw [run'_simulateQ_foldRO, idealGame, run'_simulateQ_foldRO]
  exact idealT_run_evalDistEq P iv oa

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the combined game's real side is the real world over random functions

The combined game answering with its full view (`combReal`) is, once the visible view and the
random oracles' cache are forgotten, the real world over a lazily sampled random function
(`funImpl`): a fresh node of the full view takes either a fresh uniform draw or the value of a
path whose oracle points have never been queried (`UInv`), which is a fresh uniform state too
(`combReal_run_evalDistEq`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The oracle points of the value of `β` have never been queried. -/
def FreshVal (c : ACache Msg Dg E C) (β : List (Dg × E)) : Prop :=
  c (.inr β) = none ∧ ∀ m, P.unpad β = some m → c (.inl m) = none

/-- A uniform digest part replaced by an independent one leaves a uniform state. -/
theorem uniform_digest_evalDistEq :
    (($ᵗ Dg) >>= fun d ↦ ($ᵗ (SpState Dg E C)) >>= fun t ↦
      (pure ((d, t.1.2), t.2) : ProbComp (SpState Dg E C))) =ᵈ ($ᵗ (SpState Dg E C)) := by
  rw [SampleableType.uniformSample_prod_eq_bind (Dg × E) C,
    SampleableType.uniformSample_prod_eq_bind Dg E]
  simp only [bind_assoc, pure_bind]
  refine (EvalDistEq.bind_right _ fun d ↦ EvalDistEq.bind_const _ _).trans ?_
  exact EvalDistEq.rfl

/-- **The value of a fresh path is a uniform state.** -/
theorem val_fresh_evalDistEq {β : List (Dg × E)} {c : ACache Msg Dg E C}
    (h : FreshVal P c β) :
    Prod.fst <$> (simulateQ (aSpec Msg Dg E C).romImpl (val P β)).run c =ᵈ
      ($ᵗ (SpState Dg E C)) := by
  rcases hm : P.unpad β with _ | m
  · rw [val_run_fresh_none P hm c h.1]
    simp
  · rw [val_run_fresh_some P hm c h.1, roStep_of_none (h.2 m hm)]
    simp only [bind_assoc, pure_bind, map_bind, map_pure]
    exact uniform_digest_evalDistEq (Dg := Dg) (E := E) (C := C)

/-- A continuation reading only the first component of a draw sees its first marginal. -/
theorem bind_fst_evalDistEq {α β γ : Type} {X : ProbComp (α × β)} {Y : ProbComp α}
    (h : Prod.fst <$> X =ᵈ Y) (R : α → ProbComp γ) : (X >>= fun w ↦ R w.1) =ᵈ (Y >>= R) := by
  rw [← bind_map_left]; exact EvalDistEq.bind_left h R

omit [DecidableEq E] [DecidableEq C] in
/-- Querying the value of one path keeps the other paths fresh. -/
theorem freshVal_of_val_support {β γ : List (Dg × E)} {c c' : ACache Msg Dg E C}
    (hne : γ ≠ β) (hagree : ∀ t, ¬ ValPt (C := C) P β t → c' t = c t) (h : FreshVal P c γ) :
    FreshVal P c' γ := by
  refine ⟨by rw [hagree (.inr γ) (by simpa [ValPt] using hne)]; exact h.1, fun m hm ↦ ?_⟩
  rw [hagree (.inl m) (fun hβ ↦ hne ?_)]
  · exact h.2 m hm
  · simp only [ValPt] at hβ
    rw [← (P.unpad_eq_some_iff γ m).mp hm, ← (P.unpad_eq_some_iff β m).mp hβ]

/-- Along a path whose unused prefixes are fresh, the full view's walk ends in the state and log
of the sponge over the lazily sampled random function. -/
theorem allWalk_evalDistEq (used : List (Dg × E) → Bool) (pre : List (Dg × E))
    (s : SpState Dg E C) (A : PermutationEdges (SpState Dg E C)) (bs : List (Dg × E))
    (c : ACache Msg Dg E C)
    (hfresh : ∀ i < bs.length, used (pre ++ bs.take (i + 1)) = false →
      FreshVal P c (pre ++ bs.take (i + 1))) :
    Prod.fst <$> (simulateQ (aSpec Msg Dg E C).romImpl (allWalk P used pre s A bs)).run c =ᵈ
      (absorbAll (fun x ↦ lazyFun (.forward x)) s bs).run A := by
  induction bs generalizing pre s A c with
  | nil => simp [allWalk]
  | cons B bs ih =>
    have hrest : ∀ w ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
        (val P (pre ++ [B]))).run c), ∀ (y : SpState Dg E C) (A' : PermutationEdges (SpState Dg E C)),
        Prod.fst <$> (simulateQ (aSpec Msg Dg E C).romImpl
          (allWalk P used (pre ++ [B]) y A' bs)).run w.2 =ᵈ
          (absorbAll (fun x ↦ lazyFun (.forward x)) y bs).run A' := by
      intro w hw y A'
      obtain ⟨-, -, hagree⟩ := val_support P _ c hw
      refine ih (pre ++ [B]) y A' w.2 fun i hi hu ↦ ?_
      have hne : pre ++ [B] ++ bs.take (i + 1) ≠ pre ++ [B] := by
        intro h
        have h2 : bs.take (i + 1) = [] := by simpa using h
        rw [List.take_eq_nil_iff] at h2
        rcases h2 with h2 | h2
        · omega
        · subst h2; simp at hi
      have := hfresh (i + 1) (by simp; omega) (by simpa [List.take_succ_cons] using hu)
      simp only [List.take_succ_cons] at this
      exact freshVal_of_val_support P hne hagree (by simpa using this)
    simp only [allWalk, absorbAll_cons, simulateQ_bind, StateT.run_bind, drawSt_run,
      bind_map_left, map_bind]
    rcases hx : forwardLookup A (absorb s B) with _ | y
    · simp only [lazyFun, StateT.run_mk, hx, bind_map_left]
      by_cases hu : used (pre ++ [B]) = true
      · simp only [hu, ↓reduceIte]
        refine (EvalDistEq.bind_congr_of_support _ fun w hw ↦
          EvalDistEq.bind_right _ fun u ↦ hrest w hw u _).trans ?_
        exact EvalDistEq.bind_const _ _
      · simp only [Bool.not_eq_true] at hu
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine (EvalDistEq.bind_congr_of_support _ fun w hw ↦
          (EvalDistEq.bind_const _ _).trans (hrest w hw w.1 _)).trans ?_
        exact bind_fst_evalDistEq (val_fresh_evalDistEq P (by
          simpa using hfresh 0 (by simp) (by simpa using hu)))
          (fun a ↦ (absorbAll (fun x ↦ lazyFun (.forward x)) a bs).run ((absorb s B, a) :: A))
    · simp only [lazyFun, StateT.run_mk, hx, pure_bind]
      refine (EvalDistEq.bind_congr_of_support _ fun w hw ↦
        (EvalDistEq.bind_const _ _).trans (hrest w hw y A)).trans ?_
      exact EvalDistEq.bind_const _ _

/-- The paths whose values the combined game has queried are used: `T` and `H` are cached only
at used paths and at messages whose padding is used. -/
def UInv (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) : Prop :=
  (∀ β, c (.inr β) ≠ none → usedPath P cs.sim.chains cs.hashed β = true) ∧
    (∀ m, c (.inl m) ≠ none → usedPath P cs.sim.chains cs.hashed (P.pad m) = true)

/-- An unused path is fresh. -/
theorem freshVal_of_uInv {cs : CState Dg E C Msg} {c : ACache Msg Dg E C} (h : UInv P cs c)
    {β : List (Dg × E)} (hβ : usedPath P cs.sim.chains cs.hashed β = false) : FreshVal P c β := by
  refine ⟨by by_contra h'; rw [h.1 β h'] at hβ; exact Bool.noConfusion hβ, fun m hm ↦ ?_⟩
  by_contra h'
  have := h.2 m h'
  rw [(P.unpad_eq_some_iff β m).mp hm, hβ] at this
  exact Bool.noConfusion this

/-- Used paths stay used as rooted paths and hashed messages accumulate. -/
theorem usedPath_mono {VC VC' : List (SpState Dg E C × List (Dg × E))} {L L' : List Msg}
    (hVC : ∀ p ∈ VC, p ∈ VC') (hL : ∀ m ∈ L, m ∈ L') {β : List (Dg × E)}
    (h : usedPath P VC L β = true) : usedPath P VC' L' β = true := by
  simp only [usedPath, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h ⊢
  rcases h with h | ⟨m, hm, h⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact Or.inl (List.mem_map.mpr ⟨p, hVC p hp, rfl⟩)
  · exact Or.inr ⟨m, hL m hm, h⟩

/-- The run of the combined forward step. -/
theorem combFwd_run (x : SpState Dg E C) (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((combFwd P iv x).run cs)).run c =
      ($ᵗ (SpState Dg E C)) >>= fun u ↦ (fun w ↦ (fwdOut P iv cs x u w.1, w.2)) <$>
        (simulateQ (aSpec Msg Dg E C).romImpl (visFwd P x u cs.sim)).run c := by
  simp only [combFwd, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

/-- The run of the combined inverse step. -/
theorem combInv_run (y : SpState Dg E C) (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((combInv iv y).run cs)).run c =
      (fun u ↦ (invOut iv cs y u, c)) <$> ($ᵗ (SpState Dg E C)) := by
  simp only [combInv, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

/-- The run of the combined hash step. -/
theorem combHash_run (m : Msg) (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((combHash P iv m).run cs)).run c =
      (simulateQ (aSpec Msg Dg E C).romImpl
        (allWalk P (usedPath P cs.sim.chains cs.hashed) [] iv cs.all (P.pad m))).run c >>=
        fun w ↦ (fun d ↦ (hashOut P iv cs m w.1 d.1, d.2)) <$>
          (simulateQ (aSpec Msg Dg E C).romImpl (hOuts (C := C) P m)).run w.2 := by
  simp only [combHash, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind]
  refine bind_congr fun w ↦ ?_
  rw [simulateQ_bind, StateT.run_bind]
  simp [map_eq_bind_pure_comp]

omit [DecidableEq E] [DecidableEq C] [DecidableEq Msg] in
theorem prefix_mem_prefixesOf {β bs : List (Dg × E)} (h : β <+: bs) (hne : β ≠ []) :
    β ∈ prefixesOf bs := by
  have hlen : 0 < β.length := List.length_pos_iff.mpr hne
  rw [mem_prefixesOf]
  refine ⟨β.length - 1, by have := h.length_le; omega, ?_⟩
  rw [Nat.sub_add_cancel hlen]
  exact List.prefix_iff_eq_take.mp h

theorem pad_outs_mem_prefixesOf {m m' : Msg} (h : m' ∈ P.outs m) :
    P.pad m' ∈ prefixesOf (P.pad m) :=
  prefix_mem_prefixesOf (P.outs_prefix h) (P.pad_ne_nil m')

/-- The prefixes of the padding of a message are used once it is hashed. -/
theorem usedPath_of_mem_prefixesOf {VC : List (SpState Dg E C × List (Dg × E))} {L : List Msg}
    {m : Msg} (hm : m ∈ L) {β : List (Dg × E)} (h : β ∈ prefixesOf (P.pad m)) :
    usedPath P VC L β = true := by
  simp only [usedPath, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨m, hm, h⟩

/-- A padding is its own longest prefix. -/
theorem pad_mem_prefixesOf (m : Msg) : P.pad m ∈ prefixesOf (P.pad m) := by
  rw [mem_prefixesOf]
  refine ⟨(P.pad m).length - 1, by
    have := List.length_pos_iff.mpr (P.pad_ne_nil m); omega, ?_⟩
  rw [Nat.sub_add_cancel (List.length_pos_iff.mpr (P.pad_ne_nil m)), List.take_length]

/-- **Every step of the combined game keeps the paths it queries used.** -/
theorem uInv_combStep (t : (dSpec Msg Dg (SpState Dg E C)).Domain) {cs : CState Dg E C Msg}
    {c : ACache Msg Dg E C} (hU : UInv P cs c)
    {z : ((_ × _) × CState Dg E C Msg) × ACache Msg Dg E C}
    (hz : z ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((combStep P iv t).run cs)).run c)) : UInv P z.1.2 z.2 := by
  rcases t with n | m | x | y
  · rw [combStep_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hU
  · simp only [combStep] at hz
    obtain ⟨w, c₁, ds, hw, hd, hz1⟩ := combHash_support P iv m cs c hz
    obtain ⟨hcc₁, -, hagree, -⟩ := allWalk_support P _ [] iv cs.all (P.pad m) c hw
    obtain ⟨-, -, hagree'⟩ := hAll_support (P.outs m) c₁ hd
    rw [hz1]
    have hmono : ∀ β, usedPath P cs.sim.chains cs.hashed β = true →
        usedPath P cs.sim.chains (m :: cs.hashed) β = true := fun β h ↦
      usedPath_mono P (fun p hp ↦ hp) (fun m' hm' ↦ List.mem_cons_of_mem _ hm') h
    have hchanged : ∀ t, z.2 t ≠ c t → (∃ m' ∈ P.outs m, t = .inl m') ∨
        ∃ i < (P.pad m).length, ValPt (C := C) P ((P.pad m).take (i + 1)) t := by
      intro t ht
      by_cases htm : ∃ m' ∈ P.outs m, t = .inl m'
      · exact Or.inl htm
      · right
        by_contra hno
        push Not at hno
        exact ht ((hagree' t fun m' hm' h ↦ htm ⟨m', hm', h⟩).trans
          (hagree t fun i hi ↦ by simpa using hno i hi))
    refine ⟨fun β hβ ↦ ?_, fun m' hm' ↦ ?_⟩
    · by_cases hc : c (.inr β) = none
      · rcases hchanged (.inr β) (by rw [hc]; exact hβ) with ⟨m'', -, h⟩ | ⟨i, hi, h⟩
        · exact absurd h (by simp)
        · simp only [ValPt] at h
          subst h
          exact usedPath_of_mem_prefixesOf P List.mem_cons_self
            (mem_prefixesOf.mpr ⟨i, hi, rfl⟩)
      · exact hmono β (hU.1 β hc)
    · by_cases hc : c (.inl m') = none
      · rcases hchanged (.inl m') (by rw [hc]; exact hm') with ⟨m'', hm'', h⟩ | ⟨i, hi, h⟩
        · simp only [Sum.inl.injEq] at h
          subst h
          exact usedPath_of_mem_prefixesOf P List.mem_cons_self (pad_outs_mem_prefixesOf P hm'')
        · simp only [ValPt] at h
          rw [(P.unpad_eq_some_iff _ m').mp h]
          exact usedPath_of_mem_prefixesOf P List.mem_cons_self
            (mem_prefixesOf.mpr ⟨i, hi, rfl⟩)
      · exact hmono _ (hU.2 m' hc)
  · simp only [combStep] at hz
    obtain ⟨u, r, hr, hz1⟩ := combFwd_support P iv x cs c hz
    rw [hz1]
    rcases visFwd_support P x u cs.sim c hr with ⟨y, hy, hrz⟩ | ⟨s, β, hy, hch, hv, hrz⟩ |
        ⟨hy, hch, hrz⟩
    · simp only [Prod.mk.injEq] at hrz
      obtain ⟨rfl, hc⟩ := hrz
      rw [hc]
      exact hU
    · simp only at hrz hv
      rw [hrz]
      obtain ⟨-, -, hagree⟩ := val_support P _ c hv
      simp only at hagree
      have hmono : ∀ γ, usedPath P cs.sim.chains cs.hashed γ = true →
          usedPath P ((r.1, β ++ [blockTo s x]) :: cs.sim.chains) cs.hashed γ = true :=
        fun γ h ↦ usedPath_mono P (fun p hp ↦ List.mem_cons_of_mem _ hp) (fun _ h ↦ h) h
      have hnew : usedPath P ((r.1, β ++ [blockTo s x]) :: cs.sim.chains) cs.hashed
          (β ++ [blockTo s x]) = true := by
        simp [usedPath]
      refine ⟨fun γ hγ ↦ ?_, fun m' hm' ↦ ?_⟩
      · by_cases hγβ : γ = β ++ [blockTo s x]
        · subst hγβ; exact hnew
        · exact hmono γ (hU.1 γ (by rwa [← hagree (.inr γ) (by simpa [ValPt] using hγβ)]))
      · by_cases hm : P.unpad (β ++ [blockTo s x]) = some m'
        · rw [(P.unpad_eq_some_iff _ m').mp hm]; exact hnew
        · exact hmono _ (hU.2 m' (by rwa [← hagree (.inl m') (by simpa [ValPt] using hm)]))
    · simp only [Prod.mk.injEq] at hrz
      obtain ⟨rfl, hc⟩ := hrz
      rw [hc]
      exact hU
  · simp only [combStep] at hz
    obtain ⟨u, rfl⟩ := combInv_support iv y cs c hz
    have hsim : (invOut iv cs y u).2.sim.chains = cs.sim.chains := by
      simp only [invOut, visInv]; split <;> rfl
    exact ⟨fun β hβ ↦ by rw [hsim]; exact hU.1 β hβ, fun m hm ↦ by rw [hsim]; exact hU.2 m hm⟩

/-- The run of the simulator's step at a fresh rooted node. -/
theorem visFwd_run_rooted {σ : SimState Dg E C} {x s : SpState Dg E C} {β : List (Dg × E)}
    (hy : forwardLookup σ.edges x = none) (hch : chainOf σ.chains x = some (s, β))
    (u : SpState Dg E C) (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl (visFwd P x u σ)).run c =
      (fun w ↦ ((w.1, (⟨(x, w.1) :: σ.edges, (w.1, β ++ [blockTo s x]) :: σ.chains⟩ :
        SimState Dg E C), some (β ++ [blockTo s x], w.1)), w.2)) <$>
        (simulateQ (aSpec Msg Dg E C).romImpl (val P (β ++ [blockTo s x]))).run c := by
  simp only [visFwd, hy, hch]
  rw [simulateQ_bind, StateT.run_bind]
  simp [map_eq_bind_pure_comp]

omit [Fintype Dg] [Fintype E] [Fintype C] in
theorem lazyFun_fwd_support (x : SpState Dg E C) (A : PermutationEdges (SpState Dg E C)) {p}
    (hp : p ∈ support ((lazyFun (.forward x)).run A)) :
    forwardLookup p.2 x = some p.1 ∧
      ∀ x' y', forwardLookup A x' = some y' → forwardLookup p.2 x' = some y' := by
  simp only [lazyFun, StateT.run_mk] at hp
  rcases hx : forwardLookup A x with _ | y
  · simp only [hx, support_map, Set.mem_image] at hp
    obtain ⟨y, -, rfl⟩ := hp
    refine ⟨by simp [forwardLookup], fun x' y' h ↦ ?_⟩
    by_cases hxx : x = x'
    · subst hxx; rw [hx] at h; exact absurd h (by simp)
    · simpa [forwardLookup, hxx] using h
  · simp only [hx, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨hx, fun _ _ h ↦ h⟩

omit [Fintype Dg] [Fintype E] [Fintype C] in
theorem absorbAll_lazyFun_support (bs : List (Dg × E)) (s : SpState Dg E C)
    (A : PermutationEdges (SpState Dg E C)) {w}
    (hw : w ∈ support ((absorbAll (fun x ↦ lazyFun (.forward x)) s bs).run A)) :
    ∀ x' y', forwardLookup A x' = some y' → forwardLookup w.2 x' = some y' := by
  induction bs generalizing s A with
  | nil =>
    simp only [absorbAll_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact fun _ _ h ↦ h
  | cons B bs ih =>
    simp only [absorbAll_cons, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨p, hp, hw⟩ := hw
    exact fun x' y' h ↦ ih p.1 p.2 hw x' y' ((lazyFun_fwd_support _ _ hp).2 x' y' h)

omit [Fintype Dg] [Fintype E] [Fintype C] in
theorem absorbStates_lazyFun_evalDistEq (bs : List (Dg × E)) (s : SpState Dg E C)
    (A : PermutationEdges (SpState Dg E C)) :
    (absorbStates (fun x ↦ lazyFun (.forward x)) s bs).run A =ᵈ
      (fun w ↦ (pathStates w.2 s bs, w.2)) <$>
        (absorbAll (fun x ↦ lazyFun (.forward x)) s bs).run A := by
  induction bs generalizing s A with
  | nil => simp [absorbStates, pathStates]
  | cons B bs ih =>
    simp only [absorbStates, absorbAll_cons, StateT.run_bind, StateT.run_pure, map_bind]
    refine EvalDistEq.bind_congr_of_support _ fun p hp ↦ ?_
    obtain ⟨hp1, -⟩ := lazyFun_fwd_support _ _ hp
    refine (EvalDistEq.bind_left (ih p.1 p.2) _).trans ?_
    rw [bind_map_left, map_eq_bind_pure_comp]
    refine EvalDistEq.bind_congr_of_support _ fun w hw ↦ ?_
    have hlook := absorbAll_lazyFun_support bs p.1 p.2 hw _ _ hp1
    simp only [Function.comp_apply, pathStates, hlook]
    exact EvalDistEq.rfl

/-- One step of the folded combined game answering with the full view. -/
theorem foldReal_run (t : (dSpec Msg Dg (SpState Dg E C)).Domain) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    ((foldReal P iv) t).run (cs, c) = (fun z ↦ (z.1.1.1, (z.1.2, z.2))) <$>
      (simulateQ (aSpec Msg Dg E C).romImpl ((combStep P iv t).run cs)).run c := by
  rw [foldReal, foldRO_run]
  simp [combReal, StateT.run_map, simulateQ_map, Functor.map_map]

/-- **One step of the combined game's real side is one step of the real world over random
functions**, in distribution, once the visible view and the cache are forgotten. -/
theorem combReal_step_evalDistEq (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) (hU : UInv P cs c) :
    Prod.map id (fun s ↦ s.1.all) <$> ((foldReal P iv) t).run (cs, c) =ᵈ
      (funImpl P iv t).run cs.all := by
  rw [foldReal_run, Functor.map_map]
  rcases t with n | m | x | y
  · rw [combStep_inl_run]
    simp [funImpl, Functor.map_map]
  · simp only [combStep]
    rw [combHash_run, map_bind]
    simp only [Functor.map_map, hashOut, Prod.map_apply, id_eq]
    have h1 : ∀ w : (SpState Dg E C × PermutationEdges (SpState Dg E C)) × ACache Msg Dg E C,
        (fun d : List Dg × ACache Msg Dg E C ↦ (realOuts P iv w.1.2 m, w.1.2)) <$>
          (simulateQ (aSpec Msg Dg E C).romImpl (hOuts (C := C) P m)).run w.2 =ᵈ
        (pure (realOuts P iv w.1.2 m, w.1.2) :
          ProbComp (List Dg × PermutationEdges (SpState Dg E C))) :=
      fun w ↦ EvalDistEq.map_const _ _
    refine (EvalDistEq.bind_right _ h1).trans ?_
    have hw := EvalDistEq.map (allWalk_evalDistEq P _ [] iv cs.all (P.pad m) c
      fun i hi hu ↦ freshVal_of_uInv P hU hu) (fun p ↦ (realOuts P iv p.2 m, p.2))
    have hs := EvalDistEq.map (absorbStates_lazyFun_evalDistEq (P.pad m) iv cs.all)
      (fun w ↦ (readOuts P iv w.1 m, w.2))
    have hs' : (fun w ↦ (readOuts P iv w.1 m, w.2)) <$>
          (absorbStates (fun x ↦ lazyFun (.forward x)) iv (P.pad m)).run cs.all =ᵈ
        (fun p ↦ (realOuts P iv p.2 m, p.2)) <$>
          (absorbAll (fun x ↦ lazyFun (.forward x)) iv (P.pad m)).run cs.all := by
      refine hs.trans ?_
      simp only [Functor.map_map, realOuts]
      exact EvalDistEq.rfl
    simp only [funImpl, spongeWith, StateT.run_map]
    refine EvalDistEq.trans ?_ hs'.symm
    simpa [Functor.map_map, map_eq_bind_pure_comp] using hw
  · simp only [combStep]
    rw [combFwd_run, map_bind]
    simp only [funImpl, lazyFun, StateT.run_mk, Functor.map_map, Prod.map_apply, id_eq]
    rcases hA : forwardLookup cs.all x with _ | y
    · -- a fresh node of the full view
      simp only [fwdOut, hA]
      rcases hy : forwardLookup cs.sim.edges x with _ | y'
      · rcases hch : chainOf cs.sim.chains x with _ | ⟨s, β⟩
        · simp [visFwd, hy, hch]
        · simp only [visFwd_run_rooted P hy hch, Functor.map_map]
          by_cases hu : usedPath P cs.sim.chains cs.hashed (β ++ [blockTo s x]) = true
          · simp only [hu, ↓reduceIte]
            rw [map_eq_bind_pure_comp]
            refine EvalDistEq.bind_right _ fun u ↦ ?_
            exact EvalDistEq.map_const _ (u, (x, u) :: cs.all)
          · simp only [Bool.not_eq_true] at hu
            simp only [hu, Bool.false_eq_true, ↓reduceIte]
            refine (EvalDistEq.bind_const _ _).trans ?_
            rw [← Functor.map_map Prod.fst (fun v ↦ (v, (x, v) :: cs.all))]
            exact EvalDistEq.map (val_fresh_evalDistEq P (freshVal_of_uInv P hU hu)) _
      · simp [visFwd, hy]
    · -- a recorded node of the full view
      simp only [fwdOut, hA]
      refine (EvalDistEq.bind_right _ fun u ↦ EvalDistEq.map_const _ (y, cs.all)).trans ?_
      exact EvalDistEq.bind_const _ _
  · simp only [combStep]
    rw [combInv_run, Functor.map_map]
    simp only [funImpl, lazyFun, StateT.run_mk, invOut]
    rcases hA : inverseLookup cs.all y with _ | x
    · simp
    · simp only [Prod.map_apply, id_eq]
      exact EvalDistEq.map_const ($ᵗ (SpState Dg E C)) (x, cs.all)

/-- The combined game's real side is the real world over random functions. -/
theorem combReal_run_evalDistEq {α : Type} (oa : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    (simulateQ (foldReal P iv) oa).run' ((CState.init iv : CState Dg E C Msg), ∅) =ᵈ
      (simulateQ (funImpl P iv) oa).run' [] :=
  run'_simulateQ_evalDistEq_of_inv (foldReal P iv) (funImpl P iv)
    (fun s ↦ UInv P s.1 s.2) (fun s ↦ s.1.all)
    (fun t s hs z hz ↦ by
      obtain ⟨w, hw, hz2⟩ := mem_support_fold_comb P iv t s (fun _ p ↦ p.1) hz
      rw [hz2]
      exact uInv_combStep P iv t hs hw)
    (fun t s hs ↦ combReal_step_evalDistEq P iv t s.1 s.2 hs) oa _
    ⟨fun β h ↦ absurd rfl h, fun m h ↦ absurd rfl h⟩

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: a random permutation is a random function, up to collisions

The real world over the lazily sampled random permutation (`realGame`) and over the lazily
sampled random function (`funImpl`) differ only when a fresh answer of the random function hits
an answer already given, in the same direction: probability at most `q² / |S|` for `q`
permutation calls in all, counting the sponge's (`realGame_funGame_le`).

The proof first unfolds the hash queries into the sponge's permutation queries (`toPerm`), so
that each step makes at most one fresh draw; then compares the two lazy samplers with a
collision flag: a fresh draw of the random function that falls on a used point raises the flag,
and the random permutation redraws there (`permFlag`, `funFlag`). Until the flag rises the two
agree; a fresh permutation answer drawn by rejection is uniform over the unused points
(`uniformAvoiding_rejection`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common.TwoHash


section Generic

variable {S : Type} [Fintype S] [DecidableEq S] [SampleableType S]

/-- A uniform draw, redrawn uniformly outside `l` when it falls in `l`, is uniform outside `l`. -/
theorem uniformAvoiding_rejection (l : List S) :
    (($ᵗ S) >>= fun u ↦ if u ∈ l then uniformAvoiding l else pure u) =ᵈ uniformAvoiding l := by
  by_cases h : ∃ y, y ∉ l
  · set g : S → ProbComp S := fun u ↦ if u ∈ l then uniformAvoiding l else pure u with hg
    rw [evalDistEq_iff_forall_prEvent_eq_output]
    intro a
    rw [prEvent_bind_eq_sum_fintype]
    simp only [SampleableType.prEvent_uniformSample_eq_singleton]
    set r := Pr{let y ← uniformAvoiding l}[y = a] with hr
    have key : ∀ x, Pr{let y ← g x}[y = a] = if x ∈ l then r else if x = a then 1 else 0 := by
      intro x; simp only [hg]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun x _ ↦ congrArg _ (key x)]
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_ite_eq' (Finset.univ.filter fun x ↦ x ∉ l) a (fun _ ↦ (1 : ℝ≥0∞))]
    have hk := prEvent_uniformAvoiding h (· = a)
    rw [← hr] at hk
    set n := Fintype.card S with hn
    set j := (Finset.univ.filter fun x : S ↦ x ∈ l).card with hj
    set k := (Finset.univ.filter fun x : S ↦ x ∉ l).card with hk'
    have hjk : j + k = n := by
      rw [hj, hk', hn, ← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not _
    have hk0 : k ≠ 0 := by
      obtain ⟨y, hy⟩ := h
      exact Finset.card_ne_zero.mpr ⟨y, by simpa using hy⟩
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by
      have : 0 < n := Fintype.card_pos
      exact_mod_cast this.ne'
    by_cases ha : a ∈ l
    · have hr0 : r = 0 := by
        rw [hk]
        have : (Finset.univ.filter fun y : S ↦ y ∉ l ∧ y = a) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro hy rfl
          exact hy ha
        rw [this, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
      simp [hr0, ha]
    · have hr1 : r = (k : ℝ≥0∞)⁻¹ := by
        rw [hk]
        have : (Finset.univ.filter fun y : S ↦ y ∉ l ∧ y = a) = {a} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]; constructor
          · exact fun h ↦ h.2
          · rintro rfl; exact ⟨ha, rfl⟩
        rw [this, Finset.card_singleton, Nat.cast_one, one_div]
      simp only [Finset.mem_filter, Finset.mem_univ, ha, not_false_eq_true, and_self,
        ↓reduceIte, hr1]
      have hkf : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
      have hk0' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk0
      calc (n : ℝ≥0∞)⁻¹ * (j * (k : ℝ≥0∞)⁻¹ + 1)
          = (n : ℝ≥0∞)⁻¹ * ((j + k : ℕ) * (k : ℝ≥0∞)⁻¹) := by
            rw [Nat.cast_add, add_mul, ENNReal.mul_inv_cancel hk0' hkf]
        _ = (k : ℝ≥0∞)⁻¹ := by
            rw [hjk, ← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]
  · push Not at h
    have : (($ᵗ S) >>= fun u ↦ if u ∈ l then uniformAvoiding l else pure u) =
        (($ᵗ S) >>= fun _ ↦ uniformAvoiding l) :=
      bind_congr fun u ↦ by simp [h u]
    rw [this]
    exact EvalDistEq.bind_const _ _

/-- A uniform draw lands in `l` with probability at most `|l| / |S|`. -/
theorem _root_.Common.prEvent_uniform_mem_le (l : List S) :
    Pr{let u ← $ᵗ S}[u ∈ l] ≤ l.length / (Fintype.card S : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample]
  gcongr
  calc (Finset.univ.filter fun u : S ↦ u ∈ l).card
      ≤ l.toFinset.card := Finset.card_le_card fun u hu ↦ by simpa using hu
    _ ≤ l.length := List.toFinset_card_le l

/-- Coins forwarded, permutation queries to `impl`. -/
noncomputable def permExt {σ : Type} (impl : QueryImpl (permutationOracleSpec S) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + permutationOracleSpec S) (StateT σ ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => impl q

/-- The weight of a permutation-model query: a permutation query weighs one, a coin nothing. -/
def permWeight : (unifSpec + permutationOracleSpec S).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The lazy permutation with a collision flag: a fresh answer is drawn uniformly; when it
falls on a used point the flag rises and the answer is redrawn outside the used points. -/
noncomputable def permFlag : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S × Bool) ProbComp)
  | .forward x => StateT.mk fun s ↦
      match forwardLookup s.1 x with
      | some y => pure (y, s)
      | none => do
        let u ← $ᵗ S
        if u ∈ s.1.map Prod.snd then do
          let y ← uniformAvoiding (s.1.map Prod.snd)
          pure (y, ((x, y) :: s.1, true))
        else pure (u, ((x, u) :: s.1, s.2))
  | .inverse y => StateT.mk fun s ↦
      match inverseLookup s.1 y with
      | some x => pure (x, s)
      | none => do
        let u ← $ᵗ S
        if u ∈ s.1.map Prod.fst then do
          let x ← uniformAvoiding (s.1.map Prod.fst)
          pure (x, ((x, y) :: s.1, true))
        else pure (u, ((u, y) :: s.1, s.2))

/-- The lazy random function with a collision flag, raised when a fresh answer hits a used point. -/
noncomputable def funFlag : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S × Bool) ProbComp)
  | .forward x => StateT.mk fun s ↦
      match forwardLookup s.1 x with
      | some y => pure (y, s)
      | none => do
        let u ← $ᵗ S
        if u ∈ s.1.map Prod.snd then pure (u, ((x, u) :: s.1, true))
        else pure (u, ((x, u) :: s.1, s.2))
  | .inverse y => StateT.mk fun s ↦
      match inverseLookup s.1 y with
      | some x => pure (x, s)
      | none => do
        let u ← $ᵗ S
        if u ∈ s.1.map Prod.fst then pure (u, ((u, y) :: s.1, true))
        else pure (u, ((u, y) :: s.1, s.2))

/-- The flagged lazy permutation is the lazy permutation once the flag is forgotten. -/
theorem permFlag_proj (q : PermutationQuery S) (s : PermutationEdges S × Bool) :
    Prod.map id Prod.fst <$> (permFlag q).run s =ᵈ (lazyRandomPermutation q).run s.1 := by
  cases q with
  | forward x =>
    simp only [permFlag, lazyRandomPermutation, StateT.run_mk]
    rcases h : forwardLookup s.1 x with _ | y
    · have := (uniformAvoiding_rejection (s.1.map Prod.snd)).map
        (fun y ↦ (y, (x, y) :: s.1))
      refine EvalDistEq.trans ?_ this
      simp only [map_bind]
      refine EvalDistEq.bind_right _ fun u ↦ ?_
      split_ifs <;> simp
    · simp
  | inverse y =>
    simp only [permFlag, lazyRandomPermutation, StateT.run_mk]
    rcases h : inverseLookup s.1 y with _ | x
    · have := (uniformAvoiding_rejection (s.1.map Prod.fst)).map
        (fun x ↦ (x, (x, y) :: s.1))
      refine EvalDistEq.trans ?_ this
      simp only [map_bind]
      refine EvalDistEq.bind_right _ fun u ↦ ?_
      split_ifs <;> simp
    · simp

/-- The flagged lazy function is the lazy function once the flag is forgotten. -/
theorem funFlag_proj (q : PermutationQuery S) (s : PermutationEdges S × Bool) :
    Prod.map id Prod.fst <$> (funFlag q).run s = (lazyFun q).run s.1 := by
  cases q with
  | forward x =>
    simp only [funFlag, lazyFun, StateT.run_mk]
    rcases h : forwardLookup s.1 x with _ | y
    · simp only [map_bind]
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun u ↦ ?_
      split_ifs <;> simp
    · simp
  | inverse y =>
    simp only [funFlag, lazyFun, StateT.run_mk]
    rcases h : inverseLookup s.1 y with _ | x
    · simp only [map_bind]
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun u ↦ ?_
      split_ifs <;> simp
    · simp

/-- The flagged samplers agree away from a raised flag. -/
theorem permFlag_funFlag_agree (q : PermutationQuery S) (s : PermutationEdges S × Bool)
    (p : S × (PermutationEdges S × Bool) → Prop) :
    Pr{let z ← (permFlag q).run s}[p z ∧ ¬ z.2.2 = true] =
      Pr{let z ← (funFlag q).run s}[p z ∧ ¬ z.2.2 = true] := by
  have key : ∀ (l : List S) (e : S → PermutationEdges S),
      Pr{let z ← (($ᵗ S) >>= fun u ↦ if u ∈ l then (uniformAvoiding l >>= fun y ↦
          pure (y, (e y, true))) else pure (u, (e u, s.2)))}[p z ∧ ¬ z.2.2 = true] =
        Pr{let z ← (($ᵗ S) >>= fun u ↦ if u ∈ l then pure (u, (e u, true))
          else pure (u, (e u, s.2)))}[p z ∧ ¬ z.2.2 = true] := by
    intro l e
    refine prEvent_bind_congr _ _ _ _ _ fun u ↦ ?_
    split_ifs
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_,
        prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact h.2 rfl
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨y, -, rfl⟩ := hz
        exact h.2 rfl
    · rfl
  cases q with
  | forward x =>
    simp only [permFlag, funFlag, StateT.run_mk]
    split
    · rfl
    · exact key _ fun y ↦ (x, y) :: s.1
  | inverse y =>
    simp only [permFlag, funFlag, StateT.run_mk]
    split
    · rfl
    · exact key _ fun x ↦ (x, y) :: s.1

/-- A raised flag stays raised. -/
theorem flag_mono (impl : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S × Bool) ProbComp))
    (himpl : impl = permFlag ∨ impl = funFlag) (t : (unifSpec + permutationOracleSpec S).Domain)
    (s : PermutationEdges S × Bool) (hs : s.2 = true) {z} (hz : z ∈ support ((permExt impl t).run s)) :
    z.2.2 = true := by
  rcases t with n | q
  · simp only [permExt, StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [permExt] at hz
    rcases himpl with rfl | rfl <;> cases q <;>
      simp only [permFlag, funFlag, StateT.run_mk] at hz <;> split at hz <;>
      simp only [support_pure, Set.mem_singleton_iff, mem_support_bind_iff] at hz
    all_goals first
      | (subst hz; exact hs)
      | (obtain ⟨u, -, hz⟩ := hz
         split_ifs at hz <;>
           simp only [support_pure, Set.mem_singleton_iff, mem_support_bind_iff] at hz <;>
           first | (subst hz; first | rfl | exact hs) | (obtain ⟨y, -, rfl⟩ := hz; rfl))

/-- One step of a flagged sampler raises the flag with probability at most `N / |S|` from a log
shorter than `N`. -/
theorem flag_step_le (impl : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S × Bool) ProbComp))
    (himpl : impl = permFlag ∨ impl = funFlag) (N : ℕ) (t : (unifSpec + permutationOracleSpec S).Domain)
    (s : PermutationEdges S × Bool) (hs : ¬ s.2 = true) (hN : s.1.length + permWeight t ≤ N) :
    Pr{let z ← (permExt impl t).run s}[z.2.2 = true] ≤
      permWeight t * (N / (Fintype.card S : ℝ≥0∞)) := by
  rcases t with n | q
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
    · exact zero_le
    · simp only [permExt, StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact hs h
  · simp only [permWeight, Nat.cast_one, one_mul]
    simp only [permWeight] at hN
    have hl : ∀ l : List S, l.length = s.1.length →
        Pr{let u ← $ᵗ S}[u ∈ l] ≤ N / (Fintype.card S : ℝ≥0∞) := fun l hl ↦
      (prEvent_uniform_mem_le l).trans (by gcongr; exact_mod_cast (by omega : l.length ≤ N))
    have hdraw : ∀ (l : List S) {β : Type} (f : S → ProbComp (β × (PermutationEdges S × Bool))),
        l.length = s.1.length →
        (∀ u, u ∉ l → ∀ z ∈ support (f u), ¬ z.2.2 = true) →
        Pr{let z ← ($ᵗ S) >>= f}[z.2.2 = true] ≤ N / (Fintype.card S : ℝ≥0∞) := by
      intro l β f hlen hf
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (· ∈ l) _ (ε := 0)
        fun u _ hu ↦ ?_).trans ?_
      · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hf u hu z hz h)
      · rw [add_zero]; exact hl l hlen
    simp only [permExt]
    rcases himpl with rfl | rfl <;> cases q with
    | forward x =>
      simp only [permFlag, funFlag, StateT.run_mk]
      split
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
        · exact zero_le
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hs h
      · refine hdraw (s.1.map Prod.snd) _ (by simp) fun u hu z hz h ↦ ?_
        simp only [hu, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hs h
    | inverse y =>
      simp only [permFlag, funFlag, StateT.run_mk]
      split
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
        · exact zero_le
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hs h
      · refine hdraw (s.1.map Prod.fst) _ (by simp) fun u hu z hz h ↦ ?_
        simp only [hu, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hs h

/-- A step of a flagged sampler adds at most one edge per permutation query. -/
theorem flag_size_le (impl : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S × Bool) ProbComp))
    (himpl : impl = permFlag ∨ impl = funFlag) (t : (unifSpec + permutationOracleSpec S).Domain)
    (s : PermutationEdges S × Bool) {z} (hz : z ∈ support ((permExt impl t).run s)) :
    z.2.1.length ≤ s.1.length + permWeight t := by
  rcases t with n | q
  · simp only [permExt, StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    simp [permWeight]
  · simp only [permExt, permWeight] at hz ⊢
    rcases himpl with rfl | rfl <;> cases q <;>
      simp only [permFlag, funFlag, StateT.run_mk] at hz <;> split at hz <;>
      simp only [support_pure, Set.mem_singleton_iff, mem_support_bind_iff] at hz
    all_goals first
      | (subst hz; simp)
      | (obtain ⟨u, -, hz⟩ := hz
         split_ifs at hz <;>
           simp only [support_pure, Set.mem_singleton_iff, mem_support_bind_iff] at hz <;>
           first | (subst hz; simp) | (obtain ⟨y, -, rfl⟩ := hz; simp))

/-- The flagged samplers raise the flag with probability at most `q² / |S|` over `q` permutation
queries. -/
theorem prEvent_flag_le (impl : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S × Bool) ProbComp))
    (himpl : impl = permFlag ∨ impl = funFlag) {α : Type}
    (oa : OracleComp (unifSpec + permutationOracleSpec S) α) (q : ℕ) (hq : QueryCostAtMost oa permWeight q) :
    Pr{let z ← (simulateQ (permExt impl) oa).run ([], false)}[z.2.2 = true] ≤
      q * (q / (Fintype.card S : ℝ≥0∞)) := by
  have := prEvent_run_bad_le (spec' := unifSpec) (permExt impl) (fun s ↦ s.2 = true)
    (fun _ ↦ True) permWeight (fun s ↦ s.1.length) q (q / (Fintype.card S : ℝ≥0∞))
    (fun _ _ _ _ _ ↦ trivial) (fun t s _ z hz ↦ flag_size_le impl himpl t s hz)
    (fun t s _ hs hN ↦ flag_step_le impl himpl q t s hs hN) oa q hq ([], false) trivial
    (by simp)
  simpa using this

end Generic

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- The distinguisher's queries in the permutation model: a hash query becomes the sponge's. -/
noncomputable def toPerm : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (OracleComp (unifSpec + permutationOracleSpec (SpState Dg E C)))
  | .inl n => liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inl n))
  | .inr (.inl m) => (spongeWith P iv (fun x ↦
      liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr (.forward x)))) m :
      OracleComp (unifSpec + permutationOracleSpec (SpState Dg E C)) (List Dg))
  | .inr (.inr q) => liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr q))

theorem simulateQ_absorbStates {σ : Type}
    (impl : QueryImpl (unifSpec + permutationOracleSpec (SpState Dg E C)) (StateT σ ProbComp))
    (s : SpState Dg E C) (bs : List (Dg × E)) :
    simulateQ impl (absorbStates (fun x ↦
      liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr (.forward x)))) s bs) =
      absorbStates (fun x ↦ impl (.inr (.forward x))) s bs := by
  induction bs generalizing s with
  | nil => simp [absorbStates]
  | cons B bs ih =>
    simp only [absorbStates, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_pure, ih]

/-- **The real world unfolds into the permutation model.** -/
theorem realGame_eq_toPerm {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    realGame P iv D = (simulateQ (permExt lazyRandomPermutation) (simulateQ (toPerm P iv) D)).run' [] := by
  rw [realGame, ← QueryImpl.simulateQ_compose]
  congr 2
  funext t
  rcases t with n | m | q
  · simp [toPerm, permExt, realImpl]
  · simp [toPerm, realImpl, spongeWith, simulateQ_absorbStates, permExt]
  · simp [toPerm, permExt, realImpl]

/-- **The real world over random functions unfolds into the permutation model.** -/
theorem funGame_eq_toPerm {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    (simulateQ (funImpl P iv) D).run' [] =
      (simulateQ (permExt lazyFun) (simulateQ (toPerm P iv) D)).run' [] := by
  rw [← QueryImpl.simulateQ_compose]
  congr 2
  funext t
  rcases t with n | m | q
  · simp [toPerm, permExt, funImpl]
  · simp [toPerm, funImpl, spongeWith, simulateQ_absorbStates, permExt]
  · simp [toPerm, permExt, funImpl]

theorem isWeightBound_absorbStates (s : SpState Dg E C) (bs : List (Dg × E)) :
    QueryCostAtMost (absorbStates (fun x ↦
      (liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr (.forward x))) :
        OracleComp (unifSpec + permutationOracleSpec (SpState Dg E C)) _)) s bs)
      permWeight bs.length := by
  induction bs generalizing s with
  | nil => trivial
  | cons B bs ih =>
    rw [absorbStates, List.length_cons, add_comm]
    exact QueryCostAtMost.bind (isWeightBound_query permWeight _) fun y ↦
      (QueryCostAtMost.bind (ih y) fun _ ↦ isWeightBound_pure _ permWeight 0)

/-- **The unfolded distinguisher makes at most `q` permutation queries.** -/
theorem isWeightBound_toPerm {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) :
    QueryCostAtMost (simulateQ (toPerm P iv) D) permWeight q := by
  induction D using OracleComp.inductionOn generalizing q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hD
    obtain ⟨ht, hk⟩ := hD
    rw [simulateQ_query_bind]
    have h1 : QueryCostAtMost (toPerm P iv t) permWeight (queryCost P t) := by
      rcases t with n | m | q'
      · exact isWeightBound_query permWeight (.inl n)
      · simp only [toPerm, spongeWith, queryCost]
        rw [QueryCostAtMost, isQueryBound_map_iff]
        exact isWeightBound_absorbStates iv (P.pad m)
      · exact isWeightBound_query permWeight (.inr q')
    have := h1.bind fun u ↦ ih u (q - queryCost P t) (hk u)
    rwa [Nat.add_sub_cancel' ht] at this

/-- For a distinguisher making at most `q` permutation calls in all (counting the sponge's), the
real world over the random permutation and over the random function give every event
probabilities within `q² / |S|`. -/
theorem realGame_funGame_le {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) (p : α → Prop) :
    Pr{let a ← realGame P iv D}[p a] ≤ Pr{let a ← (simulateQ (funImpl P iv) D).run' []}[p a] +
        q * (q / (Fintype.card (SpState Dg E C) : ℝ≥0∞)) ∧
      Pr{let a ← (simulateQ (funImpl P iv) D).run' []}[p a] ≤ Pr{let a ← realGame P iv D}[p a] +
        q * (q / (Fintype.card (SpState Dg E C) : ℝ≥0∞)) := by
  have hD' := isWeightBound_toPerm P iv D q hD
  rw [realGame_eq_toPerm, funGame_eq_toPerm]
  set D' := simulateQ (toPerm P iv) D
  have hcoin : ∀ (σ : Type) (n : ℕ) (s : σ),
      ((liftM (unifSpec.query n : ProbComp (Fin (n + 1))) : StateT σ ProbComp _)).run s =
        (fun u ↦ (u, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
    intro σ n s; simp [map_eq_bind_pure_comp]
  have hperm : (simulateQ (permExt lazyRandomPermutation) D').run' [] =ᵈ
      (simulateQ (permExt permFlag) D').run' (([] : PermutationEdges (SpState Dg E C)), false) :=
    (run'_simulateQ_evalDistEq_of_inv (permExt permFlag) (permExt lazyRandomPermutation) (fun _ ↦ True)
      Prod.fst (fun _ _ _ _ _ ↦ trivial) (fun t s _ ↦ by
        rcases t with n | q'
        · simp [permExt, hcoin, Functor.map_map]
        · exact permFlag_proj q' s) D' (([] : PermutationEdges (SpState Dg E C)), false) trivial).symm
  have hfun : (simulateQ (permExt lazyFun) D').run' [] =
      (simulateQ (permExt funFlag) D').run' (([] : PermutationEdges (SpState Dg E C)), false) :=
    (OracleComp.run'_simulateQ_eq_of_query_map_eq (permExt funFlag) (permExt lazyFun)
      Prod.fst (fun t s ↦ by
        rcases t with n | q'
        · simp [permExt, hcoin, Functor.map_map]
        · exact funFlag_proj q' s) D' (([] : PermutationEdges (SpState Dg E C)), false)).symm
  have hagree : ∀ t (s : PermutationEdges (SpState Dg E C) × Bool), ¬ s.2 = true →
      ∀ r : _ → Prop, Pr{let z ← (permExt permFlag t).run s}[r z ∧ ¬ z.2.2 = true] =
        Pr{let z ← (permExt funFlag t).run s}[r z ∧ ¬ z.2.2 = true] := by
    intro t s _ r
    rcases t with n | q'
    · rfl
    · exact permFlag_funFlag_agree q' s r
  have hmono₁ := flag_mono (S := SpState Dg E C) permFlag (Or.inl rfl)
  have hmono₂ := flag_mono (S := SpState Dg E C) funFlag (Or.inr rfl)
  rw [hperm.prEvent_eq, hfun, StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map]
  constructor
  · refine (prEvent_run_le_add_bad (permExt permFlag) (permExt funFlag) (fun s ↦ s.2 = true)
      hagree hmono₁ hmono₂ D' _ p).trans ?_
    gcongr
    exact prEvent_flag_le funFlag (Or.inr rfl) D' q hD'
  · refine (prEvent_run_le_add_bad (permExt funFlag) (permExt permFlag) (fun s ↦ s.2 = true)
      (fun t s hs r ↦ (hagree t s hs r).symm) hmono₂ hmono₁ D' _ p).trans ?_
    gcongr
    exact prEvent_flag_le permFlag (Or.inl rfl) D' q hD'

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability: the collision bound

In the visible game without path queries, followed by the end phase (`visRun P iv false`),
both collisions are unlikely:

* a **visible collision** needs a fresh simulator draw (a uniform state, or the value of a fresh
  rooted path, whose capacity is a fresh uniform draw from the path oracle) to land on one of
  the at most `2q + 1` visible capacities: at most `(2q + 1) / |C|` per permutation query
  (`prEvent_visF_bad_le`);
* a **hidden collision** needs one of the hidden paths' values, all drawn fresh in the end phase,
  to land on a visible capacity or on another hidden value's capacity (`prEvent_coll_endPhase`).

Together: probability at most `(3q² + 2q) / |C|` for a distinguisher of cost `q`
(`prEvent_visRun_le`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common.TwoHash


section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## Collisions among path-oracle answers -/

/-- A capacity collision among the path oracle's answers at the paths `H`: an answer at a path of
`H` has a capacity in `K`, or the capacity of the answer at another path of `H`. -/
def Coll (H : Finset (List (Dg × E))) (K : List C) (c : ACache Msg Dg E C) : Prop :=
  ∃ β ∈ H, ∃ t, c (.inr β) = some t ∧
    (t.2 ∈ K ∨ ∃ γ ∈ H, γ ≠ β ∧ ∃ t', c (.inr γ) = some t' ∧ t'.2 = t.2)

/-- The capacities of the path oracle's cached answers at the paths `H`. -/
noncomputable def collCaps (H : Finset (List (Dg × E))) (c : ACache Msg Dg E C) : List C :=
  H.toList.filterMap fun γ ↦ (c (.inr γ)).map Prod.snd

theorem length_collCaps_le (H : Finset (List (Dg × E))) (c : ACache Msg Dg E C) :
    (collCaps H c).length ≤ H.card := by
  unfold collCaps
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- A collision after recording a fresh answer is an old collision, or the fresh answer's
capacity among the visible and the cached capacities. -/
theorem coll_cacheQuery {H : Finset (List (Dg × E))} {K : List C} {c : ACache Msg Dg E C}
    {β : List (Dg × E)} (hβ : c (.inr β) = none) (t : SpState Dg E C)
    (h : Coll H K (c.cacheQuery (.inr β) t)) :
    Coll H K c ∨ t.2 ∈ K ++ collCaps H c := by
  obtain ⟨γ, hγ, t₀, ht₀, hcol⟩ := h
  by_cases hγβ : γ = β
  · subst hγβ
    rw [QueryCache.cacheQuery_self] at ht₀
    obtain rfl := Option.some.inj ht₀
    right
    rcases hcol with h | ⟨δ, hδ, hne, t', ht', heq⟩
    · exact List.mem_append_left _ h
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)] at ht'
      refine List.mem_append_right _ ?_
      rw [← heq]
      simp only [collCaps, List.mem_filterMap, Finset.mem_toList, Option.map_eq_some_iff]
      exact ⟨δ, hδ, t', ht', rfl⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hγβ)] at ht₀
    rcases hcol with h | ⟨δ, hδ, hne, t', ht', heq⟩
    · exact Or.inl ⟨γ, hγ, t₀, ht₀, Or.inl h⟩
    · by_cases hδβ : δ = β
      · subst hδβ
        rw [QueryCache.cacheQuery_self] at ht'
        obtain rfl := Option.some.inj ht'
        right
        refine List.mem_append_right _ ?_
        rw [heq]
        simp only [collCaps, List.mem_filterMap, Finset.mem_toList, Option.map_eq_some_iff]
        exact ⟨γ, hγ, t₀, ht₀, rfl⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hδβ)] at ht'
        exact Or.inl ⟨γ, hγ, t₀, ht₀, Or.inr ⟨δ, hδ, hne, t', ht', heq⟩⟩

/-- Collisions only read the path oracle's answers. -/
theorem coll_congr {H : Finset (List (Dg × E))} {K : List C} {c c' : ACache Msg Dg E C}
    (h : ∀ β, c' (.inr β) = c (.inr β)) : Coll H K c' ↔ Coll H K c := by
  simp only [Coll, h]

/-- A uniform state's capacity lands in a list of capacities with probability at most its length
over `|C|`. -/
theorem _root_.Common.prEvent_cap_mem_le (L : List C) :
    Pr{let t ← $ᵗ (SpState Dg E C)}[t.2 ∈ L] ≤ L.length / (Fintype.card C : ℝ≥0∞) :=
  SampleableType.prEvent_uniformSample_prod_le_of_forall_fst (fun t : SpState Dg E C ↦ t.2 ∈ L)
    fun _ ↦ prEvent_uniform_mem_le L

/-- **A path value creates a collision with probability at most `(|K| + |H|) / |C|`.** -/
theorem prEvent_coll_val (H : Finset (List (Dg × E))) (K : List C) (β : List (Dg × E))
    (c : ACache Msg Dg E C) (hc : ¬ Coll H K c) :
    Pr{let z ← (simulateQ (aSpec Msg Dg E C).romImpl (val P β)).run c}[Coll H K z.2] ≤
      (K.length + H.card) / (Fintype.card C : ℝ≥0∞) := by
  have hro : ∀ m, ∀ w ∈ support (roStep (hs := aSpec Msg Dg E C) (.inl m) c), ¬ Coll H K w.2 ∧
      (∀ β, w.2 (.inr β) = c (.inr β)) := by
    intro m w hw
    obtain ⟨-, -, hagree⟩ := roStep_support _ c hw
    have h : ∀ β, w.2 (.inr β) = c (.inr β) := fun β ↦ hagree _ (by simp)
    exact ⟨(coll_congr h).not.mpr hc, h⟩
  have hT : ∀ c' : ACache Msg Dg E C, ¬ Coll H K c' → (∀ β, c' (.inr β) = c (.inr β)) →
      Pr{let z ← roStep (hs := aSpec Msg Dg E C) (.inr β) c'}[Coll H K z.2] ≤
        (K.length + H.card) / (Fintype.card C : ℝ≥0∞) := by
    intro c' hc' hagree
    rcases h : c' (.inr β) with _ | t
    · rw [roStep_of_none h, bind_pure_comp, prEvent_map]
      change Pr{let t ← $ᵗ (SpState Dg E C)}[Coll H K (c'.cacheQuery (.inr β) t)] ≤ _
      calc Pr{let t ← $ᵗ (SpState Dg E C)}[Coll H K (c'.cacheQuery (.inr β) t)]
          ≤ Pr{let t ← $ᵗ (SpState Dg E C)}[t.2 ∈ K ++ collCaps H c'] :=
            prEvent_mono _ _ _ fun t ht ↦ (coll_cacheQuery h t ht).resolve_left hc'
        _ ≤ (K ++ collCaps H c').length / (Fintype.card C : ℝ≥0∞) := prEvent_cap_mem_le _
        _ ≤ (K.length + H.card) / (Fintype.card C : ℝ≥0∞) := by
            gcongr
            rw [List.length_append]
            exact_mod_cast Nat.add_le_add_left (length_collCaps_le H c') _
    · rw [roStep_of_some h]
      simp [hc']
  unfold val
  split
  · next m hm =>
    simp only [simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure, StateT.run_pure]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
    obtain ⟨hw1, hw2⟩ := hro m w hw
    simp only [bind_pure_comp, prEvent_map]
    exact hT w.2 hw1 hw2
  · rw [run_hq]
    exact hT c hc fun _ ↦ rfl

/-- The sponge's path queries create a collision with probability at most `(|K| + |H|) / |C|` per
block. -/
theorem prEvent_coll_skel (H : Finset (List (Dg × E))) (K : List C) (pre bs : List (Dg × E))
    (c : ACache Msg Dg E C) (hc : ¬ Coll H K c) :
    Pr{let z ← (simulateQ (aSpec Msg Dg E C).romImpl (skel (C := C) P pre bs)).run c}[
      Coll H K z.2] ≤ bs.length * ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)) := by
  induction bs generalizing pre c with
  | nil => simp [skel, hc]
  | cons B bs ih =>
    simp only [skel, simulateQ_bind, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w ↦ Coll H K w.2) _
      (ε := bs.length * ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)))
      fun w _ hw ↦ ?_).trans ?_
    · rw [drawSt_run, bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun u ↦ ih _ w.2 hw
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm]
      gcongr
      exact prEvent_coll_val P H K _ c hc

/-- The end phase creates a collision with probability at most `(|K| + |H|) / |C|` per block of
the hashed messages. -/
theorem prEvent_coll_endPhase (H : Finset (List (Dg × E))) (K : List C) (ms : List Msg)
    (c : ACache Msg Dg E C) (hc : ¬ Coll H K c) :
    Pr{let z ← (simulateQ (aSpec Msg Dg E C).romImpl (endPhase (C := C) P ms)).run c}[
      Coll H K z.2] ≤
      (ms.map fun m ↦ (P.pad m).length).sum * ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)) := by
  induction ms generalizing c with
  | nil => simp [endPhase, hc]
  | cons m ms ih =>
    simp only [endPhase, simulateQ_bind, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w ↦ Coll H K w.2) _
      (ε := (ms.map fun m ↦ (P.pad m).length).sum *
        ((K.length + H.card) / (Fintype.card C : ℝ≥0∞)))
      fun w _ hw ↦ ih w.2 hw).trans ?_
    rw [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    gcongr
    simpa using prEvent_coll_skel P H K [] (P.pad m) c hc

/-! ## The visible game without path queries -/

/-- The visible game without path queries, with the random oracles' cache in the state. -/
noncomputable abbrev visF : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (StateT (VState Dg E C Msg × ACache Msg Dg E C) ProbComp) :=
  foldRO (visImpl P iv false)

/-- The reachable outcomes of a visible step without path queries. -/
theorem visImpl_false_support (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (vs : VState Dg E C Msg) {z} (hz : z ∈ support ((visImpl P iv false t).run vs)) :
    (z.2.2.1 = (match t with | .inr (.inl m) => m :: vs.2.1 | _ => vs.2.1)) ∧
    (z.2.1.edges.length ≤ vs.1.edges.length + (match t with | .inr (.inr _) => 1 | _ => 0)) ∧
    (z.2.2.2 = true → vs.2.2 = false → ∃ q, t = .inr (.inr q)) := by
  rcases t with n | m | x | y
  · simp only [visImpl] at hz
    rw [StateT.run_monadLift] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨rfl, by simp, fun h h' ↦ by simp_all⟩
  · simp only [visImpl, StateT.run_mk, Bool.false_eq_true, ↓reduceIte,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, -, rfl⟩ := hz
    exact ⟨rfl, by simp, fun h h' ↦ by simp_all⟩
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, r, hr, rfl⟩ := hz
    refine ⟨rfl, ?_, fun _ _ ↦ ⟨_, rfl⟩⟩
    unfold visFwd at hr
    split at hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp
    · split at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨v, -, rfl⟩ := hr; simp
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp
  · simp only [visImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨rfl, ?_, fun _ _ ↦ ⟨_, rfl⟩⟩
    simp only [visInv]; split <;> simp

/-- The reachable outcomes of a folded visible step come from the unfolded step. -/
theorem visF_support (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z} (hz : z ∈ support ((visF P iv t).run s)) :
    ∃ w ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl ((visImpl P iv false t).run s.1)).run
      s.2), z = (w.1.1, (w.1.2, w.2)) := by
  rw [visF, foldRO_run] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

/-- The bookkeeping of the simulator holds along the visible game without path queries. -/
theorem vStruct_visF (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) (hs : VStruct P iv s.1.1 s.2) {z}
    (hz : z ∈ support ((visF P iv t).run s)) : VStruct P iv z.2.1.1 z.2.2 := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv t s hz
  have h := visImpl_false_proj P iv t s.1
  have hw' : ((w.1.1, w.1.2.1), w.2) ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((idealTImpl P t).run s.1.1)).run s.2) := by
    rw [← h, simulateQ_map, StateT.run_map, support_map]
    exact ⟨w, hw, rfl⟩
  exact vStruct_idealT t hs hw'

/-- The size of a visible state: its simulator edges and the blocks of its hashed messages. -/
def vsize (vs : VState Dg E C Msg) : ℕ :=
  vs.1.edges.length + (vs.2.1.map fun m ↦ (P.pad m).length).sum

/-- A visible step raises the size by at most its cost. -/
theorem vsize_visF (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) {z} (hz : z ∈ support ((visF P iv t).run s)) :
    vsize P z.2.1 ≤ vsize P s.1 + queryCost (Dg := Dg) P t := by
  obtain ⟨w, hw, rfl⟩ := visF_support P iv t s hz
  obtain ⟨h1, h2, -⟩ := visImpl_false_support P iv t s.1 (fst_mem_support_of_mem_support_run hw)
  rcases t with n | m | q
  · simp only [vsize, queryCost] at h1 h2 ⊢
    rw [h1]; omega
  · simp only [vsize, queryCost] at h1 h2 ⊢
    rw [h1, List.map_cons, List.sum_cons]; omega
  · simp only [vsize, queryCost] at h1 h2 ⊢
    rw [h1]; omega

/-- A fresh path value's capacity lands in a list with probability at most its length over
`|C|`. -/
theorem prEvent_val_cap_le (β : List (Dg × E)) (c : ACache Msg Dg E C) (h : c (.inr β) = none)
    (L : List C) :
    Pr{let w ← (simulateQ (aSpec Msg Dg E C).romImpl (val P β)).run c}[w.1.2 ∈ L] ≤
      L.length / (Fintype.card C : ℝ≥0∞) := by
  rcases hm : P.unpad β with _ | m
  · rw [val_run_fresh_none P hm c h, bind_pure_comp, prEvent_map]
    exact prEvent_cap_mem_le L
  · rw [val_run_fresh_some P hm c h]
    refine prEvent_bind_le_of_forall_le _ _ _ fun w ↦ ?_
    rw [bind_pure_comp, prEvent_map]
    exact prEvent_cap_mem_le L

/-- The run of a visible forward step without path queries. -/
theorem visImpl_false_fwd_run (x : SpState Dg E C) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((visImpl P iv false (.inr (.inr (.forward x)))).run vs)).run
      c = ($ᵗ (SpState Dg E C)) >>= fun u ↦ (fun w ↦ ((w.1.1, (w.1.2.1, vs.2.1, vs.2.2 ||
        ((forwardLookup vs.1.edges x).isNone && decide (w.1.1.2 ∈ knownC iv vs.1)))), w.2)) <$>
        (simulateQ (aSpec Msg Dg E C).romImpl (visFwd P x u vs.1)).run c := by
  simp only [visImpl, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

/-- The run of a visible inverse step without path queries. -/
theorem visImpl_false_inv_run (y : SpState Dg E C) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (simulateQ (aSpec Msg Dg E C).romImpl ((visImpl P iv false (.inr (.inr (.inverse y)))).run vs)).run
      c = (fun u ↦ (((visInv y u vs.1).1, ((visInv y u vs.1).2, vs.2.1, vs.2.2 ||
        ((inverseLookup vs.1.edges y).isNone && decide (u.2 ∈ knownC iv vs.1)))), c)) <$>
        ($ᵗ (SpState Dg E C)) := by
  simp only [visImpl, StateT.run_mk]
  rw [simulateQ_bind, StateT.run_bind, drawSt_run]
  simp

/-- **A visible collision per step.** A visible step without path queries raises the collision
flag with probability at most its cost times the number of visible capacities over `|C|`. -/
theorem prEvent_visF_bad_le (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : VState Dg E C Msg × ACache Msg Dg E C) (hV : VStruct P iv s.1.1 s.2)
    (hb : ¬ s.1.2.2 = true) :
    Pr{let z ← (visF P iv t).run s}[z.2.1.2.2 = true] ≤
      queryCost (Dg := Dg) P t * ((knownC iv s.1.1).length / (Fintype.card C : ℝ≥0∞)) := by
  rcases t with n | m | q
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
    · exact zero_le
    · obtain ⟨w, hw, rfl⟩ := visF_support P iv _ s hz
      obtain ⟨-, -, h3⟩ := visImpl_false_support P iv _ s.1
        (fst_mem_support_of_mem_support_run hw)
      obtain ⟨q, hq⟩ := h3 h (by simpa using hb)
      simp at hq
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
    · exact zero_le
    · obtain ⟨w, hw, rfl⟩ := visF_support P iv _ s hz
      obtain ⟨-, -, h3⟩ := visImpl_false_support P iv _ s.1
        (fst_mem_support_of_mem_support_run hw)
      obtain ⟨q, hq⟩ := h3 h (by simpa using hb)
      simp at hq
  · simp only [queryCost, Nat.cast_one, one_mul]
    simp only [Bool.not_eq_true] at hb
    rw [visF, foldRO_run, prEvent_map]
    cases q with
    | forward x =>
      rw [visImpl_false_fwd_run]
      rcases hy : forwardLookup s.1.1.edges x with _ | y
      · rcases hch : chainOf s.1.1.chains x with _ | ⟨σ₀, β⟩
        · simp only [visFwd, hy, hch, simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp,
            prEvent_map]
          refine (prEvent_mono _ _ _ fun u hu ↦ ?_).trans (prEvent_cap_mem_le (knownC iv s.1.1))
          simpa [hb] using hu
        · simp only [visFwd_run_rooted P hy hch, Functor.map_map]
          refine prEvent_bind_le_of_forall_le _ _ _ fun u ↦ ?_
          rw [prEvent_map]
          refine (prEvent_mono _ _ _ fun w hw ↦ ?_).trans (prEvent_val_cap_le P _ s.2
            (by by_contra h'; exact rootedPath_notMem hV hy hch (hV.tFresh _ h')) _)
          simpa [hb] using hw
      · simp only [visFwd, hy, simulateQ_pure, StateT.run_pure, map_pure]
        rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_]
        · exact zero_le
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨u, -, rfl⟩ := hz
          simp [hb] at h
    | inverse y =>
      rw [visImpl_false_inv_run, prEvent_map]
      refine (prEvent_mono _ _ _ fun u hu ↦ ?_).trans (prEvent_cap_mem_le (knownC iv s.1.1))
      simp only [hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hu
      exact hu.2

/-! ## The collision bound -/

/-- The hidden paths of a visible state. -/
noncomputable def hiddenSet (vs : VState Dg E C Msg) : Finset (List (Dg × E)) :=
  ((hPaths P vs.2.1).filter fun β ↦ β ∉ vPaths vs.1).toFinset

theorem mem_hiddenSet {vs : VState Dg E C Msg} {β : List (Dg × E)} :
    β ∈ hiddenSet P vs ↔ Hidden P vs β := by
  simp [hiddenSet, Hidden]

theorem card_hiddenSet_le (vs : VState Dg E C Msg) :
    (hiddenSet P vs).card ≤ (vs.2.1.map fun m ↦ (P.pad m).length).sum := by
  unfold hiddenSet
  refine (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans (le_of_eq ?_))
  simp only [hPaths, List.length_flatMap, prefixesOf, List.length_map, List.length_range]

theorem length_knownC (σ : SimState Dg E C) : (knownC iv σ).length = 2 * σ.edges.length + 1 := by
  simp only [knownC, List.length_cons, List.length_flatMap, List.length_cons, List.length_nil]
  induction σ.edges with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- The capacity of a cached path value is the path oracle's answer's. -/
theorem valC_cap {c : ACache Msg Dg E C} {β : List (Dg × E)} {v : SpState Dg E C}
    (h : valC P c β = some v) : ∃ t, c (.inr β) = some t ∧ t.2 = v.2 := by
  unfold valC at h
  split at h
  · obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, ht, rfl⟩
  · exact ⟨v, h, rfl⟩

/-- A hidden collision is a collision among the path oracle's answers at hidden paths. -/
theorem coll_of_EC {vs : VState Dg E C Msg} {c : ACache Msg Dg E C} (h : EC P iv vs c) :
    Coll (hiddenSet P vs) (knownC iv vs.1) c := by
  obtain ⟨β, v, hβ, hv, h⟩ := h
  obtain ⟨t, ht, htv⟩ := valC_cap P hv
  refine ⟨β, (mem_hiddenSet P).mpr hβ, t, ht, ?_⟩
  rcases h with h | ⟨γ, w, hγ, hne, hw, hwv⟩
  · exact Or.inl (htv ▸ h)
  · obtain ⟨t', ht', htw⟩ := valC_cap P hw
    exact Or.inr ⟨γ, (mem_hiddenSet P).mpr hγ, hne, t', ht', by rw [htw, hwv, htv]⟩

/-- No hidden path has a path-oracle answer before the end phase. -/
theorem not_coll_of_vStruct {vs : VState Dg E C Msg} {c : ACache Msg Dg E C}
    (hV : VStruct P iv vs.1 c) (K : List C) : ¬ Coll (hiddenSet P vs) K c := by
  rintro ⟨β, hβ, t, ht, -⟩
  exact ((mem_hiddenSet P).mp hβ).2 (hV.tFresh β (by rw [ht]; simp))

/-- The arithmetic of the hidden-collision bound. -/
theorem hidden_arith {v h q : ℕ} (hq : v + h ≤ q) : h * (2 * v + 1 + h) ≤ q * (q + 1) := by
  nlinarith

/-- The collision bound. In the visible game without path queries followed by the end phase, a
distinguisher of cost at most `q` causes a visible or a hidden collision with probability at most
`(q (2q + 1) + q (q + 1)) / |C|`. -/
theorem prEvent_visRun_le {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) (q : ℕ)
    (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) :
    Pr{let z ← (simulateQ (aSpec Msg Dg E C).romImpl
        (visRun P iv false D (SimState.init iv, [], false))).run ∅}[
      z.1.2.2.2 = true ∨ EC P iv z.1.2 z.2] ≤
      (q * (2 * q + 1) + q * (q + 1) : ℕ) / (Fintype.card C : ℝ≥0∞) := by
  set vs₀ : VState Dg E C Msg := (SimState.init iv, [], false)
  have hfold := run_simulateQ_foldRO (visImpl P iv false) D vs₀ (∅ : ACache Msg Dg E C)
  simp only [visRun, simulateQ_bind, StateT.run_bind]
  rw [hfold, bind_map_left]
  have hinit : VStruct P iv vs₀.1 (∅ : ACache Msg Dg E C) := vStruct_init
  have hbad : Pr{let z ← (simulateQ (visF P iv) D).run (vs₀, ∅)}[z.2.1.2.2 = true] ≤
      q * ((2 * q + 1 : ℕ) / (Fintype.card C : ℝ≥0∞)) := by
    have := prEvent_run_bad_le (spec' := unifSpec) (visF P iv) (fun s ↦ s.1.2.2 = true)
      (fun s ↦ VStruct P iv s.1.1 s.2) (queryCost (Dg := Dg) P) (fun s ↦ vsize P s.1) q
      ((2 * q + 1 : ℕ) / (Fintype.card C : ℝ≥0∞))
      (fun t s hs z hz ↦ vStruct_visF P iv t s hs hz)
      (fun t s _ z hz ↦ vsize_visF P iv t s hz)
      (fun t s hs hb hN ↦ (prEvent_visF_bad_le P iv t s hs hb).trans (by
        gcongr
        rw [length_knownC]
        have : s.1.1.edges.length ≤ vsize P s.1 := Nat.le_add_right _ _
        omega)) D q hD (vs₀, ∅) hinit (by simp [vsize, vs₀, SimState.init])
    simpa [vs₀] using this
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z ↦ z.2.1.2.2 = true) _
    (ε := (q * (q + 1) : ℕ) / (Fintype.card C : ℝ≥0∞)) fun z hz hzb ↦ ?_).trans ?_
  · -- the hidden collisions in the end phase
    have hV := simulateQ_run_preserves_inv_of_query (spec' := unifSpec) (visF P iv)
      (fun s ↦ VStruct P iv s.1.1 s.2) (fun t s hs z hz ↦ vStruct_visF P iv t s hs hz) D _
      hinit z hz
    have hsize := size_le_of_mem_support_run (spec' := unifSpec) (visF P iv)
      (fun s ↦ VStruct P iv s.1.1 s.2) (queryCost (Dg := Dg) P) (fun s ↦ vsize P s.1)
      (fun t s hs z hz ↦ vStruct_visF P iv t s hs hz) (fun t s _ z hz ↦ vsize_visF P iv t s hz)
      D q hD hinit z hz
    simp only [vsize, vs₀, SimState.init, List.length_nil, List.map_nil, List.sum_nil,
      add_zero, zero_add] at hsize
    simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, Functor.map_map]
    refine (prEvent_mono _ _ _ fun w hw ↦ ?_).trans
      ((prEvent_coll_endPhase P (hiddenSet P z.2.1) (knownC iv z.2.1.1) z.2.1.2.1 z.2.2
        (not_coll_of_vStruct P iv hV _)).trans ?_)
    · rcases hw with hw | hw
      · exact absurd hw hzb
      · exact coll_of_EC P iv hw
    · rw [mul_div_assoc']
      gcongr
      have h1 := card_hiddenSet_le P z.2.1
      rw [length_knownC]
      set h := (z.2.1.2.1.map fun m ↦ (P.pad m).length).sum
      calc (h : ℝ≥0∞) * ((2 * z.2.1.1.edges.length + 1 : ℕ) + (hiddenSet P z.2.1).card)
          ≤ (h : ℝ≥0∞) * ((2 * z.2.1.1.edges.length + 1 : ℕ) + h) := by gcongr
        _ = ((h * (2 * z.2.1.1.edges.length + 1 + h) : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast hidden_arith hsize
  · rw [Nat.cast_add, ENNReal.add_div]
    gcongr
    refine hbad.trans (le_of_eq ?_)
    rw [mul_div_assoc', Nat.cast_mul]

end Setting

end Common.TwoHash
end

end

section

@[expose] public section

/-! # Indifferentiability of the sponge from a random oracle

**Theorem** (`indifferentiability`). Let `D` be a distinguisher that makes at most `q` calls to
the permutation in all (its own forward and inverse queries, and the sponge's calls for its
hash queries, `|pad m|` per message `m`: `queryCost`). For every event `p` of its output,

  `|Pr[D^{sponge^π, π, π⁻¹} ∈ p] − Pr[D^{H, S^H} ∈ p]|`
  `  ≤ q · q / |S| + (q (2q + 1) + q (q + 1)) / |C|`

where `π` is a uniformly random permutation of the state type `S = (Dg × E) × C`, `H` a random
oracle, `S` the simulator of `Common.TwoHash.Indifferentiability.Games`, and `|C|` the number of capacities
(`indiffBound`). This is the indifferentiability of the sponge construction of Bertoni, Daemen,
Peeters and Van Assche (EUROCRYPT 2008) with inverse queries, for an output of several squeezes,
each a projection of the rate.

The proof chains the games of the previous modules:

1. the real world over a random permutation and over a random function differ by `q² / |S|`
   (`realGame_funGame_le`);
2. the real world over a random function is the combined game answering with its full view
   (`combReal_run_evalDistEq`);
3. the combined game's two sides are identical until their answers differ (`diff`), which
   requires a visible or a hidden collision (`diff_imp_bad_or_EC`);
4. the collisions have the same probability once the sponge's path queries are postponed
   (`visRun_true_evalDistEq_false`), where they are at most `(q (2q + 1) + q (q + 1)) / |C|`
   (`prEvent_visRun_le`);
5. the combined game's ideal side is the ideal world (`map_run_combIdeal`,
   `map_run_visImpl_false`, `idealTGame_evalDistEq_idealGame`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common.TwoHash


/-- **The indifferentiability bound** for `q` permutation calls, `nS` states and `nC` capacities:
`q · q / nS + (q (2q + 1) + q (q + 1)) / nC`. -/
noncomputable def _root_.Common.indiffBound (nS nC q : ℕ) : ℝ≥0∞ :=
  q * (q / (nS : ℝ≥0∞)) + ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / nC

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-- While no answer has differed, the combined game's two answers agree. -/
theorem combStep_answer_eq (t : (dSpec Msg Dg (SpState Dg E C)).Domain) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) {w} (hw : w ∈ support ((simulateQ (aSpec Msg Dg E C).romImpl
      ((combStep P iv t).run cs)).run c)) :
    (w.1.2.diff = false → w.1.1.1 = w.1.1.2) ∧ (cs.diff = true → w.1.2.diff = true) := by
  rcases t with n | m | x | y
  · rw [combStep_inl_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact ⟨fun _ ↦ rfl, id⟩
  · obtain ⟨w', c₁, ds, -, -, hz⟩ := combHash_support P iv m cs c hw
    rw [hz]
    simp only [hashOut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ by simp [h]⟩
  · obtain ⟨u, r, -, hz⟩ := combFwd_support P iv x cs c hw
    rw [hz]
    simp only [fwdOut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ by simp [h]⟩
  · obtain ⟨u, rfl⟩ := combInv_support iv y cs c hw
    simp only [invOut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ by simp [h]⟩

/-- One step of the folded combined game answering with the simulator. -/
theorem foldIdeal_run (t : (dSpec Msg Dg (SpState Dg E C)).Domain) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    ((foldIdeal P iv) t).run (cs, c) = (fun z ↦ (z.1.1.2, (z.1.2, z.2))) <$>
      (simulateQ (aSpec Msg Dg E C).romImpl ((combStep P iv t).run cs)).run c := by
  rw [foldIdeal, foldRO_run]
  simp [combIdeal, StateT.run_map, simulateQ_map, Functor.map_map]

/-- The combined game's two answers agree on every step that does not raise `diff`. -/
theorem comb_agree (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : CState Dg E C Msg × ACache Msg Dg E C) (r : _ → Prop) :
    Pr{let z ← ((foldReal P iv) t).run s}[r z ∧ ¬ z.2.1.diff = true] =
      Pr{let z ← ((foldIdeal P iv) t).run s}[r z ∧ ¬ z.2.1.diff = true] := by
  rw [foldReal_run, foldIdeal_run, prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun w hw ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    rw [← (combStep_answer_eq P iv t s.1 s.2 hw).1 (by simpa using h2)]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [(combStep_answer_eq P iv t s.1 s.2 hw).1 (by simpa using h2)]
    exact ⟨h1, h2⟩

/-- A differing answer stays recorded. -/
theorem comb_mono (sel : (t : (dSpec Msg Dg (SpState Dg E C)).Domain) →
      (dSpec Msg Dg (SpState Dg E C)).Range t × (dSpec Msg Dg (SpState Dg E C)).Range t →
        (dSpec Msg Dg (SpState Dg E C)).Range t)
    (t : (dSpec Msg Dg (SpState Dg E C)).Domain) (s : CState Dg E C Msg × ACache Msg Dg E C)
    (hs : s.1.diff = true) {z}
    (hz : z ∈ support ((foldRO (fun t ↦ sel t <$> combStep P iv t) t).run s)) :
    z.2.1.diff = true := by
  obtain ⟨w, hw, hz2⟩ := mem_support_fold_comb P iv t s sel hz
  rw [hz2]
  exact (combStep_answer_eq P iv t s.1 s.2 hw).2 hs

/-- The collision probability of the combined game's ideal side is bounded. -/
theorem prEvent_comb_bad_or_EC_le {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) :
    Pr{let z ← (simulateQ (foldIdeal P iv) D).run ((CState.init iv : CState Dg E C Msg), ∅)}[
      z.2.1.bad = true ∨ EC P iv z.2.1.vis z.2.2] ≤
      ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  calc _ = Pr{let z ← (simulateQ (aSpec Msg Dg E C).romImpl
        ((simulateQ (visImpl P iv true) D).run (SimState.init iv, [], false))).run ∅}[
        z.1.2.2.2 = true ∨ EC P iv z.1.2 z.2] := ?_
    _ ≤ Pr{let z ← (simulateQ (aSpec Msg Dg E C).romImpl
        (visRun P iv false D (SimState.init iv, [], false))).run ∅}[
        z.1.2.2.2 = true ∨ EC P iv z.1.2 z.2] := ?_
    _ ≤ _ := prEvent_visRun_le P iv D q hD
  · -- the folded ideal side is the visible game with path queries
    have h1 := run_simulateQ_foldRO (combIdeal P iv) D (CState.init iv : CState Dg E C Msg)
      (∅ : ACache Msg Dg E C)
    have h2 := map_run_combIdeal P iv D (CState.init iv : CState Dg E C Msg)
    have h3 := congrArg (fun X ↦ (simulateQ (aSpec Msg Dg E C).romImpl X).run
      (∅ : ACache Msg Dg E C)) h2
    simp only [simulateQ_map, StateT.run_map] at h3
    rw [h1, Functor.map_map] at h3
    have h4 := congrArg (fun X ↦ Pr{let z ← X}[z.1.2.2.2 = true ∨ EC P iv z.1.2 z.2]) h3
    simp only [prEvent_map] at h4
    exact h4
  · -- the end phase only adds cached answers
    rw [← (visRun_true_evalDistEq_false P iv D _ ∅).prEvent_eq]
    simp only [visRun, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    conv_lhs => rw [← bind_pure ((simulateQ (aSpec Msg Dg E C).romImpl
      ((simulateQ (visImpl P iv true) D).run (SimState.init iv, [], false))).run ∅)]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w _ ↦ ?_
    classical
    by_cases hw : w.1.2.2.2 = true ∨ EC P iv w.1.2 w.2
    · rw [prEvent_pure, prEvent_eq_one_of_forall_mem_support _ _ fun z hz ↦ ?_]
      · simp [hw]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨e, he, rfl⟩ := hz
        have hle := (endPhase_support P _ w.2 he).1
        rcases hw with hw | ⟨β, v, hβ, hv, h⟩
        · exact Or.inl hw
        · refine Or.inr ⟨β, v, hβ, valC_mono P hle hv, ?_⟩
          rcases h with h | ⟨γ, w', hγ, hne, hw', hwv⟩
          · exact Or.inl h
          · exact Or.inr ⟨γ, w', hγ, hne, valC_mono P hle hw', hwv⟩
    · simp [hw]

/-- The output of a visible game run with the end phase is the output of the run without it. -/
theorem visRun_output (pre : Bool) {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (vs : VState Dg E C Msg) (c : ACache Msg Dg E C) :
    (fun z ↦ z.1.1) <$> (simulateQ (aSpec Msg Dg E C).romImpl (visRun P iv pre D vs)).run c =ᵈ
      (simulateQ (aSpec Msg Dg E C).romImpl ((simulateQ (visImpl P iv pre) D).run' vs)).run' c := by
  simp only [visRun, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind,
    map_pure, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun w ↦ EvalDistEq.bind_const _ _

/-- The combined game's ideal side is the ideal world. -/
theorem foldIdeal_evalDistEq_idealGame {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    (simulateQ (foldIdeal P iv) D).run' ((CState.init iv : CState Dg E C Msg), ∅) =ᵈ
      idealGame P iv D := by
  rw [foldIdeal, ← run'_simulateQ_foldRO]
  have h2 := map_run_combIdeal P iv D (CState.init iv : CState Dg E C Msg)
  have hv : (simulateQ (combIdeal P iv) D).run' (CState.init iv : CState Dg E C Msg) =
      (simulateQ (visImpl P iv true) D).run' (SimState.init iv, [], false) := by
    have h2' : Prod.map id CState.vis <$> (simulateQ (combIdeal P iv) D).run
        (CState.init iv : CState Dg E C Msg) =
        (simulateQ (visImpl P iv true) D).run (SimState.init iv, [], false) := h2
    rw [StateT.run'_eq, StateT.run'_eq, ← h2', Functor.map_map]
    rfl
  have hf : (simulateQ (visImpl P iv false) D).run' ((SimState.init iv : SimState Dg E C),
      ([] : List Msg), false) = (simulateQ (idealTImpl P) D).run' (SimState.init iv) := by
    have h3 : Prod.map id Prod.fst <$> (simulateQ (visImpl P iv false) D).run
        ((SimState.init iv : SimState Dg E C), ([] : List Msg), false) =
        (simulateQ (idealTImpl P) D).run (SimState.init iv) :=
      map_run_visImpl_false P iv D _
    rw [StateT.run'_eq, StateT.run'_eq, ← h3, Functor.map_map]
    rfl
  rw [hv]
  calc _ =ᵈ (fun z ↦ z.1.1) <$> (simulateQ (aSpec Msg Dg E C).romImpl
        (visRun P iv true D (SimState.init iv, [], false))).run ∅ :=
          (visRun_output P iv _ D _ _).symm
    _ =ᵈ (fun z ↦ z.1.1) <$> (simulateQ (aSpec Msg Dg E C).romImpl
        (visRun P iv false D (SimState.init iv, [], false))).run ∅ :=
          (visRun_true_evalDistEq_false P iv D _ _).map _
    _ =ᵈ _ := visRun_output P iv _ D _ _
    _ = _ := by rw [hf]
    _ =ᵈ _ := idealTGame_evalDistEq_idealGame P iv D

/-- Indifferentiability of the sponge (Bertoni, Daemen, Peeters, Van Assche, EUROCRYPT 2008, with
inverse queries and squeezed outputs). For a distinguisher `D` making at most `q` permutation calls
in all (its own and the sponge's: `queryCost`), every event of its output has probabilities in the
real world (the sponge over a random permutation `π`, with `π` and `π⁻¹`) and in the ideal world (a
random oracle, `π` and `π⁻¹` answered by the simulator) within `indiffBound |S| |C| q`. -/
theorem indifferentiability {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) (p : α → Prop) :
    Pr{let a ← realGame P iv D}[p a] ≤ Pr{let a ← idealGame P iv D}[p a] +
        indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q ∧
      Pr{let a ← idealGame P iv D}[p a] ≤ Pr{let a ← realGame P iv D}[p a] +
        indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q := by
  set s₀ := ((CState.init iv : CState Dg E C Msg), (∅ : ACache Msg Dg E C))
  obtain ⟨hRF, hFR⟩ := realGame_funGame_le P iv D q hD p
  have hFun := (combReal_run_evalDistEq P iv D).prEvent_eq p
  have hIdeal := (foldIdeal_evalDistEq_idealGame P iv D).prEvent_eq p
  have hRI := prEvent_run_le_add_bad (spec' := unifSpec) (foldReal P iv) (foldIdeal P iv)
    (fun s ↦ s.1.diff = true) (fun t s _ r ↦ comb_agree P iv t s r)
    (fun t s hs z hz ↦ comb_mono P iv (fun _ p ↦ p.1) t s hs hz)
    (fun t s hs z hz ↦ comb_mono P iv (fun _ p ↦ p.2) t s hs hz) D s₀ p
  have hIR := prEvent_run_le_add_bad (spec' := unifSpec) (foldIdeal P iv) (foldReal P iv)
    (fun s ↦ s.1.diff = true) (fun t s _ r ↦ (comb_agree P iv t s r).symm)
    (fun t s hs z hz ↦ comb_mono P iv (fun _ p ↦ p.2) t s hs hz)
    (fun t s hs z hz ↦ comb_mono P iv (fun _ p ↦ p.1) t s hs hz) D s₀ p
  have hbadEq := ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq (spec' := unifSpec)
    (foldReal P iv) (foldIdeal P iv) (fun s ↦ s.1.diff = true) (fun t s _ r ↦ comb_agree P iv t s r)
    (fun t s hs z hz ↦ comb_mono P iv (fun _ p ↦ p.1) t s hs hz)
    (fun t s hs z hz ↦ comb_mono P iv (fun _ p ↦ p.2) t s hs hz) D s₀
  have hdiff : Pr{let z ← (simulateQ (foldIdeal P iv) D).run s₀}[z.2.1.diff = true] ≤
      ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) :=
    (prEvent_mono_of_support _ _ _ fun z hz h ↦
      diff_imp_bad_or_EC P iv (fun _ p ↦ p.2) D hz h).trans (prEvent_comb_bad_or_EC_le P iv D q hD)
  rw [StateT.run'_eq, prEvent_map] at hFun hIdeal
  unfold indiffBound
  constructor
  · calc _ ≤ _ := hRF
      _ = Pr{let z ← (simulateQ (foldReal P iv) D).run s₀}[p z.1] +
          q * (q / (Fintype.card (SpState Dg E C) : ℝ≥0∞)) := by rw [← hFun]
      _ ≤ (Pr{let z ← (simulateQ (foldIdeal P iv) D).run s₀}[p z.1] +
          Pr{let z ← (simulateQ (foldIdeal P iv) D).run s₀}[z.2.1.diff = true]) +
          q * (q / (Fintype.card (SpState Dg E C) : ℝ≥0∞)) := by gcongr
      _ ≤ _ := by
          rw [hIdeal, add_assoc]
          exact add_le_add le_rfl ((add_comm _ _).le.trans (add_le_add le_rfl hdiff))
  · calc _ = Pr{let z ← (simulateQ (foldIdeal P iv) D).run s₀}[p z.1] := hIdeal.symm
      _ ≤ Pr{let z ← (simulateQ (foldReal P iv) D).run s₀}[p z.1] +
          Pr{let z ← (simulateQ (foldReal P iv) D).run s₀}[z.2.1.diff = true] := hIR
      _ ≤ _ := by
          rw [hFun, hbadEq]
          refine (add_le_add hFR hdiff).trans (le_of_eq ?_)
          rw [add_assoc]

end Setting

end Common.TwoHash
end

end
