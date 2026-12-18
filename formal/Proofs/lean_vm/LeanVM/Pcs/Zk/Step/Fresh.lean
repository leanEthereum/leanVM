module

public import LeanVM.Pcs.Zk.Hybrids
public import Common.Keccak
public import Common.TwoHash.Indiff.Support

/-!
# The oracles of the Merkle-lazy game, a call at a time

The Merkle-lazy game runs against the indifferentiability simulator over two lazily sampled
random oracles, `H` and `F` (`lazyImpl plainBase`). This file reads that run a call at a time,
for any computation and from any state of the simulator and of the cache.

* `runS`: the run from a state of the simulator and a cache; `runS_hash`, `runS_perm`,
  `runS_liftCoins`, `runS_note`, `runS_program`: the run of each call.
* `simStep`: the simulator's answer to a call of `π` or `π⁻¹`; `simStep_hit`: an input it
  answered before gets the same answer, and nothing changes.
* `Sized`: the simulator holds at most `N` edges and the cache at most `N` answers. A computation
  of cost `Q` (`callCost`: one for each call of `π`, `π⁻¹`, `H` and each programmed point) takes a
  state of size `N` to states of size `N + Q` (`sized_of_mem_support_runS`).
* `simKey`: the point at which the simulator asks `H` or `F` to answer a new input of `π`.
  `FreshAt`: the input is no edge and that point has no answer. `simStep_fresh`: such a call is
  answered by a uniform state, and the state after it is described.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The run -/

/-- The run of a computation of the Merkle-lazy game's oracles from the states of the two random
oracles. -/
noncomputable abbrev runS {α : Type} (x : OracleComp LSpec α) (s : RomSim) (c : RomCache) :
    ProbComp ((α × RomSim) × RomCache) :=
  ((simulateQ (lazyImpl plainBase) x).run s).run c

theorem runS_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) (s : RomSim)
    (c : RomCache) :
    runS (x >>= f) s c = runS x s c >>= fun w ↦ runS (f w.1.1) w.1.2 w.2 := by
  simp only [runS, simulateQ_bind, StateT.run_bind]

theorem runS_pure {α : Type} (a : α) (s : RomSim) (c : RomCache) :
    runS (pure a) s c = pure ((a, s), c) := by
  simp only [runS, simulateQ_pure, StateT.run_pure]

theorem runS_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) (s : RomSim) (c : RomCache) :
    runS (f <$> x) s c = (fun w ↦ ((f w.1.1, w.1.2), w.2)) <$> runS x s c := by
  simp only [runS, simulateQ_map, StateT.run_map]

/-- The run of one query is its implementation's. -/
theorem runS_query (t : LSpec.Domain) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query t)) s c = ((lazyImpl plainBase t).run s).run c := by
  simp only [runS, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]

/-! ## The simulator's step -/

/-- **The simulator's answer** to a call of `π` or `π⁻¹`, against the two random oracles. -/
noncomputable abbrev simStep (q : Common.PermutationQuery Common.KState320) (s : RomSim)
    (c : RomCache) : ProbComp ((Common.KState320 × RomSim) × RomCache) :=
  (simulateQ HFS.romImpl
    ((Common.simulator2 (Msg := Bytes) Common.padding320 q).run s)).run c

/-! ## One call -/

/-- **A call of SHAKE256-320** is a step of the random oracle `H` at the input of the hash for
the data, the simulator untouched. -/
theorem runS_hash (data : Bytes) (s : RomSim) (c : RomCache) :
    runS (lazyOps.hash data) s c =
      (fun w ↦ ((digest320Equiv.symm w.1, s), w.2)) <$>
        Common.roStep (hs := HFS) (.inl (hKey data)) c := by
  rw [show lazyOps.hash data = liftM (LSpec.query (.inl (.inr (.inl data)))) from rfl,
    runS_query]
  simp only [lazyImpl, plainBase, toRSpec, StateT.run_mk, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_map,
    StateT.run_monadLift, monadLift_self, Common.run_hq, bind_pure_comp, Functor.map_map]
  rfl

/-- **A call of `π` or `π⁻¹`** is the simulator's step on the bytes of the state. -/
theorem runS_permQuery (q : Common.PermutationQuery KeccakState) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query (.inl (.inr (.inr q))))) s c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$>
        simStep (RpmVcv.mapQ state320Equiv q) s c := by
  rw [runS_query]
  simp only [lazyImpl, plainBase, toRSpec, StateT.run_mk, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_map]

/-- **A call of `π`** is the simulator's step on the bytes of the state. -/
theorem runS_perm (x : KeccakState) (s : RomSim) (c : RomCache) :
    runS (lazyOps.perm x) s c =
      (fun w ↦ ((state320Equiv.symm w.1.1, w.1.2), w.2)) <$>
        simStep (.forward (state320Equiv x)) s c :=
  runS_permQuery (.forward x) s c

/-- **Recording the leaves of a planted tree** changes nothing. -/
theorem runS_note (leaves : List Bytes) (s : RomSim) (c : RomCache) :
    runS (lazyOps.note leaves) s c = pure (((), s), c) := by
  rw [show lazyOps.note leaves = liftM (LSpec.query (.inr (.inr leaves))) from rfl, runS_query]
  simp [lazyImpl, plainBase]

/-- **Programming `H` at a point** writes the answer in the cache, at the input of the hash for
the point. -/
theorem runS_program (data : Bytes) (digest : Digest320) (s : RomSim) (c : RomCache) :
    runS (lazyOps.program data digest) s c =
      pure (((), s), c.cacheQuery (.inl (hKey data)) (digest320Equiv digest)) := by
  rw [show lazyOps.program data digest = liftM (LSpec.query (.inr (.inl (data, digest)))) from rfl,
    runS_query]
  simp [lazyImpl, plainBase]

/-- A coin of the game is a uniform draw, the states untouched. -/
theorem runS_coin (n : Nat) (s : RomSim) (c : RomCache) :
    runS (liftM (LSpec.query (.inl (.inl n)))) s c = (fun i ↦ ((i, s), c)) <$> $[0..n] := by
  rw [runS_query]
  simp only [lazyImpl, toRSpec, StateT.run_mk, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, Common.advImpl2, StateT.run_monadLift, monadLift_self,
    plainBase, bind_pure_comp]
  rfl

/-- **Coins** are drawn as they are, the states untouched. -/
theorem runS_liftCoins {α : Type} (coins : Rpm.Coins α) (s : RomSim) (c : RomCache) :
    runS (lazyOps.lift (Rpm.liftCoins coins)) s c = (fun a ↦ ((a, s), c)) <$> coins.toProbComp := by
  induction coins with
  | pure a => exact (runS_pure a s c).trans (by simp)
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, runS_bind, runS_coin, Rpm.Coins.toProbComp_query, bind_map_left, map_bind]
    exact bind_congr fun i ↦ ih i

/-! ## The simulator's step, case by case -/

/-- **An input of `π` the simulator answered before** gets the same answer, and nothing
changes. -/
theorem simStep_hit {s : RomSim} {x y : Common.KState320} (c : RomCache)
    (h : Common.forwardLookup s.edges x = some y) :
    simStep (.forward x) s c = pure ((y, s), c) := by
  simp only [simStep, Common.simulator2, StateT.run_mk, h, simulateQ_pure, StateT.run_pure]

/-- **A new input of `π` at the end of a padded path**: the digest of the answer is `H` of the
padded message, the rest of the answer is uniform, and the answer is rooted. -/
theorem simStep_of_unpad_some {s : RomSim} {x r : Common.KState320} {β : List Common.KBlock320}
    {m : Bytes} (c : RomCache) (hx : Common.forwardLookup s.edges x = none)
    (hch : Common.chainOf s.chains x = some (r, β))
    (hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) = some m) :
    simStep (.forward x) s c =
      Common.roStep (hs := HFS) (.inl m) c >>= fun w ↦
        ($ᵗ (Common.KRest320 × Common.KCap)) >>= fun ec ↦
          pure ((((w.1, ec.1), ec.2), ⟨(x, ((w.1, ec.1), ec.2)) :: s.edges,
            (((w.1, ec.1), ec.2), β ++ [Common.blockTo r x]) :: s.chains⟩), w.2) := by
  simp only [simStep, Common.simulator2, StateT.run_mk, hx, hch, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, Common.rootedAnswer2_run_some _ hm, bind_assoc, pure_bind]

/-- **A new input of `π` on a rooted path that pads no message**: the answer is `F` of the input,
and it is rooted. -/
theorem simStep_of_unpad_none {s : RomSim} {x r : Common.KState320} {β : List Common.KBlock320}
    (c : RomCache) (hx : Common.forwardLookup s.edges x = none)
    (hch : Common.chainOf s.chains x = some (r, β))
    (hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) = none) :
    simStep (.forward x) s c =
      Common.roStep (hs := HFS) (.inr x) c >>= fun w ↦
        pure ((w.1, ⟨(x, w.1) :: s.edges, (w.1, β ++ [Common.blockTo r x]) :: s.chains⟩), w.2) := by
  simp only [simStep, Common.simulator2, StateT.run_mk, hx, hch, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, Common.rootedAnswer2_run_none _ hm]
  rfl

/-- **A new input of `π` on no rooted path**: the answer is `F` of the input. -/
theorem simStep_of_chain_none {s : RomSim} {x : Common.KState320} (c : RomCache)
    (hx : Common.forwardLookup s.edges x = none) (hch : Common.chainOf s.chains x = none) :
    simStep (.forward x) s c =
      Common.roStep (hs := HFS) (.inr x) c >>= fun w ↦
        pure ((w.1, ⟨(x, w.1) :: s.edges, s.chains⟩), w.2) := by
  simp only [simStep, Common.simulator2, StateT.run_mk, hx, hch, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, Common.fQuery_run]
  rfl

/-- **An input of `π⁻¹` the simulator answered before** gets the same answer, and nothing
changes. -/
theorem simStep_inverse_hit {s : RomSim} {x y : Common.KState320} (c : RomCache)
    (h : Common.inverseLookup s.edges y = some x) :
    simStep (.inverse y) s c = pure ((x, s), c) := by
  simp only [simStep, Common.simulator2, StateT.run_mk, h, simulateQ_pure, StateT.run_pure]

/-- **A new input of `π⁻¹`** gets a uniform answer, and the cache is untouched. -/
theorem simStep_inverse_new {s : RomSim} {y : Common.KState320} (c : RomCache)
    (h : Common.inverseLookup s.edges y = none) :
    simStep (.inverse y) s c =
      ($ᵗ Common.KState320) >>= fun x ↦ pure ((x, ⟨(x, y) :: s.edges, s.chains⟩), c) := by
  simp only [simStep, Common.simulator2, StateT.run_mk, h, simulateQ_bind, StateT.run_bind,
    simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure, bind_map_left]

/-- **A step of the simulator adds at most one edge and one answer of the cache.** -/
theorem simStep_support (q : Common.PermutationQuery Common.KState320) (s : RomSim) (c : RomCache)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) :
    w.1.2.edges.length ≤ s.edges.length + 1 ∧ ∃ t : HFS.Domain, ∀ t', t' ≠ t → w.2 t' = c t' := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact ⟨by simp, .inl [], fun _ _ ↦ rfl⟩
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨by simp, .inl [], fun _ _ ↦ rfl⟩
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact ⟨by simp, .inr x, (Common.roStep_support _ c hv).2.2⟩
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          exact ⟨by simp, .inr x, (Common.roStep_support _ c hv).2.2⟩
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, ec, -, rfl⟩ := hw
          exact ⟨by simp, .inl m, (Common.roStep_support _ c hv).2.2⟩
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨by simp, .inl [], fun _ _ ↦ rfl⟩

/-! ## The size of the states -/

/-- **The points at which a cache holds an answer are in a list.** -/
def KeysWithin (c : RomCache) (L : List HFS.Domain) : Prop := ∀ t, c t ≠ none → t ∈ L

theorem KeysWithin.mono {c : RomCache} {L L' : List HFS.Domain} (h : KeysWithin c L)
    (hL : L ⊆ L') : KeysWithin c L' := fun t ht ↦ hL (h t ht)

/-- A cache that differs from another at one point has its points in the list with that one. -/
theorem KeysWithin.cons {c c' : RomCache} {L : List HFS.Domain} (h : KeysWithin c L)
    {t : HFS.Domain} (ht : ∀ t', t' ≠ t → c' t' = c t') : KeysWithin c' (t :: L) := by
  intro t' ht'
  by_cases e : t' = t
  · exact e ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h t' (by rwa [← ht t' e]))

theorem KeysWithin.cacheQuery {c : RomCache} {L : List HFS.Domain} (h : KeysWithin c L)
    (t : HFS.Domain) (v : HFS.Range t) : KeysWithin (c.cacheQuery t v) (t :: L) :=
  h.cons fun _ ht' ↦ QueryCache.cacheQuery_of_ne c v ht'

/-- The empty cache holds no answer. -/
theorem keysWithin_empty : KeysWithin (∅ : RomCache) [] := fun _ ht ↦ absurd rfl ht

/-- **The states have size at most `N`**: the simulator holds at most `N` edges, and the cache of
`H` and `F` at most `N` answers. -/
def Sized (N : Nat) (s : RomSim) (c : RomCache) : Prop :=
  s.edges.length ≤ N ∧ ∃ L : List HFS.Domain, L.length ≤ N ∧ KeysWithin c L

theorem Sized.mono {N N' : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (hN : N ≤ N') :
    Sized N' s c :=
  ⟨h.1.trans hN, h.2.imp fun _ hL ↦ ⟨hL.1.trans hN, hL.2⟩⟩

/-- The first states have size `0`. -/
theorem sized_init : Sized 0 (Common.SimState.init Common.KState320.zero) ∅ :=
  ⟨le_rfl, [], le_rfl, keysWithin_empty⟩

/-- **The cost of a call in entries of the states**: one for a call of `π`, of `π⁻¹`, of `H`, and
for a programmed point; none for a coin and for the record of a planted tree. -/
def callCost : LSpec.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

/-- **A call adds at most its cost to the size of the states.** -/
theorem sized_query {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c) (t : LSpec.Domain) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c), Sized (N + callCost t) w.1.2 w.2 := by
  obtain ⟨he, L, hL, hk⟩ := h
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact ⟨he, L, hL, hk⟩
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨by simp [callCost]; omega, _ :: L, by simp [callCost]; omega,
      hk.cons (Common.roStep_support _ c hv).2.2⟩
  · rw [runS_permQuery] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨h1, t, ht⟩ := simStep_support _ s c hv
    exact ⟨by simp [callCost]; omega, t :: L, by simp [callCost]; omega, hk.cons ht⟩
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨by simp [callCost]; omega, _ :: L, by simp [callCost]; omega, hk.cacheQuery _ _⟩
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨he, L, hL, hk⟩

/-- **A computation of cost at most `Q` takes states of size `N` to states of size `N + Q`.** -/
theorem sized_of_mem_support_runS {α : Type} (X : OracleComp LSpec α) {Q N : Nat} {s : RomSim}
    {c : RomCache} (hX : Common.QueryCostAtMost X callCost Q) (h : Sized N s c) :
    ∀ w ∈ support (runS X s c), Sized (N + Q) w.1.2 w.2 := by
  induction X using OracleComp.inductionOn generalizing Q N s c with
  | pure a =>
    intro w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact h.mono (Nat.le_add_right _ _)
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    exact (ih v.1.1 (hX.2 v.1.1) (sized_query h t v hv) w hw).mono (by omega)

/-! ## A new input of `π` -/

/-- **The point at which the simulator asks for the answer to a new input of `π`**: `H` at the
message its rooted path pads, if it pads one, and `F` at the input otherwise. -/
def simKey (s : RomSim) (x : Common.KState320) : HFS.Domain :=
  match Common.chainOf s.chains x with
  | some (r, β) =>
    match Common.padding320.unpad (β ++ [Common.blockTo r x]) with
    | some m => .inl m
    | none => .inr x
  | none => .inr x

/-- On a path that pads no message the simulator asks `F` at the input. -/
theorem simKey_of_unpad_none {s : RomSim} {x : Common.KState320}
    (h : ∀ r β, Common.chainOf s.chains x = some (r, β) →
      Common.padding320.unpad (β ++ [Common.blockTo r x]) = none) :
    simKey s x = .inr x := by
  unfold simKey
  split
  · next r β hch => rw [h r β hch]
  · rfl

/-- The rooted path of an input depends on its capacity alone. -/
theorem chainOf_eq_of_cap {chains : List (Common.KState320 × List Common.KBlock320)}
    {x x' : Common.KState320} (h : x.2 = x'.2) :
    Common.chainOf chains x = Common.chainOf chains x' := by
  simp only [Common.chainOf, h]

/-- **Two inputs of one capacity are asked at different points.** -/
theorem simKey_inj {s : RomSim} {x x' : Common.KState320} (hcap : x.2 = x'.2)
    (h : simKey s x = simKey s x') : x = x' := by
  have hch := chainOf_eq_of_cap (chains := s.chains) hcap
  unfold simKey at h
  rw [← hch] at h
  rcases hc : Common.chainOf s.chains x with _ | ⟨r, β⟩
  · simpa [hc] using h
  · simp only [hc] at h
    rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m <;>
      rcases hm' : Common.padding320.unpad (β ++ [Common.blockTo r x']) with _ | m' <;>
      simp only [hm, hm'] at h
    · simpa using h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · obtain rfl : m = m' := by simpa using h
      have e := ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm).symm.trans
        ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm')
      have e1 : Common.blockTo r x = Common.blockTo r x' := by simpa using e
      have e2 : x.1 = x'.1 := by
        have := congrArg (Common.rxor r.1) e1
        simpa only [Common.blockTo, Common.rxor_cancel] using this
      exact Prod.ext e2 hcap

/-- **A new input of `π`**: it is no edge of the simulator, and the point at which the simulator
asks for its answer holds none. -/
def FreshAt (s : RomSim) (c : RomCache) (x : Common.KState320) : Prop :=
  Common.forwardLookup s.edges x = none ∧ c (simKey s x) = none

/-- **A new input of `π` is answered by a uniform state.** The step from a state at which the
input is new (`FreshAt`) is, in distribution, a uniform state `y` and the state `next y` after it:
the simulator holds the edge from the input to `y` more, and at most one rooted state more, `y`;
the cache is the same but at the point `simKey` gives. -/
theorem simStep_fresh {s : RomSim} {c : RomCache} {x : Common.KState320} (h : FreshAt s c x) :
    ∃ next : Common.KState320 → RomSim × RomCache,
      simStep (.forward x) s c =ᵈ
        (fun y ↦ ((y, (next y).1), (next y).2)) <$> ($ᵗ Common.KState320) ∧
      ∀ y, (next y).1.edges = (x, y) :: s.edges ∧
        ((next y).1.chains = s.chains ∨ ∃ path, (next y).1.chains = (y, path) :: s.chains) ∧
        ∀ t, t ≠ simKey s x → (next y).2 t = c t := by
  obtain ⟨hx, hc⟩ := h
  rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
  · have hk : simKey s x = .inr x := by simp only [simKey, hch]
    rw [hk] at hc
    refine ⟨fun y ↦ (⟨(x, y) :: s.edges, s.chains⟩, c.cacheQuery (.inr x) y), ?_, fun y ↦
      ⟨rfl, Or.inl rfl, fun t ht ↦
        QueryCache.cacheQuery_of_ne (t := .inr x) c y (by rw [← hk]; exact ht)⟩⟩
    rw [simStep_of_chain_none c hx hch, Common.roStep_of_none hc]
    simp only [bind_pure_comp, Functor.map_map]
    exact EvalDistEq.rfl
  · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
    · have hk : simKey s x = .inr x := by simp only [simKey, hch, hm]
      rw [hk] at hc
      refine ⟨fun y ↦ (⟨(x, y) :: s.edges, (y, β ++ [Common.blockTo r x]) :: s.chains⟩,
        c.cacheQuery (.inr x) y), ?_, fun y ↦ ⟨rfl, Or.inr ⟨_, rfl⟩, fun t ht ↦
          QueryCache.cacheQuery_of_ne (t := .inr x) c y (by rw [← hk]; exact ht)⟩⟩
      rw [simStep_of_unpad_none c hx hch hm, Common.roStep_of_none hc]
      simp only [bind_pure_comp, Functor.map_map]
      exact EvalDistEq.rfl
    · have hk : simKey s x = .inl m := by simp only [simKey, hch, hm]
      rw [hk] at hc
      refine ⟨fun y ↦ (⟨(x, y) :: s.edges, (y, β ++ [Common.blockTo r x]) :: s.chains⟩,
        c.cacheQuery (.inl m) y.1.1), ?_, fun y ↦ ⟨rfl, Or.inr ⟨_, rfl⟩, fun t ht ↦
          QueryCache.cacheQuery_of_ne (t := .inl m) c y.1.1 (by rw [← hk]; exact ht)⟩⟩
      rw [simStep_of_unpad_some c hx hch hm, Common.roStep_of_none hc]
      have hbij : Function.Bijective (Function.uncurry
          fun (d : Common.DigestBytes320) (ec : Common.KRest320 × Common.KCap) ↦
            (((d, ec.1), ec.2) : Common.KState320)) :=
        ⟨fun ⟨d, e, k⟩ ⟨d', e', k'⟩ h ↦ by
          simp only [Function.uncurry_apply_pair, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          rfl, fun ⟨⟨d, e⟩, k⟩ ↦ ⟨(d, e, k), rfl⟩⟩
      have hb := (SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij).map
        fun y : Common.KState320 ↦ ((y, (⟨(x, y) :: s.edges,
          (y, β ++ [Common.blockTo r x]) :: s.chains⟩ : RomSim)),
            c.cacheQuery (.inl m) y.1.1)
      simp only [map_bind, map_pure] at hb
      simp only [bind_assoc, pure_bind]
      exact hb

end LeanPcs.Zk

end
