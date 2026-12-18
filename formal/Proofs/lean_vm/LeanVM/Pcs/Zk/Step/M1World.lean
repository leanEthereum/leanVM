module

public import LeanVM.Pcs.Zk.Step.M1Quiet

/-!
# The bad event `M1` in the run of the strategy

`prEvent_m1_le_quiet`: `M1` in the logged Merkle-lazy world on the honest table has at most the
probability of `M1On` in `leafWorld`: the distinguisher's choice, then on an admitted layout the
masks, the game's strategy in the environment over `quietBase` and the end, with the leaves of
all the masks (`leafTail`). There the masks are a secret the environment never reads.

* `leafGame`: the Merkle-lazy game that also returns the leaves of all the masks. It plants only
  such leaves (`plants_leafGame`), and its run on `quietBase` is `leafWorld`
  (`inRom_leafGame`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- The state of the logged random oracles: the cache and the log. -/
abbrev QState : Type := RomCache × List LazyEvent

/-- **The leaves of all the masks**: for each masks of a draw, the leaves its commitment would
plant. -/
def allLeaves (n logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))) : List Bytes :=
  masks.flatMap (plantedLeaves n logInvRate data)

/-- **The Merkle-lazy game on the honest table, with the leaves of all the masks.** -/
def leafGame (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp LSpec (Bool × List Bytes) :=
  lazyOps.lift distinguisher >>= fun choice ↦
    if ZkValid choice.n choice.logInvRate then
      lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))) >>=
        fun masks ↦ (fun b ↦ (b, allLeaves choice.n choice.logInvRate choice.data masks)) <$>
          (lazyCommit lazyOps (realPick choice.n choice.data) choice.logInvRate masks >>=
            commitTail choice (realPick choice.n choice.data))
    else pure (false, [])

/-- The bit of `leafGame` is the Merkle-lazy game's. -/
theorem fst_leafGame (distinguisher : ZeroKnowledgeDistinguisher) :
    Prod.fst <$> leafGame distinguisher = lazyGame false realPick distinguisher := by
  rw [lazyGame_eq_commitTail, leafGame, map_bind]
  refine bind_congr fun choice ↦ ?_
  by_cases hvalid : ZkValid choice.n choice.logInvRate
  · simp only [hvalid, ↓reduceIte, map_bind, Functor.map_map, id_map']
  · simp only [hvalid, ↓reduceIte, map_pure]

/-- The game after the masks is the commitment and the game after it. -/
theorem afterMasks_eq (choice : ZeroKnowledgeChoice)
    (masks : List (Vector K (2 ^ (choice.n + 2)))) :
    M2.afterMasks choice masks =
      lazyCommit lazyOps (realPick choice.n choice.data) choice.logInvRate masks >>=
        commitTail choice (realPick choice.n choice.data) := by
  unfold M2.afterMasks
  refine bind_congr fun made ↦ ?_
  cases made <;> rfl

/-- A mapped computation plants what the computation plants. -/
theorem M2.Plants.map {α β : Type} {x : OracleComp LSpec α} {R : α → List Bytes → Prop}
    (hx : M2.Plants x R) (f : α → β) : M2.Plants (f <$> x) fun b w ↦ ∃ a, f a = b ∧ R a w := by
  intro σ s z hz
  rw [map_eq_bind_pure_comp, M2.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [Function.comp_apply, M2.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨w, hw, hR⟩ := hx σ s y hy
  exact ⟨w, hw, y.1.1, rfl, hR⟩

/-- **`leafGame` plants only leaves that it returns.** -/
theorem plants_leafGame (distinguisher : ZeroKnowledgeDistinguisher) :
    M2.Plants (leafGame distinguisher) fun a w ↦ ∀ data ∈ w, data ∈ a.2 := by
  unfold leafGame
  refine M2.Quiet.bind (M2.quiet_lift _) fun choice ↦ ?_
  by_cases hvalid : ZkValid choice.n choice.logInvRate
  · simp only [hvalid, ↓reduceIte]
    refine M2.Quiet.bind (M2.quiet_lift _) fun masks ↦ ?_
    rw [← afterMasks_eq]
    refine ((M2.plants_afterMasks choice hvalid masks).map _).mono ?_
    rintro _ w ⟨a, rfl, hw⟩ data hdata
    exact hw.subset hdata
  · simp only [hvalid, ↓reduceIte]
    exact (M2.quiet_pure _).mono fun _ w hw data hdata ↦ by simp [hw] at hdata

/-- **The logged world is the logged run of `leafGame`**, its leaves forgotten. -/
theorem lazyWorldLogged_eq_leafGame (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorldLogged distinguisher = (fun z ↦ (z.1.1.1, z.2.2)) <$>
      M2.run (leafGame distinguisher) (Common.SimState.init Common.KState320.zero) (∅, []) := by
  simp only [lazyWorldLogged, ← fst_leafGame, M2.run, simulateQ_map, StateT.run'_eq,
    StateT.run_map, Functor.map_map]

/-! ## The run on `quietBase` -/

/-- A coin of the game in the run over `quietBase`. -/
theorem inRom_quietBase_coin (n : Nat) (s : RomSim × QState) :
    (inRom quietBase (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _) := by
  have h : (simulateQ (lazyImpl quietBase) (askL (.coin n))) =
      simulateQ (lazyImpl loggedBase) (askL (.coin n)) := by
    simp only [askL, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rfl
  have h2 := M2.run_coin n s.1 s.2
  rw [M2.run] at h2
  rw [inRom_run, h, h2, Functor.map_map]

/-- **The game after the distinguisher's choice, as the strategy in the environment over
`quietBase`, with the leaves of all the masks**: on an admitted layout the masks, the strategy's
run from the game's first state, and the end; false with no leaf otherwise. -/
noncomputable def leafTail (c : ZeroKnowledgeChoice × (RomSim × QState)) :
    ProbComp ((Bool × List Bytes) × (RomSim × QState)) :=
  if ZkValid c.1.n c.1.logInvRate then do
    let masks ← masksLaw (c.1.n + 2)
    let z ← ((gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks).interp
      (gameEnv quietBase c.1)).run (GameState.start c.1.n, c.2)
    let out ← gamePost quietBase c.1 z
    pure ((out.1, allLeaves c.1.n c.1.logInvRate c.1.data masks), out.2)
  else pure ((false, []), c.2)

/-- The first state of the run: the simulator's, no answer and no event. -/
noncomputable def quietStart : RomSim × QState :=
  (Common.SimState.init Common.KState320.zero, (∅, []))

/-- **The Merkle-lazy world over `quietBase` with the leaves of all the masks**: the
distinguisher's choice, then `leafTail`. -/
noncomputable def leafWorld (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp ((Bool × List Bytes) × (RomSim × QState)) :=
  choiceRun quietBase distinguisher quietStart >>= leafTail

/-- **The run of `leafGame` on `quietBase` is the strategy in the environment.** -/
theorem inRom_leafGame (distinguisher : ZeroKnowledgeDistinguisher) (s : RomSim × QState) :
    (inRom quietBase (leafGame distinguisher)).run s =
      choiceRun quietBase distinguisher s >>= leafTail := by
  rw [leafGame, choiceRun, inRom_bind, StateT.run_bind]
  refine bind_congr fun c ↦ ?_
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · simp only [leafTail, hvalid, ↓reduceIte]
    rw [inRom_bind, StateT.run_bind, inRom_liftCoins quietBase inRom_quietBase_coin, bind_map_left]
    refine bind_congr fun masks ↦ ?_
    rw [inRom_map, inRom_commitTail quietBase (fun _ ↦ rfl) c.1 hvalid _ masks
      (GameState.start c.1.n) rfl, inRom_bind, StateT.run_map, StateT.run_bind, inRom_interp,
      bind_map_left, map_bind]
    simp only [bind_pure_comp]
    rfl
  · simp only [leafTail, hvalid, ↓reduceIte, inRom_pure, StateT.run_pure]

/-- **`M1` in the logged world is `M1On` in the world over `quietBase`**, for the leaves of all
the masks. A bound on the number of queries of `H` of the logged world is carried along. -/
theorem prEvent_m1_le_quiet (distinguisher : ZeroKnowledgeDistinguisher) (N : Nat)
    (hN : ∀ z ∈ support (lazyWorldLogged distinguisher), (hashedOf z.2).length ≤ N) :
    Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2] ≤
      Pr{let z ← leafWorld distinguisher}[
        M1On z.1.2 z.2.2.2 ∧ (hashedOf z.2.2.2).length ≤ N] := by
  have hq := quiet_run (leafGame distinguisher) (Common.SimState.init Common.KState320.zero) (∅, [])
  have hworld : leafWorld distinguisher =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (Prod.map id quietState <$>
        M2.run (leafGame distinguisher) (Common.SimState.init Common.KState320.zero) (∅, [])) := by
    rw [leafWorld, ← inRom_leafGame, inRom_run, M2.run, hq]
    rfl
  rw [hworld, prEvent_map, prEvent_map]
  have hsupp : ∀ z ∈ support (M2.run (leafGame distinguisher)
      (Common.SimState.init Common.KState320.zero) (∅, [])),
      (z.1.1.1, z.2.2) ∈ support (lazyWorldLogged distinguisher) := fun z hz ↦ by
    rw [lazyWorldLogged_eq_leafGame, support_map]
    exact ⟨z, hz, rfl⟩
  rw [lazyWorldLogged_eq_leafGame, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hM ↦ ?_
  obtain ⟨w, hw, hleaves⟩ := plants_leafGame distinguisher _ _ z hz
  refine ⟨m1On_of_m1 (fun data hdata ↦ hleaves data ?_) hM, ?_⟩
  · rw [hw] at hdata
    simpa [M2.planted] using hdata
  · show (hashedOf (quietLog z.2.2)).length ≤ N
    rw [hashedOf_quietLog]
    exact hN _ (hsupp z hz)

end LeanPcs.Zk

end
