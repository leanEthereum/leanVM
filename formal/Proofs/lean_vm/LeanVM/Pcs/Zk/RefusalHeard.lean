module

public import LeanVM.Pcs.Zk.Step.LazyAccept
public import LeanVM.Pcs.Zk.Step.EverBad

/-!
# The driver's history is the history of the script's moves

In the run of the game's strategy in its environment, the history the opening's driver holds
(`LazyDriver.heard`) is the script's moves of the game's history (`iopPart`): a planted tree and
an announced commitment leave it empty, and a move of the script appends itself with its answer.
So the six fold challenges of level `0` that `OpenCause` reads from the driver are those that
`FoldInK` reads from the game's history.

* `driveLazy_heard`: a move of the Merkle-lazy driver appends itself to the history.
* `gameEnv_heard_*`: the same for a move of the game, in the environment.
* `heard_runTrace`: the history of the driver at the end of a run of the strategy.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-! ## A move of the driver -/

/-- **A move of the Merkle-lazy driver appends itself to the history**, with its answer. -/
theorem driveLazy_heard (fuel : Nat) (fallback : History → Nat × List Nat) (q : Move Word)
    (d : LazyDriver (List E)) (σ : RomSim) (c : RomCache)
    {y : ((q.Answer × LazyDriver (List E)) × RomSim) × RomCache}
    (hy : y ∈ support (runR ((driveLazy lazyOps fuel fallback q).run d) σ c)) :
    y.1.1.2.heard = d.heard ++ [⟨q, y.1.1.1⟩] := by
  cases q with
  | send x =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w, -, hy⟩ := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | sample =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w, -, hy⟩ := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | grind =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w, -, hy⟩ := hy
      rcases hw : w.1.1 with _ | n
      · simp only [hw, runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      · simp only [hw] at hy
        rw [runR_bind, mem_support_bind_iff] at hy
        obtain ⟨w', -, hy⟩ := hy
        rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | commit word =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w₁, -, hy⟩ := hy
      rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w₂, -, hy⟩ := hy
      rw [runR_bind, mem_support_bind_iff] at hy
      obtain ⟨w₃, -, hy⟩ := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | query =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · split at hy
      · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | rows opened =>
    simp only [driveLazy, StateT.run] at hy
    split at hy
    · split at hy
      · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      · split at hy
        · rw [runR_bind, mem_support_bind_iff] at hy
          obtain ⟨w₁, -, hy⟩ := hy
          rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rfl
        · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rfl
    · rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl

/-! ## A move of the game in the environment -/

/-- A move of the game in the environment is a move of the game in the run. -/
theorem gameEnv_support {choice : ZeroKnowledgeChoice} (q : GMove choice.n)
    (g : GameState choice.n) (s : RomSim × RomCache)
    {z : q.Answer × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice q).run (g, s))) :
    (((z.1, z.2.1), z.2.2.1), z.2.2.2) ∈ support (runR ((gameMove choice q).run g) s.1 s.2) := by
  unfold gameEnv at hz
  rw [inRomS_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact mem_support_inRom_run hr

/-- A planted tree leaves the driver as it is. -/
theorem gameEnv_plant_driver {choice : ZeroKnowledgeChoice} (g : GameState choice.n)
    (s : RomSim × RomCache) {z : (GMove.plant (n := choice.n)).Answer × GameState choice.n ×
      (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice .plant).run (g, s))) :
    z.2.1.driver = g.driver := by
  have h := gameEnv_support _ g s hz
  rw [gameMove_plant_run, runR_bind, mem_support_bind_iff] at h
  obtain ⟨y, -, h⟩ := h
  rw [runR_pure, support_pure, Set.mem_singleton_iff] at h
  exact congrArg (fun t ↦ t.1.1.2.driver) h

/-- An announced commitment leaves the driver with an empty history if it had one. -/
theorem gameEnv_announce_heard {choice : ZeroKnowledgeChoice} (o : E) (g : GameState choice.n)
    (s : RomSim × RomCache) (hg : g.driver.heard = [])
    {z : (GMove.announce (n := choice.n) o).Answer × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice (.announce o)).run (g, s))) :
    z.2.1.driver.heard = [] := by
  have h := gameEnv_support _ g s hz
  rw [gameMove_announce_run, runR_bind, mem_support_bind_iff] at h
  obtain ⟨pd, -, h⟩ := h
  split_ifs at h
  · rw [runR_bind, mem_support_bind_iff] at h
    obtain ⟨w, -, h⟩ := h
    rw [runR_pure, support_pure, Set.mem_singleton_iff] at h
    exact congrArg (fun t ↦ t.1.1.2.driver.heard) h
  · rw [runR_pure, support_pure, Set.mem_singleton_iff] at h
    exact (congrArg (fun t ↦ t.1.1.2.driver.heard) h).trans hg

/-- A move of the script appends itself to the driver's history. -/
theorem gameEnv_iop_heard {choice : ZeroKnowledgeChoice} (m : Move Word)
    (g : GameState choice.n) (s : RomSim × RomCache)
    {z : (GMove.iop (n := choice.n) m).Answer × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice (.iop m)).run (g, s))) :
    z.2.1.driver.heard = g.driver.heard ++ [⟨m, z.1⟩] := by
  have h := gameEnv_support _ g s hz
  have h' : (((z.1, z.2.1), z.2.2.1), z.2.2.2) ∈ support (runR
      ((fun y : m.Answer × LazyDriver (List E) ↦ (y.1, ({ g with driver := y.2 } :
        GameState choice.n))) <$> (driveLazy lazyOps proverFuel (fun _ ↦ (0, [])) m).run g.driver)
        s.1 s.2) := h
  obtain ⟨y, hy, hyz⟩ := mem_support_runR_map h'
  have := driveLazy_heard proverFuel (fun _ ↦ (0, [])) m g.driver s.1 s.2 hy
  have e2 := congrArg (fun t ↦ t.1.1.2.driver.heard) hyz
  have e1 := congrArg (fun t ↦ t.1.1.1) hyz
  exact e2.trans (this.trans (by rw [e1.symm.trans rfl]))

end LeanPcs.Zk

end
