module

public import LeanVM.Pcs.Zk.RefusalHeard
public import LeanVM.Pcs.Zk.Step.RefuseBound

/-!
# No commitment is made only if the first attempt is refused

In the run of the game's strategy in its environment, the distinguisher's way to decide
(`GameState.decide`) is none at the end only if the first attempt is refused: an attempt whose
out-of-domain point has no coordinate in `K` announces its commitment, which sets it, and a move
of the script leaves it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (stackWordFast grindTries)
open OracleComp OracleSpec
open scoped ENNReal

/-- A planted tree leaves the way to decide as it is. -/
theorem gameEnv_plant_decide {choice : ZeroKnowledgeChoice} (g : GameState choice.n)
    (s : RomSim × RomCache) {z : (GMove.plant (n := choice.n)).Answer × GameState choice.n ×
      (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice .plant).run (g, s))) :
    z.2.1.decide = g.decide := by
  have h := gameEnv_support _ g s hz
  rw [gameMove_plant_run, runR_bind, mem_support_bind_iff] at h
  obtain ⟨y, -, h⟩ := h
  rw [runR_pure, support_pure, Set.mem_singleton_iff] at h
  exact congrArg (fun t ↦ t.1.1.2.decide) h

/-- An announced commitment sets the way to decide. -/
theorem gameEnv_announce_decide {choice : ZeroKnowledgeChoice} (o : E) (g : GameState choice.n)
    (s : RomSim × RomCache)
    {z : (GMove.announce (n := choice.n) o).Answer × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice (.announce o)).run (g, s))) :
    z.2.1.decide ≠ none := by
  have h := gameEnv_support _ g s hz
  rw [gameMove_announce_run, runR_bind, mem_support_bind_iff] at h
  obtain ⟨pd, -, h⟩ := h
  split_ifs at h
  · rw [runR_bind, mem_support_bind_iff] at h
    obtain ⟨w, -, h⟩ := h
    rw [runR_pure, support_pure, Set.mem_singleton_iff] at h
    rw [congrArg (fun t ↦ t.1.1.2.decide) h]
    simp
  · rw [runR_pure, support_pure, Set.mem_singleton_iff] at h
    rw [congrArg (fun t ↦ t.1.1.2.decide) h]
    simp

/-- A move of the script leaves the way to decide as it is. -/
theorem gameEnv_iop_decide {choice : ZeroKnowledgeChoice} (m : Move Word)
    (g : GameState choice.n) (s : RomSim × RomCache)
    {z : (GMove.iop (n := choice.n) m).Answer × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((gameEnv plainBase choice (.iop m)).run (g, s))) :
    z.2.1.decide = g.decide := by
  have h := gameEnv_support _ g s hz
  have h' : (((z.1, z.2.1), z.2.2.1), z.2.2.2) ∈ support (runR
      ((fun y : m.Answer × LazyDriver (List E) ↦ (y.1, ({ g with driver := y.2 } :
        GameState choice.n))) <$> (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) m).run g.driver)
        s.1 s.2) := h
  obtain ⟨y, -, hyz⟩ := mem_support_runR_map h'
  exact congrArg (fun t ↦ t.1.1.2.decide) hyz

/-- **A script's moves in the environment** leave the way to decide as it is. -/
theorem decide_iopMoves {choice : ZeroKnowledgeChoice} {α : Type}
    (c : Rpm.Free (Move Word) Move.Answer α) :
    ∀ (s : GameState choice.n × (RomSim × RomCache))
      (y : Rpm.Free.Trace (GMove choice.n) GMove.Answer
        (GameState choice.n × (RomSim × RomCache)) × α),
      y ∈ support ((iopMoves (n := choice.n) c).runTrace (gameEnv plainBase choice) s) →
      (Rpm.Free.Trace.finalState s y.1).1.decide = s.1.decide := by
  induction c with
  | pure a =>
    intro s y hy
    simp only [iopMoves, Rpm.Free.runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  | query q k ih =>
    intro s y hy
    simp only [iopMoves] at hy
    rw [Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨y1, hy1, rfl⟩ := hy
    rw [Rpm.Free.Trace.finalState_cons, ih z.1 z.2 y1 hy1, gameEnv_iop_decide q s.1 s.2 hz]

/-- **The moves of an accepted attempt** set the way to decide. -/
theorem decide_attemptMoves {choice : ZeroKnowledgeChoice} (pick : Pick choice.n)
    (logInvRate : Nat) (masks : Vector K (2 ^ (choice.n + 2))) (oodPoint : List E)
    (s : GameState choice.n × (RomSim × RomCache))
    (y : Rpm.Free.Trace (GMove choice.n) GMove.Answer
      (GameState choice.n × (RomSim × RomCache)) × Unit)
    (hy : y ∈ support ((attemptMoves pick logInvRate masks oodPoint).runTrace
      (gameEnv plainBase choice) s)) :
    (Rpm.Free.Trace.finalState s y.1).1.decide ≠ none := by
  rw [attemptMoves, Rpm.Free.runTrace_query, mem_support_bind_iff] at hy
  obtain ⟨z, hz, hy⟩ := hy
  rw [support_map] at hy
  obtain ⟨y1, hy1, rfl⟩ := hy
  rw [Rpm.Free.Trace.finalState_cons]
  have h1 := gameEnv_announce_decide _ s.1 s.2 hz
  rcases hr : z.1 with _ | ⟨p, value, oodPoint'⟩
  · simp only [hr, openingMoves, Rpm.Free.runTrace_pure, support_pure,
      Set.mem_singleton_iff] at hy1
    subst hy1
    exact h1
  · simp only [hr, openingMoves] at hy1
    rw [decide_iopMoves _ z.2 y1 hy1]
    exact h1

/-- **No way to decide at the end only if the first attempt is refused**: the first planted tree's
second out-of-domain point has a coordinate in `K`. -/
theorem decide_none_le {choice : ZeroKnowledgeChoice} (pick : Pick choice.n) (logInvRate : Nat)
    (m : Vector K (2 ^ (choice.n + 2))) (rest : List (Vector K (2 ^ (choice.n + 2))))
    (s : RomSim × RomCache) :
    Pr{let z ← ((gameStrategy pick logInvRate (m :: rest)).interp (gameEnv plainBase choice)).run
        (GameState.start choice.n, s)}[z.2.1.decide = none] ≤
      Pr{let y ← (gameEnv plainBase choice .plant).run (GameState.start choice.n, s)}[
        ¬ ((y.1.2.all fun x ↦ !inK x) = true)] := by
  rw [gameStrategy, Rpm.Free.interp_query, StateT.run_bind]
  refine prEvent_bind_le_prEvent_of_support _ _ (fun y : (GMove.plant (n := choice.n)).Answer × GameState choice.n × (RomSim × RomCache) ↦
      ¬ ((y.1.2.all fun x ↦ !inK x) = true))
    _ fun y hy hnot ↦ ?_
  have hacc : (y.1.2.all fun x ↦ !inK x) = true := not_not.mp hnot
  simp only [hacc, ↓reduceIte]
  rw [Rpm.Free.interp_run_eq_map_runTrace, prEvent_map]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun t ht hnone ↦ ?_
  exact decide_attemptMoves _ _ _ _ _ t ht hnone

/-- A planted tree in the environment is the planting in the run. -/
theorem gameEnv_plant_lazyCommit {choice : ZeroKnowledgeChoice} (g : GameState choice.n)
    (s : RomSim × RomCache) :
    (gameEnv plainBase choice .plant).run (g, s) =
      (fun w ↦ ((w.1.1.2.1, w.1.1.2.2), ({ g with levels := w.1.1.1 }, (w.1.2, w.2)))) <$>
        runS (plantStep choice.n choice.logInvRate) s.1 s.2 := by
  unfold gameEnv
  rw [inRomS_run, gameMove_plant_run, inRom_bind, StateT.run_bind, map_bind]
  simp only [inRom_pure, StateT.run_pure, map_pure]
  rw [inRom_run]
  simp only [bind_pure_comp, Functor.map_map]

/-- **The first attempt's refusal**: the planted tree's second out-of-domain point has a
coordinate in `K` at most as often as the commitment on one masks is refused. -/
theorem plant_refused_le {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) (s : RomSim) (c : RomCache) :
    Pr{let w ← runS (plantStep n logInvRate) s c}[¬ ((w.1.1.2.2.all fun x ↦ !inK x) = true)] ≤
      Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] := by
  obtain ⟨first, rest', hladder, -⟩ := ladder_zkValid hv
  have hmin : ¬(n + 2 < Zk.minVariables) := Nat.not_lt.mpr hv.2
  have hh : zkHeight n logInvRate = levelHeight (n + 2) first.whir := by
    simp only [zkHeight, zkLevels, hladder, Option.getD_some, List.head?_cons, Option.map_some]
  have e : lazyCommit lazyOps pick logInvRate [m] =
      lazyOps.note (leafContents (levelHeight (n + 2) first.whir)
        (stackWordFast (n + 2) logInvRate (pick.committed m).toArray)) >>= fun _ ↦
        plantStep n logInvRate >>= fun y ↦
          if (y.2.2.all fun x ↦ !inK x) = true then
            pure (some ⟨m, y.1,
              ⟨plantedRoot n logInvRate y.1, evalWords (pick.committed m) y.2.1⟩⟩)
          else lazyCommit lazyOps pick logInvRate [] := by
    conv_lhs => rw [lazyCommit]
    simp only [hmin, ↓reduceIte, hladder, plantStep, plantedRoot, hh, bind_assoc, pure_bind]
  rw [e, runS_bind, runS_note, pure_bind, runS_bind]
  have hc : (fun w : ((Array (Array Digest320) × List E × List E) × RomSim) × RomCache ↦
      runS (if (w.1.1.2.2.all fun x ↦ !inK x) = true then
        pure (some ⟨m, w.1.1.1, ⟨plantedRoot n logInvRate w.1.1.1,
          evalWords (pick.committed m) w.1.1.2.1⟩⟩)
        else lazyCommit lazyOps pick logInvRate []) w.1.2 w.2) =
      fun w ↦ pure (((if (w.1.1.2.2.all fun x ↦ !inK x) = true then
        some ⟨m, w.1.1.1, ⟨plantedRoot n logInvRate w.1.1.1,
          evalWords (pick.committed m) w.1.1.2.1⟩⟩ else none), w.1.2), w.2) := by
    funext w
    split_ifs
    · exact runS_pure _ _ _
    · simp only [lazyCommit]
      exact runS_pure _ _ _
  rw [hc]
  simp only [bind_pure_comp]
  rw [prEvent_map]
  refine prEvent_mono _ _ _ fun w hw ↦ ?_
  simp [hw]

end LeanPcs.Zk

end
