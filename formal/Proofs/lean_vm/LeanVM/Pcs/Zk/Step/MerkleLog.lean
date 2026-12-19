module

public import LeanVM.Pcs.Zk.Step.MerkleDefs

/-!
# The logged random oracles of the Merkle-lazy world

`loggedBase` is `plainBase` with a log of what the bad events of the Merkle-lazy step read:
each query of `H`, each planted tree, each programmed point. `lazyWorldLogged` is the
Merkle-lazy world on the honest table with that log, and `M1` and `M2` are the bad events.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The real world among the computations of the game -/

/-- A computation of `ZSpec` among those of `LSpec`. -/
def embedZ {α : Type} (x : OracleComp ZSpec α) : OracleComp LSpec α :=
  simulateQ (fun t ↦ liftM (LSpec.query (.inl t))) x

/-- A computation of `ZSpec`, read among those of `LSpec`, runs as in `romWorld`: read on bytes,
the indifferentiability simulator answering `π` and `π⁻¹` over the two random oracles. -/
theorem simulateQ_embedZ_run {α : Type} (x : OracleComp ZSpec α) (σ : RomSim) :
    (simulateQ (lazyImpl plainBase) (embedZ x)).run σ =
      simulateQ HFS.romImpl
        ((simulateQ (Common.advImpl2 Common.padding320) (simulateQ toRSpec x)).run σ) := by
  induction x using OracleComp.inductionOn generalizing σ with
  | pure a => simp [embedZ]
  | query_bind t k ih =>
    simp only [embedZ, simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, lazyImpl, StateT.run_mk] at ih ⊢
    exact bind_congr fun p ↦ ih p.1 p.2

/-- **Hybrid `H1` in the form of the worlds after it**: `romWorld` is the game `zkGame`, read
among the computations of `LSpec`, run as they are. -/
theorem romWorld_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    romWorld distinguisher =
      runRom (simulateQ (lazyImpl plainBase) (embedZ (zkGame distinguisher))) := by
  simp only [romWorld, zkAdversary, Common.romRun2, Common.advS2, runRom, StateT.run'_eq,
    simulateQ_map, simulateQ_embedZ_run]

end LeanPcs.Zk

end
