module

public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Execute.Count
public import ProverAsm.Model.Execute.Decode
public import ProverAsm.Model.Execute.Dlog
public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Execute.EmitArms
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.EmitKeccak
public import ProverAsm.Model.Execute.EmitMatch
public import ProverAsm.Model.Execute.EmitPlaced
public import ProverAsm.Model.Execute.EmitRun
public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Execute.ErrSim
public import ProverAsm.Model.Execute.Execute
public import ProverAsm.Model.Execute.GInj
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Execute.HintArith
public import ProverAsm.Model.Execute.Hints
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Execute.LoopKeccaks
public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Execute.Mem
public import ProverAsm.Model.Execute.MemFacts
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Execute.OpKeccak
public import ProverAsm.Model.Execute.Ops
public import ProverAsm.Model.Execute.PlaceFills
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.Execute.PlanRel
public import ProverAsm.Model.Execute.Rel
public import ProverAsm.Model.Execute.SimE
public import ProverAsm.Model.Execute.SpecMem
public import ProverAsm.Model.Execute.Spread
public import ProverAsm.Model.Execute.Walk
public import ProverAsm.Model.Segments.Bisim
public import ProverAsm.Model.Segments.Bounds
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2Rec
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E2c
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.GPowTable
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Segments.Inv
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.MergeHypsOf
public import ProverAsm.Model.Segments.MergeMem
public import ProverAsm.Model.Segments.MergeStep
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.OwnHeld
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.Ready
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegHist
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.SegSim
public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialClean
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Segments.Spec
public import ProverAsm.Model.Segments.Step
public import ProverAsm.Model.Segments.Sim.Assemble
public import ProverAsm.Model.Segments.Sim.Bump
public import ProverAsm.Model.Segments.Sim.Ensure
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.GPow
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Observe
public import ProverAsm.Model.Segments.Sim.Row
public import ProverAsm.Model.Segments.Sim.Store
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ReplayFacts

/-!
# The executor's model beside `lean_vm`'s executor

Every module of `lean_prover_asm`'s executor model (`ProverAsm.Model.Execute`) and of its segment
executor (`ProverAsm.Model.Segments`) imported beside `lean_vm`'s proofs of the statement's
executor (`LeanVM.Prover.ExecuteSound`, `LeanVM.Prover.ReplayFacts`, through
`LeanVM.Prover.ExecuteMem`): the model's lemmas on `Exec.Mem` that `lean_vm` proves too are under
`ProverAsm.SpecMem`, so no declaration is in both. The two invariants of the write-once memory
are different structures. Kraken stays out: its root-level `Operation` clashes with Clean's.
-/

namespace ProverEnd

@[expose] public section

/-- The model's invariant of the write-once memory and `lean_vm`'s, side by side. -/
example (m : LeanVM.Prover.Exec.Mem) : Prop := ProverAsm.SpecMem.WF m ∧ LeanVM.Prover.Exec.Mem.WF m

end

end ProverEnd
