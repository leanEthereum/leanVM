module

public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Ensure
public import ProverAsm.Model.Segments.Sim.Row
public import ProverAsm.Model.Segments.Sim.Observe
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.Sim.Bump
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.GPow
public import ProverAsm.Model.Segments.Sim.Hist

/-!
# The segment's machine is simulated by the serial memory (C8)

The per-operation lemmas C0-C7 are the fields of `Execute.Simulates (SegEsc ctx) (SegSim ctx)`.
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (GPowTable LawfulGPowTable)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
  [LawfulSharedGPowTable T]

/-- **C8.** Under the lockstep relation, the serial memory simulates the segment's machine. -/
theorem segSimulates (ctx : SegCtx T) : SegSimulates ctx where
  esc := segEsc_preserves ctx
  ensure _ _ c h := sim_ensure ctx h c
  written _ _ c h := sim_written (ctx := ctx) (h := h) (c := c)
  get _ _ c h := sim_get (ctx := ctx) (h := h) (c := c)
  read _ _ c h := sim_read (ctx := ctx) (h := h) (c := c)
  put _ _ c v _ h hy := sim_put (ctx := ctx) (c := c) (v := v) (h := h) (hy := hy)
  bump _ _ c h := sim_bump (ctx := ctx) (h := h) (c := c)
  derefCell _ _ a b _ h hy := sim_derefCell ctx (a := a) (b := b) h hy
  row _ _ t h := sim_row ctx h t
  gNote _ _ k h := sim_gNote (ctx := ctx) (h := h) k
  gGrow _ _ k h := sim_gGrow (ctx := ctx) (h := h) k
  gNotePow _ _ k h := sim_gNotePow (ctx := ctx) (h := h) k
  gGrowPow _ _ k h := sim_gGrowPow (ctx := ctx) (h := h) k
  gLogBelow _ _ x _ hb h := sim_gLogBelow (ctx := ctx) (h := h) x hb
  abandoned _ _ _ := rfl

/-- Under the lockstep relation and where the serial links come from, the serial memory
simulates the segment's machine. -/
theorem segSimulatesHist (ctx : SegCtx T) :
    Execute.Simulates (SegEsc ctx) (fun u y ↦ SegSim ctx u y ∧ SegHist ctx u y) :=
  (segSimulates ctx).and (segHist_keeps ctx)

end

end ProverAsm.Model.Segments
