module

public import ProverAsm.Model.Segments.SegSim

/-!
# `row` keeps the lockstep relation (C6)

`Machine::row` turns the pending counts into fixups of the table's next row. The serial machine
records no row, and the relation reads none of the fields it changes (`fixups`, `pending`,
`nbump`, `rows`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem GPowTable LawfulGPowTable Machine)

@[expose] public section

/-- **C6.** `row` keeps the lockstep relation. -/
theorem sim_row {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
    [LawfulSharedGPowTable T] (ctx : SegCtx T) {u : Mem T} {y : SegMem T} (h : SegSim ctx u y)
    (t : Nat) : SegEsc ctx.E (Machine.row y t) ∨ SegSim ctx (Machine.row u t) (Machine.row y t) := by
  refine .inr ?_
  show SegSim ctx u (y.row t)
  exact { h with cleanY := h.cleanY.same rfl rfl rfl rfl }

end

end ProverAsm.Model.Segments
