module

public import ProverAsm.Model.Segments.SegSim

/-!
# Where the serial links come from

`SegSim` relates the serial memory to the segment's machine as records (`spec`); a record's edges
forget which operation made them. The merge's invariant at the next segment needs it for links
of a cell to itself (`link x x`): a serial link is `t`'s, a link between own cells the segment
holds, or a `link` event's (`SegHist`). The serial memory simulates the segment's machine under
`SegSim ⊓ SegHist` once every operation keeps `SegHist` (`Simulates.and`).
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (Mem GPowTable LawfulGPowTable)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]

/-- **Where the serial links come from**: `t`'s links, links between own cells the segment
holds, and its `link` events. -/
structure SegHist (ctx : SegCtx T) (u : Mem T) (y : SegMem T) : Prop where
  serialLinks : ∀ a b, b ∈ u.links a → b ∈ ctx.t.links a ∨
    (y.own a = true ∧ y.own b = true ∧ (b ∈ y.seg.links a ∨ a ∈ y.seg.links b)) ∨
    Event.link a b ∈ y.seg.events.toList ∨ Event.link b a ∈ y.seg.events.toList

end

end ProverAsm.Model.Segments
