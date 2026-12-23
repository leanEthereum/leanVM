module

public import ProverAsm.Model.Segments.SegSim

/-!
# Where the serial links come from

`SegSim` relates the serial memory to the segment's machine as records (`spec`); a record's edges
forget which operation made them. The merge's invariant at the next segment needs it for links
of a cell to itself (`link x x`): a serial link is `t`'s, a link between own cells the segment
holds, or a `link` event's, and each of those stays a serial link or ends written with one word
(`SegHist`). The serial memory simulates the segment's machine under
`SegSim ⊓ SegHist` once every operation keeps `SegHist` (`Simulates.and`).
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (Mem GPowTable LawfulGPowTable)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]

/-- `a` is linked to `b` in `u`, or both are written with one word: what a link becomes. -/
def LinkedOrEq (u : Mem T) (a b : Nat) : Prop :=
  b ∈ u.links a ∨ (u.isWritten a = true ∧ u.isWritten b = true ∧ u.word a = u.word b)

/-- **Where the serial links come from, and where they go**: a serial link is `t`'s, one between
own cells the segment holds, or a `link` event's; and each of those is a serial link still, or
its ends are written with one word. -/
structure SegHist (ctx : SegCtx T) (u : Mem T) (y : SegMem T) : Prop where
  serialLinks : ∀ a b, b ∈ u.links a → b ∈ ctx.t.links a ∨
    (y.own a = true ∧ y.own b = true ∧ (b ∈ y.seg.links a ∨ a ∈ y.seg.links b)) ∨
    Event.link a b ∈ y.seg.events.toList ∨ Event.link b a ∈ y.seg.events.toList
  tLinks : ∀ a b, b ∈ ctx.t.links a → LinkedOrEq u a b
  ownLinks : ∀ a b, y.own a = true → y.own b = true → b ∈ y.seg.links a → LinkedOrEq u a b
  evLinks : ∀ a b, Event.link a b ∈ y.seg.events.toList → LinkedOrEq u a b

end

end ProverAsm.Model.Segments
