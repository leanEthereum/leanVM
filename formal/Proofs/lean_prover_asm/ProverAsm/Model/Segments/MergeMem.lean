module

public import ProverAsm.Model.Segments.SegMachine

/-!
# The merge's memory before its events

`segMerge` covers the segment's `used` and installs its own cells' links before it replays the
events (`segments.rs:405-412`): `mergeMem0`. A link from an own cell to another cell goes in from
the own side only, and is completed by its `link` event; `mergeMem0'` leaves those out, and is
the memory the statement's view of the merge starts from.
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (Mem WalkState)

@[expose] public section

variable {T : Type}

/-- Whether `k` is one of the segment's own cells. -/
def Segment.ownIn (seg : Segment) (k : Nat) : Bool := inRange seg.own.1 k || inRange seg.own.2 k

/-- `m` covering the segment's `used`. -/
def mergeUsed (m : Mem T) (seg : Segment) : Mem T :=
  if m.used < seg.used then m.ensure (seg.used - 1) else m

/-- **The merge's memory before its events** (`segments.rs:405-412`): `m` covering the segment's
`used`, with its own cells' links. -/
def mergeMem0 (m : Mem T) (seg : Segment) : Mem T :=
  let m := mergeUsed m seg
  { m with links := fun k ↦ if seg.ownIn k then m.links k ++ seg.links k else m.links k }

/-- `mergeMem0` with only the links between own cells. -/
def mergeMem0' (m : Mem T) (seg : Segment) : Mem T :=
  let m := mergeUsed m seg
  { m with links := fun k ↦
      if seg.ownIn k then m.links k ++ (seg.links k).filter seg.ownIn else m.links k }

/-- **A merge replays its events on `mergeMem0`**, skipping the next segment's first frame but
after the last segment. -/
theorem segMerge_replay {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : segMerge s g p b last = some s') :
    ∃ m1, g.2.1.events.foldlM (replay (inRange (if last then (0, 0) else g.2.1.next)))
      (mergeMem0 s.1 g.2.1) = some m1 := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, lanes⟩ := g
  simp only [segMerge] at h
  split_ifs at h
  all_goals
    split at h
    · cases h
    · rename_i m1 hr
      exact ⟨m1, by simpa [mergeMem0, mergeUsed, Segment.ownIn, *] using hr⟩

end

end ProverAsm.Model.Segments
