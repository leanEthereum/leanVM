module

public import ProverAsm.Model.Segments.E2Facts

/-!
# An own cell's link to a later cell ends at a written cell

`mergeMem0` installs an own cell's links from the own side only (`segments.rs:405-412`). A link
from an own cell `k` to a later segment's cell `j` is a link to the next segment's first frame,
and the merge finds `j` already written there (E2b's `MergeHyps.links0`). The link came with a
`link` event (`segWalk_comp`), whose end `j` is predicted written (`linkEnd_not_later`: the
merge's check makes the overlay cell the predicted one, which is never linked, and the link left
it not unwritten), so the merged memory holds it written (`held_merged`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Mem Cell CellState GPowTable LawfulGPowTable Arms)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] {plan : Plan}
  {threads : Nat} {s v s' m m' t si si' : WalkState T} {p : Prediction Arg} {n c : Nat}
  {g : SegOut} {gs : List SegOut}

/-- **An own cell's link to a later segment's cell ends at a written cell** of the merged
memory. -/
theorem ownLink_later_written (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false)
    (hm : segMerge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m')
    {k j : Nat} (hk : g.2.1.ownIn k = true) (hj : j ∈ g.2.1.links k)
    (hL : Later p (bounds n (segmentCount n threads)) (c + 1) j) :
    (m.1.cells j).state = .written := by
  obtain ⟨hown, -⟩ := segEnd_facts hw hab
  -- `j` is not an own cell: those are no later segment's.
  have hjo : g.2.1.ownIn j = false := by
    cases hoj : g.2.1.ownIn j
    · rfl
    · have : ownIn (segOwn p (bounds n (segmentCount n threads)) c) j = true := by
        rw [← hown]; exact hoj
      exact absurd hL (ownIn_not_later Ar hq hc j this)
  -- So the link came with a `link` event, one of whose ends is `j`.
  have hend : ¬ Later p (bounds n (segmentCount n threads)) (c + 1) j ∨
      (mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) j = true ∧
        (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) j).state = .written) := by
    rcases segWalk_comp hw k j hk hj hjo with he | he
    · exact linkEnd_not_later hq Ar hw hab hc hm he j (by simp)
    · exact linkEnd_not_later hq Ar hw hab hc hm he j (by simp)
  obtain ⟨hskip, hP⟩ := hend.resolve_left (not_not.2 hL)
  exact (held_merged Ar hq hr hrel hc hw hskip hP).1

end

end ProverAsm.Model.Segments
