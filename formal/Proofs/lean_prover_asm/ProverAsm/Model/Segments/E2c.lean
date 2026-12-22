module

public import ProverAsm.Model.Segments.E2b
import ProverAsm.Model.Execute.MemFacts

/-!
# The merge's view from its success (E2c)

A merge that replayed a segment's events from `mergeMem0` gives the view the simulation takes
(`MergeView`): the record `mergeRecord` of `mergeMem0'` with the events' operations. Every value
the record gives after a prefix of the events is written where the replay is then
(`mergeReplay_has`), so no cell has two values (`ok`), and a cell an `unwritten` event saw is not
given one (`unwritten`): the replay checked it unwritten, which it sees on the cells `X` the replay
may change (`mergeReplay_isWritten`). The own cells written at the segment's
end, and the links between own cells, are in `mergeMem0'` already.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover Relation
open ProverAsm.Model.Execute (Mem Cell CellState)
open Reorder

@[expose] public section

variable {T : Type}

/-- A replay that succeeded on a list succeeded on each prefix. -/
theorem replay_prefix {skip : Nat → Bool} {m n : Mem T} {E evs : List Event} (he : evs <+: E)
    (h : E.foldlM (replay skip) m = some n) :
    ∃ n', evs.foldlM (replay skip) m = some n' := by
  obtain ⟨rest, rfl⟩ := he
  rw [List.foldlM_append] at h
  rcases h' : evs.foldlM (replay skip) m with _ | n'
  · rw [h'] at h; cases h
  · exact ⟨n', rfl⟩

/-- **E2c: the merge's view.** From the merge's replay of the segment's events `E` from
`mergeMem0` (skipping `held`), under E2b's hypotheses `MergeHyps` for the cells `X` the replay may
change, with the cells an `unwritten` event checks outside `held` in `X`, the own cells written at
the segment's end (`ownEnd`) as `m`'s, covered, and the links between own cells at its end
(`ownLinks`) the segment's. -/
def mergeView {m : Mem T} {seg : Segment} {held : Nat × Nat} {E : List Event}
    {ownEnd : Nat → Cell} {n : Mem T} {X : Nat → Prop}
    (H : MergeHyps m seg (inRange held) E X)
    (hunX : ∀ c, Event.unwritten c ∈ E → inRange held c = false → X c)
    (hrep : E.foldlM (replay (inRange held)) (mergeMem0 m seg) = some n)
    (hown : ∀ k, seg.ownIn k = true → (ownEnd k).state = .written →
      (mergeMem0' m seg).isWritten k = true ∧ (mergeMem0' m seg).word k = (ownEnd k).word) :
    MergeView E seg.ownIn ownEnd seg.links held where
  record := mergeRecord m seg
  step evs e _ := by
    simp only [mergeRecord, eventOps, List.filterMap_append, Abs.addAll, List.foldl_append]
    cases h : e.op? <;> simp [h]
  ok evs he x v w hv hw := by
    obtain ⟨n', hn'⟩ := replay_prefix he hrep
    have h1 := mergeReplay_has H he hn' x v hv
    have h2 := mergeReplay_has H he hn' x w hw
    rw [← h1.2, ← h2.2]
  unwritten evs c he hc' v hv := by
    obtain ⟨n', hn'⟩ := replay_prefix (List.IsPrefix.trans (List.prefix_append _ _) he) hrep
    obtain ⟨n'', hn''⟩ := replay_prefix he hrep
    have hpre := List.IsPrefix.trans (List.prefix_append _ _) he
    have hw := (mergeReplay_has H hpre hn' c v hv).1
    have hX := hunX c (he.subset (List.mem_append_right _ (List.mem_singleton_self _))) hc'
    have hi := (mergeReplay_isWritten H hpre hn' hX hw).1
    rw [List.foldlM_append, hn'] at hn''
    simp [replay, hc', hi] at hn''
  ownEnd evs k he hk hw := by
    obtain ⟨h1, h2⟩ := hown k hk hw
    exact (Abs.le_addAll _ _).has ⟨k, Abs.Conn.rfl', h1, h2⟩
  ownLinks evs k j he hk hj hkj := by
    refine EqvGen.mono (fun a b h ↦ (Abs.le_addAll (absOf (mergeMem0' m seg)) (eventOps evs)).1
      a b h) _ _ (EqvGen.rel k j ?_)
    show j ∈ (mergeMem0' m seg).links k
    simp only [mergeMem0', hk, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_filter.2 ⟨hkj, hj⟩)

end

end ProverAsm.Model.Segments
