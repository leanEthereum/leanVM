module

public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2c
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.Spec
public import ProverAsm.Model.Segments.Sim.Assemble

/-!
# The merge's step

A segment's start is the serial run at its first iteration, shifted (`segInit_run_shift`): the
segment's run starts at the stop's frame and cursors with no steps and no bytecode counts, the
serial run there has `t`'s steps and counts on top.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Stream GPowTable LawfulGPowTable)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

omit [SharedGPowTable T] in
/-- **A segment starts at the serial run's state, shifted**: the serial run `t` at segment `c`'s
first iteration, at its frame and cursors (`MergeRel.atStart`, `MergeRel.run`), at the loop's pc
and with the dispatch's streams, is the segment's start run shifted by `t`'s steps and counts. -/
theorem segInit_run_shift {plan : Plan} {threads : Nat} {s v si s' m t : WalkState T}
    {p : Prediction Arg} {n : Nat} {gs : List SegOut} {c : Nat}
    (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hpc : t.2.1.pc = p.pc)
    (hent : t.2.1.streams.map (·.entries) = v.2.1.streams.map (·.entries))
    (hsi : si.2 = (dispatchStart plan v p n).2) :
    t.2.1 = (segInit si p (bounds n (segmentCount n threads)) c).2.1.shift t.2.1.steps
      t.2.1.bytecodeCount := by
  set st := p.start ((bounds n (segmentCount n threads)).getD c 0) with hst
  have hcur := prep_cursors hq ((bounds n (segmentCount n threads)).getD c 0)
  have hvs : si.2.1.streams = v.2.1.streams := by rw [hsi]; rfl
  have hrun := hrel.run
  have hat := hrel.atStart
  -- `t`'s frame, cursors and streams are `m`'s.
  have hfp : t.2.1.fp = st.fp := by rw [hrun]; exact congrArg Start.fp hat
  have hnf : t.2.1.nextFree = st.nextFree := by rw [hrun]; exact congrArg Start.nextFree hat
  have hnx : (t.2.1.streams.map (·.next)).toList = st.cursors := by
    rw [hrun]; exact congrArg Start.cursors hat
  have hsz : t.2.1.streams.size = v.2.1.streams.size := by
    have := congrArg Array.size hent
    simpa using this
  generalize ht : t.2.1 = r at hpc hfp hnf hnx hsz hent ⊢
  obtain ⟨pc, fp, nf, steps, streams, bc⟩ := r
  simp only at hpc hfp hnf hnx hsz hent
  simp only [segInit, Run.shift, Nat.add_zero, Run.mk.injEq, hvs]
  refine ⟨hpc, hfp, hnf, trivial, ?_, trivial⟩
  apply Array.ext
  · simp only [Array.size_zipWith, List.size_toArray, hsz]
    have hl := congrArg List.length hnx
    simp only [Array.length_toList, Array.size_map] at hl
    omega
  · intro i h1 h2
    simp only [Array.getElem_zipWith, List.getElem_toArray]
    have he := congrArg (·[i]?) hent
    simp only [Array.getElem?_map] at he
    have hn : st.cursors[i]? = some streams[i].next := by
      rw [← hnx]; simp [h1]
    rw [List.getElem?_eq_some_iff] at hn
    obtain ⟨_, hn⟩ := hn
    have hv : i < v.2.1.streams.size := by omega
    rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem hv] at he
    simp only [Option.map_some, Option.some.injEq] at he
    cases hs : streams[i]
    rw [hs] at he hn
    simp only at he hn ⊢
    rw [he, hn]

omit [SharedGPowTable T] in
/-- Where the serial links come from, at a segment's start: `t`'s, with no events and no segment
links yet. -/
theorem segHist_init [LawfulGPowTable T] (ctx : SegCtx T) {si : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} :
    SegHist ctx ctx.t (toSegMem (segInit si p bs c)) where
  serialLinks _ _ h := .inl h
  tLinks _ _ h := .inl h
  ownLinks _ _ _ _ h := by cases h
  evLinks _ _ h := by cases h

omit [GPowTable T] [SharedGPowTable T] in
/-- **A segment that did not give up ends without the escape**, against its own end: its events
are the context's and its own cells and links the context's end. -/
theorem not_segEsc_end {ctx : SegCtx T} {y : SegMem T} (hab : y.seg.abandoned = false)
    (hE : ctx.E = y.seg.events.toList) (hend : ctx.ownEnd = y.mem.cells)
    (hlinks : ctx.ownLinks = y.seg.links) : ¬ SegEsc ctx y := by
  rintro (h | h | ⟨k, -, hw, hn⟩ | ⟨k, j, -, -, hj, hn, -⟩)
  · rw [hab] at h; cases h
  · exact h (hE ▸ List.prefix_refl _)
  · exact hn ⟨hend ▸ hw, hend ▸ rfl⟩
  · exact hn (hlinks ▸ hj)

end

end ProverAsm.Model.Segments
