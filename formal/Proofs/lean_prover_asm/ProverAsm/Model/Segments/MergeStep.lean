module

public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2c
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.Spec
public import ProverAsm.Model.Segments.Sim.Assemble
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.SerialKeep

/-!
# The merge's step

A segment's start is the serial run at its first iteration, shifted (`segInit_run_shift`): the
segment's run starts at the stop's frame and cursors with no steps and no bytecode counts, the
serial run there has `t`'s steps and counts on top.

**The merge's step** (`mergeInv_step`): from the merge's invariant at segment `c`, segment `c`'s
start is in the lockstep relations with the serial memory (`segSim_init`, `segHist_init`) under
the merge's view (`mergeView`), the serial run goes through the segment's iterations with it
(`segWalk_sim`), and its end gives the invariant at `c + 1` (`segSpec`, `mergeRel_of_merge`).
`dispatchSoundRel_segMachine` is the segment executor's dispatch, sound; it still takes the merged
memory clean (`hcP`, for E2c's `mergeView` only: off the later cells it holds,
`merged_clean_off`) and the replay against the merge's record (`hE2P`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Stream GPowTable LawfulGPowTable Arms
  maxIndex maxSteps MemRel)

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

/-! ## The merge's step -/

section Step

variable [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx}
  {plan : Plan}
  {threads : Nat}

omit [LawfulSharedGPowTable T] in
/-- **The merged memory is clean off the later segments' cells**, past its `used` and segment
`c`'s: a cell out of the segments from `c` on is `t`'s (`cellsOut`); one of segment `c`'s is as the
segment ended, which changed cells only below its `used` (`segWalk_keep`), the others being `t`'s
(`cellsNow`). -/
theorem merged_clean_off (Ar : Arms T) {v s s' m t si si' : WalkState T} {p : Prediction Arg}
    {n : Nat} {gs : List SegOut} {c : Nat} {g : SegOut}
    (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (htc : t.1.Clean) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    {stop : Stop} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g))))
    (hoff : MemOff (Later p (bounds n (segmentCount n threads)) (c + 1)) si'.1 s'.1) :
    ∀ k, max m.1.used g.2.1.used ≤ k →
      ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k →
      (m.1.cells k).state = .unwritten := by
  set bs := bounds n (segmentCount n threads) with hbs
  intro k hk hL
  have htu : m.1.used = t.1.used := hrel.used
  by_cases hLc : Later p bs c k
  · -- One of segment `c`'s cells.
    obtain ⟨j, hj, hjl, hkj⟩ := hLc
    have hjc : j = c := by
      rcases Nat.eq_or_lt_of_le hj with h | h
      · exact h.symm
      · exact absurd ⟨j, h, hjl, hkj⟩ hL
    subst hjc
    rw [hrel.cellsLater k ⟨j, le_rfl, hjl, hkj⟩, hoff.1 k hL]
    have hK := segWalk_keep hw (segInit_LB si bs j)
    have hgu : g.2.1.used = (toSegMem (si', g)).seg.used := rfl
    by_cases e : si'.1.cells k = (segInit si p bs j).1.1.cells k
    · -- Unchanged: `t`'s, unwritten past `t`'s `used`.
      have hsi' : si.1.cells k = (dispatchStart plan v p n).1.cells k := by
        refine hsi.1 k fun ⟨j', _, hj', hjk⟩ ↦ ?_
        have hjs : j' < segmentCount n threads := by omega
        have := owns_unique Ar hq hjs hc (segCells_owns hq hjs hjk) (segCells_owns hq hc hkj)
        omega
      have hlen : j + 1 < bs.length := hjl
      rw [e, ← segInit_cells_congr hsi'.symm, ← hrel.cellsNow hlen k hkj,
        htc k (by omega)]
      rfl
    · have := hK.cells k e
      have : k < g.2.1.used := lt_of_lt_of_le this (le_of_eq hgu.symm)
      omega
  · rw [hrel.cellsOut k hLc, htc k (by omega)]
    rfl

/-- **The merge's step**, for one merge: from the merge's invariant at segment `c` and the merge
of segment `c`'s out `g`, the serial run goes through segment `c`'s iterations, in lockstep with
the segment (`segWalk_sim`), and the invariant holds at `c + 1`. Two hypotheses are left: the
merged memory clean (`hcP`, which only E2c's `mergeView` takes) and the replay's result against
the merge's record (`hE2P`). -/
theorem mergeInv_step (Ar : Arms T) (hsz : plan.prog.size ≤ maxIndex)
    {v : WalkState T} {p : Prediction Arg} {n : Nat} {gs : List SegOut} {c : Nat}
    {m t : WalkState T} {g : SegOut} {m' : WalkState T} {σ : Exec.St}
    (hσ : Execute.StRelG names C v.1 v.2.1 σ) (hvok : v.1.SerialOk)
    (hinv : MergeInvG plan threads v p n gs c m t) (hgc : gs[c]? = some g)
    (hm : segMerge m g p (bound n (segmentCount n threads) (c + 1))
      (Nat.beq (c + 1) (segmentCount n threads)) = some m')
    (hcP : m.1.Clean)
    (hE2P : ∀ m1, g.2.1.events.toList.foldlM
        (replay (mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads))))
        (mergeMem0 m.1 g.2.1) = some m1 →
      RecRel m1 (mergeRecord m.1 g.2.1 g.2.1.events.toList)
        (fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k) ∧
      (∀ k, Later p (bounds n (segmentCount n threads)) (c + 1) k → m1.cells k = m.1.cells k) ∧
      (∀ x y, y ∈ m1.links x → ¬ Later p (bounds n (segmentCount n threads)) (c + 1) x) ∧
      m1.used = max m.1.used g.2.1.used) :
    ∃ t', Walk (execDriver (T := T) plan).toInterp
        (p.stop (bound n (segmentCount n threads) (c + 1))) t (.ok (true, t')) ∧
      MergeInvG plan threads v p n gs (c + 1) m' t' := by
  set segs := segmentCount n threads with hsegs
  set bs := bounds n segs with hbs
  set last := Nat.beq (c + 1) segs with hlast
  obtain ⟨⟨s, s', hq, hr, hrel⟩, ⟨σt, hσt⟩, hkept, htab, htc, htcl, htLL, hcnt, htpc, hent⟩ :=
    hinv
  set s0 := dispatchStart plan v p n with hs0
  have hσv : MemRel v.1 σ.mem := hσ.1.mem
  have hgv : LawfulGPowTable.Inv v.1.g := hσ.2
  -- Segment `c`'s run.
  have hlen : gs.length = segs := by
    have := RunSegs.length hr
    rw [bounds_length] at this
    omega
  have hc : c < segs := by
    have := (List.getElem?_eq_some_iff.1 hgc).1
    omega
  have hclen : c + 1 < bs.length := by rw [hbs, bounds_length]; omega
  obtain ⟨-, -, hget⟩ := runSegs_get hr
  obtain ⟨si, si', hw, hab, hsi2, hsi, -, hoff', hkeep⟩ := hget c g hgc
  simp only [Nat.zero_add] at hw hkeep
  have hoff : MemOff (Later p bs (c + 1)) si'.1 s'.1 :=
    hoff'.mono fun k ⟨j, hj, hj', hk⟩ ↦ ⟨j, by omega, hj', hk⟩
  have hb : bs.getD (c + 1) 0 = bound n segs (c + 1) := bounds_getD (by omega)
  have hm' : segMerge m g p (bs.getD (c + 1) 0) last = some m' := by rw [hb]; exact hm
  -- The merge's view.
  have hclean := segInit_cleanY Ar hq hvok.1 hc hsi
  obtain ⟨m1, hrep, hnsteps, -⟩ := segMerge_some hm'
  let view := mergeView (held := if last then (0, 0) else g.2.1.next)
    (ownEnd := si'.1.cells) hcP (hl_of Ar hq hvok.2.2 hrel hσt hc hw hclean hoff')
    (hr_of hq hvok.2.2 hrel hσt hc hw hclean)
    (held_put_written Ar hq hr hrel hc hw hm) hrep
    (ownEnd_mergeMem0' Ar hq hrel htc hc hsi hw hoff)
  let ctx : SegCtx T := ⟨t.1, σt, g.2.1.events.toList, ownIn g.2.1.own, si'.1.cells, g.2.1.links,
    if last then (0, 0) else g.2.1.next, view, s0.1.g⟩
  have hrec : ∀ evs, ctx.view.record evs = mergeRecord m.1 g.2.1 evs := fun _ ↦ rfl
  -- The lockstep relations at the segment's start.
  have hS0 : SegSim ctx t.1 (toSegMem (segInit si p bs c)) :=
    segSim_init Ar hq hrel (fun k hk hw0 ↦ hkept k hk hw0) hσt htab htc hσv hgv hvok.1 hc hsi hw hm
      view (by rw [hrec]; exact memAbs_sub_mergeRecord Ar hq hr hrel hσt htc hc hsi hw hoff)
  have hH0 : SegHist ctx t.1 (toSegMem (segInit si p bs c)) := segHist_init ctx
  -- The serial run through the segment's iterations.
  have hrun0 := segInit_run_shift hq hrel htpc hent hsi2
  have hesc : ¬ SegEsc ctx (toSegMem (si', g)) := not_segEsc_end hab rfl rfl rfl
  have hsteps : t.2.1.steps + g.1.steps ≤ maxSteps := by
    have : t.2.1.steps = m.2.1.steps := by rw [hrel.run]
    omega
  obtain ⟨t', hwalk, ⟨hS, hH⟩, hrun, hks⟩ := segWalk_sim (segSimulatesHist ctx) hsz hw hesc hsteps
    (u := t) ⟨hS0, hH0⟩ hrun0 (show t.2.2 = t.2.2 ++ #[] by simp)
  obtain ⟨hok', hcnt', hpc', hent'⟩ := walk_keeps hwalk ⟨htc, htcl, htLL⟩ hcnt hent
  -- The serial record at the segment's end.
  have hspec := segSpec (fun k ↦ ¬ Later p bs (c + 1) k) hS hH hσt rfl hok'.2.2
    (fun x _ hx ↦ by rw [hrec]; exact mergeRecord_touched_t hrel g.2.1 x hx)
    (fun x hx hl ↦ by rw [hrec]; exact mergeRecord_touched_own m.1 g.2.1 x hx hl)
  have hσ' : ∃ σ', MemRel t'.1 σ' := let ⟨σ', _, h, _⟩ := hS.spec; ⟨σ', h⟩
  -- The merge's invariant at segment `c + 1`.
  have hrel' : MergeRel p bs gs (c + 1) s0 s' m' t' := by
    refine mergeRel_of_merge (ctx := ctx) (last := last) hrel htc hσt hclen hgc hoff hkeep rfl rfl
      hS hrun hks (segWalk_pc hw) htpc (segWalk_entries_eq hq hw hsi2 hent) hspec htLL hok'.2.2 hm'
      (fun _ _ ↦ Iff.rfl) (fun a w ↦ ?_) (by rw [hrec]; exact hE2P)
      (predArgs_count_le hq hvok.2.1 hcnt hrel.counts _) (segCells_ownIn hq hc)
      (ownIn_not_later Ar hq hc) (held_later hc hw) (held_segCells hc hw) segCells_later
      (predCell_not_linked hq _) (fun k hk hP _ ↦ (held_merged Ar hq hr hrel hc hw hk hP).2)
      (held_overlay_init hw) (hlinkG_of Ar hq hw hab hc hm') (hovG_of hq hw hab)
      (fun k hk _ ↦ later_not_linked hq hvok.2.2 k hk) (held_untouched hq hc hw)
      (segInit_next_cells hq hσv hc hw) (hm1Linked_of Ar hq hvok.2.2 hrel htLL hc hsi hw hoff')
    -- A value of the merge's record before its events is a written cell of `m`.
    intro ha
    have hcells : (mergeMem0' m.1 g.2.1).cells a = m.1.cells a := by
      show (mergeUsed m.1 g.2.1).cells a = _
      rw [mergeUsed_cells]
    obtain ⟨h1, h2⟩ := ha
    change (mergeMem0' m.1 g.2.1).isWritten a = true at h1
    change (mergeMem0' m.1 g.2.1).word a = w at h2
    by_cases hlt : a < (mergeMem0' m.1 g.2.1).used
    · simp only [Mem.isWritten, Mem.covered, hlt, ↓reduceIte, beq_iff_eq, hcells] at h1
      simp only [Mem.word, Mem.covered, hlt, ↓reduceIte, hcells] at h2
      exact ⟨h1, h2⟩
    · simp [Mem.isWritten, Mem.covered, hlt] at h1
  refine ⟨t', by rw [execDriver_toInterp, ← hb]; exact hwalk,
    ⟨s, s', hq, hr, hrel'⟩, hσ', fun k hk hw0 ↦ ?_, hS.tableU, hok'.1, hok'.2.1, hok'.2.2, hcnt',
    hpc', hent'⟩
  obtain ⟨h1, h2⟩ := hkept k hk hw0
  obtain ⟨h3, h4⟩ := walk_written_kept hwalk k h1
  exact ⟨h3, h4.trans h2⟩

/-- The replay's result against the merge's record outside the later segments, as
`mergeRel_of_merge` takes it (E3's `hE2`). -/
def ReplayRec (p : Prediction Arg) (n threads c : Nat) (m : WalkState T) (g : SegOut) : Prop :=
  ∀ m1, g.2.1.events.toList.foldlM
      (replay (mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads))))
      (mergeMem0 m.1 g.2.1) = some m1 →
    RecRel m1 (mergeRecord m.1 g.2.1 g.2.1.events.toList)
      (fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k) ∧
    (∀ k, Later p (bounds n (segmentCount n threads)) (c + 1) k → m1.cells k = m.1.cells k) ∧
    (∀ x y, y ∈ m1.links x → ¬ Later p (bounds n (segmentCount n threads)) (c + 1) x) ∧
    m1.used = max m.1.used g.2.1.used

/-- **The merge's step**, in `dispatchSoundRel_of_step`'s form, given for every merge the merged
memory clean (`hcP`) and the replay's result against the merge's record (`hE2P`). -/
theorem mergeInv_step_all (Ar : Arms T) (hsz : plan.prog.size ≤ maxIndex)
    (hcP : ∀ (v : WalkState T) p n gs c m t g m', MergeInvG plan threads v p n gs c m t →
      gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' → m.1.Clean)
    (hE2P : ∀ (v : WalkState T) p n gs c m t g m', MergeInvG plan threads v p n gs c m t →
      gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' → ReplayRec p n threads c m g) :
    ∀ v p n gs c m t g m' σ, Execute.StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      MergeInvG plan threads v p n gs c m t → gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' →
      ∃ t', Walk (execDriver (T := T) plan).toInterp
          (p.stop (bound n (segmentCount n threads) (c + 1))) t (.ok (true, t')) ∧
        MergeInvG plan threads v p n gs (c + 1) m' t' :=
  fun _ _ _ _ _ _ _ _ _ _ hσ hvok hinv hgc hm ↦
    mergeInv_step Ar hsz hσ hvok hinv hgc hm (hcP _ _ _ _ _ _ _ _ _ hinv hgc hm)
      (hE2P _ _ _ _ _ _ _ _ _ hinv hgc hm)

/-- **The segment executor's dispatch is sound**, given `hcP` and `hE2P`. -/
theorem dispatchSoundRel_segMachine (Ar : Arms T) (hsz : plan.prog.size ≤ maxIndex)
    (hcP : ∀ (v : WalkState T) p n gs c m t g m', MergeInvG plan threads v p n gs c m t →
      gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' → m.1.Clean)
    (hE2P : ∀ (v : WalkState T) p n gs c m t g m', MergeInvG plan threads v p n gs c m t →
      gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' → ReplayRec p n threads c m g) :
    DispatchSoundRel names C plan (segMachine (T := T) plan) threads :=
  dispatchSoundRel_of_step (mergeInv_step_all Ar hsz hcP hE2P)

end Step

end

end ProverAsm.Model.Segments
