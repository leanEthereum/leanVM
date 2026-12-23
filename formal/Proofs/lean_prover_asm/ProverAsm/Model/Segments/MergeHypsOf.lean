module

public import ProverAsm.Model.Segments.OwnHeld
public import ProverAsm.Model.Segments.E2Rec
public import ProverAsm.Model.Segments.E2Links

/-!
# E2b's hypotheses at a merge

E2b's `MergeHyps`, E2c's `hunX` and `replay_recRel`'s hypotheses for the merge of segment `c`'s
out `g` into `m`, on the cells `X` out of the later segments (`¬ Later p bs (c + 1)`):
- the merged memory is unwritten at and past the merge's `used` on `X` (`merged_clean_off`);
- a link of `mergeMem0` starts in `X` and ends in `X` or at a written cell (`m`'s links are out of
  the segments from `c` on, `m_link_out`; an own cell's link to a later cell ends at a written
  cell, `ownLink_later_written`), and starts at a linked cell below the merge's `used`;
- an event's cell not held is in `X`: an own cell, or entered (`PutW`), which the merge's checks
  keep out of the later segments (`overlay_not_later`, `hlinkG_of`);
- an event's cell is below the merge's `used`: a store's is below the segment's (`PutW`), and a
  `link` event's ends are below the segment's `used` or were written at its start (`LinkU`), below
  `t`'s `used` (`start_written_lt`);
- a cell of `X` not written holds `0`: `t`'s (`MemRel`), or an own cell the segment did not write,
  which keeps its start's word (`Keep.wordU`), `t`'s.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Relation
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  MemRel Preserves Arms)
open Reorder

@[expose] public section

/-! ## A `link` event's ends are below `used` or written at the segment's start -/

namespace SegMem

variable {T : Type}

/-- Each `link` event's ends are below the segment's `used`, or written at `s0`. -/
def LinkU (s0 s : SegMem T) : Prop :=
  ∀ a b, Event.link a b ∈ s.seg.events.toList →
    (a < s.seg.used ∨ (s0.view a).state = .written) ∧
      (b < s.seg.used ∨ (s0.view b).state = .written)

/-- `Keep` from `s0`, links below `used`, and `LinkU` from `s0`. -/
def LInv (s0 s : SegMem T) : Prop := Keep s0 s ∧ LB s ∧ LinkU s0 s

theorem Step.lInv {s0 s s' : SegMem T} (hs : Step s s') (ht : TrGrows s s') (h : LInv s0 s) :
    LInv s0 s' :=
  let ⟨hk, hl⟩ := hs h.2.1
  ⟨h.1.trans hk, hl, fun a b hab ↦
    let ⟨h1, h2⟩ := h.2.2 a b (ht.links a b hab)
    ⟨h1.imp_left (lt_of_lt_of_le · hk.used), h2.imp_left (lt_of_lt_of_le · hk.used)⟩⟩

/-- A store's cell is below `used` after it. -/
theorem put_used (s : SegMem T) (c : Nat) (v : E) (hl : LB s) : c < (s.put c v).seg.used := by
  unfold put
  dsimp only
  have hc : c < (s.ensure c).seg.used := by show c < max s.seg.used (c + 1); omega
  have h1 := Step.of_keep (keep_store _ c v hc) (store_links_sub _ c v) (step_ensure s c hl).2
  generalize ((s.ensure c).store c v) = r at h1
  obtain ⟨l, s1⟩ := r
  dsimp only at h1 ⊢
  have hc1 := lt_of_lt_of_le hc h1.1.used
  split
  · exact lt_of_lt_of_le hc1 (step_spreadLoop v _ _ _ h1.2).1.used
  · exact hc1

/-- `derefCell`'s `link` event: an end it saw written was below `used` or written at `s0`
(`Keep.newW`); the other it stores to or links, below `used` after. -/
theorem derefCell_lInv (s0 s : SegMem T) (a b : Nat) (h : LInv s0 s) :
    LInv s0 (s.derefCell a b) := by
  have hstep := step_derefCell s a b h.2.1
  refine ⟨h.1.trans hstep.1, hstep.2, ?_⟩
  have hpv : (LinkSim.pre s a b).view = s.view := by
    unfold LinkSim.pre; rw [slot_view, slot_view]; split <;> rfl
  have hpu : (LinkSim.pre s a b).seg.used = s.seg.used := by
    unfold LinkSim.pre; rw [slot_seg_used, slot_seg_used]; split <;> rfl
  have hpl : LB (LinkSim.pre s a b) := by
    intro k p hp
    unfold LinkSim.pre at hp
    rw [slot_links, slot_links] at hp
    rw [hpu]
    exact h.2.1 k p (by split at hp <;> exact hp)
  have hpe : ∀ x y, Event.link x y ∈ (LinkSim.pre s a b).seg.events.toList →
      Event.link x y ∈ s.seg.events.toList ∨ (x = a ∧ y = b) := by
    intro x y hxy
    unfold LinkSim.pre at hxy
    have := (slot_tr _ a).links x y ((slot_tr _ b).links x y hxy)
    split at this
    · simp only [event, Array.toList_push, List.mem_append, List.mem_singleton,
        Event.link.injEq] at this
      exact this
    · exact .inl this
  have hW : ∀ k, (s.view k).state = .written → k < s.seg.used ∨ (s0.view k).state = .written :=
    fun k hk ↦ (h.1.newW k hk).symm
  have key : ∀ r : SegMem T, s.seg.used ≤ r.seg.used →
      (∀ x y, Event.link x y ∈ r.seg.events.toList →
        Event.link x y ∈ (LinkSim.pre s a b).seg.events.toList) →
      (a < r.seg.used ∨ (s0.view a).state = .written) →
      (b < r.seg.used ∨ (s0.view b).state = .written) → LinkU s0 r := by
    intro r hu hl ha hb x y hxy
    rcases hpe x y (hl x y hxy) with hxy | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := h.2.2 x y hxy
      exact ⟨h1.imp_left (lt_of_lt_of_le · hu), h2.imp_left (lt_of_lt_of_le · hu)⟩
    · exact ⟨ha, hb⟩
  rw [LinkSim.derefCell_eq]
  split
  · next hva =>
    have hu := (step_put _ b (s.view a).word hpl).1.used
    rw [hpu] at hu
    exact key _ hu (put_tr _ _ _).links ((hW a hva).imp_left (lt_of_lt_of_le · hu))
      (.inl (put_used _ _ _ hpl))
  · split
    · next hvb =>
      have hu := (step_put _ a (s.view b).word hpl).1.used
      rw [hpu] at hu
      exact key _ hu (put_tr _ _ _).links (.inl (put_used _ _ _ hpl))
        ((hW b hvb).imp_left (lt_of_lt_of_le · hu))
    · have hu := LinkSim.link_seg_used (LinkSim.pre s a b) a b
      rw [hpu] at hu
      exact key _ (by omega) (link_tr _ a b).links (.inl (by omega)) (.inl (by omega))

variable [GPowTable T] [SharedGPowTable T]

/-- **A segment's operations keep `LInv` from `s0`.** -/
theorem lInv_preserves (s0 : SegMem T) : Preserves (M := SegMem T) (LInv s0) where
  ensure s c h := (step_ensure s c).lInv (ensure_tr s c) h
  written s c h := by
    show LInv s0 (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := (step_observe s c).lInv (observe_tr s c) h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show LInv s0 (match s.observe c with | (x, s) => (x.word, s)).2
    have := (step_observe s c).lInv (observe_tr s c) h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := (step_read s c).lInv (read_tr s c) h
  put s c v m' h e := by cases e; exact (step_put s c v).lInv (put_tr s c v) h
  bump s c h := (step_bump s c).lInv (bump_tr s c) h
  derefCell s a b m' h e := by cases e; exact derefCell_lInv s0 s a b h
  row s t h := (step_of (s := s) (s' := s.row t) rfl rfl rfl rfl rfl rfl rfl).lInv (row_tr s t) h
  gNote s k h := by
    have : Step s (s.gNote k) := by
      unfold gNote; split
      · exact step_of rfl rfl rfl rfl rfl rfl rfl
      · exact .of_keep (keep_abandon s) fun _ _ ↦ id
    exact this.lInv (gNote_tr s k) h
  gGrow s k h := by
    have : Step s (s.gGrow k) := by
      unfold gGrow; split
      · exact .refl s
      · exact .of_keep (keep_abandon s) fun _ _ ↦ id
    exact this.lInv (gGrow_tr s k) h
  gPow s k h := by
    have : Step s (s.gPow k).2 := by
      unfold gPow; split
      · exact .refl s
      · exact .of_keep (keep_abandon s) fun _ _ ↦ id
    exact this.lInv (gPow_tr s k) h
  gLogBelow s x b h := by
    have : Step s (s.gLogBelow x b).2 := by
      unfold gLogBelow
      split
      · exact .refl s
      · split
        · exact .refl s
        · exact step_of rfl rfl rfl rfl rfl rfl rfl
    exact this.lInv (gLogBelow_tr s x b) h

end SegMem

section Walk

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk keeps `LInv` from its start.** -/
theorem segWalk_lInv {plan : Plan} {stop : Stop} {si si' : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {g : SegOut} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p bs c) (.ok (b, (si', g)))) :
    (toSegMem (segInit si p bs c)).LInv (toSegMem (si', g)) :=
  segWalk_pres (SegMem.lInv_preserves _) hw
    ⟨.refl _, segInit_LB si bs c, fun _ _ h ↦ (by cases h)⟩

end Walk

/-! ## The hypotheses at the merge -/

section Merge

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] {plan : Plan}
  {threads : Nat} {s v s' m t si si' m' : WalkState T} {p : Prediction Arg} {n c : Nat}
  {g : SegOut} {gs : List SegOut} {σt : Exec.Mem}

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **A link of `m` is out of the segments from `c` on**: its ends are linked in `t` (`linksIn`,
`linksSelf`, `MemRel`), and the segments from `c` on are not linked in `t`. -/
theorem m_link_out (hq : prep (execDriver plan) threads s (.ready p n v)) (hv : v.1.LinkedLinks)
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hσt : MemRel t.1 σt) (hc : c < segmentCount n threads) {x y : Nat} (h : y ∈ m.1.links x) :
    ¬ Later p (bounds n (segmentCount n threads)) c x ∧
      ¬ Later p (bounds n (segmentCount n threads)) c y := by
  obtain ⟨i, hi, hiv, hyi⟩ : ∃ i, σt.clsOf x = some i ∧ (σt.vals[i]?).join = none ∧
      σt.clsOf y = some i := by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨i, hi, hiv⟩ := MemRel.pending_of_linked hσt (hrel.linksSelf x h)
      exact ⟨i, hi, hiv, hi⟩
    · have ht := hrel.linksIn x y h hxy
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 ht
      obtain ⟨⟨i, hi, hiv⟩, -⟩ := hσt.links x b hb
      refine ⟨i, hi, hiv, ?_⟩
      clear h hxy
      induction ht with
      | single hab => exact (hσt.links _ _ hab).2.trans hi
      | tail _ hbc ih => exact (hσt.links _ _ hbc).2.trans ih
  exact ⟨fun hl ↦ later_t_not_linked hq hv hrel hc hl (MemRel.linked_of_cls hσt hi hiv),
    fun hl ↦ later_t_not_linked hq hv hrel hc hl (MemRel.linked_of_cls hσt hyi hiv)⟩

omit [SharedGPowTable T] [LawfulGPowTable T] in
theorem later_of_succ {bs : List Nat} {k : Nat} (h : Later p bs (c + 1) k) : Later p bs c k :=
  let ⟨j, hj, hj', hk⟩ := h
  ⟨j, by omega, hj', hk⟩

/-- **The merged memory is clean off the later segments' cells**, past its `used` and segment
`c`'s: a cell out of the segments from `c` on is `t`'s (`cellsOut`); one of segment `c`'s is as the
segment ended, which changed cells only below its `used` (`segWalk_keep`), the others being `t`'s
(`cellsNow`). -/
theorem merged_clean_off (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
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

omit [SharedGPowTable T] in
/-- Segment `c`'s own cell at its start is `t`'s. -/
theorem segInit_own_t (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    {k : Nat} (hk : ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true) :
    (segInit si p (bounds n (segmentCount n threads)) c).1.1.cells k = t.1.cells k := by
  have hsi' : si.1.cells k = (dispatchStart plan v p n).1.cells k := by
    refine hsi.1 k fun ⟨j, _, hj, hjk⟩ ↦ ?_
    have hjs : j < segmentCount n threads := by omega
    have := owns_unique Ar hq hjs hc (segCells_owns hq hjs hjk) ((ownIn_segOwn hc).1 hk)
    omega
  rw [hrel.cellsNow (by rw [bounds_length]; omega) k (.inl hk), segInit_cells_congr hsi'.symm]

omit [SharedGPowTable T] in
/-- **A cell written at segment `c`'s start lies below `t`'s `used`**: an own cell is `t`'s, and
another is the one the segment would enter, which `t` holds written (`hfw`, `freshWritten`). -/
theorem start_written_lt (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (htc : t.1.Clean) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    (hfw : ∀ k, (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).own k = false →
      ((toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).fresh k).state =
        .written → t.1.isWritten k = true)
    {k : Nat}
    (hk : ((toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).view k).state =
      .written) : k < t.1.used := by
  by_contra hn
  cases ho : (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).own k
  · have hf : ((toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).fresh k).state =
        .written := by
      simp only [SegMem.view, ho, Bool.false_eq_true, ↓reduceIte] at hk
      have hov : (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).seg.overlay k =
          none := rfl
      rwa [hov] at hk
    have := hfw k ho hf
    simp [Mem.isWritten, Mem.covered, hn] at this
  · have hk' : ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true := by
      rw [← segInit_own si p _ c]; exact ho
    simp only [SegMem.view, ho, ↓reduceIte] at hk
    change ((segInit si p (bounds n (segmentCount n threads)) c).1.1.cells k).state = _ at hk
    rw [segInit_own_t Ar hq hrel hc hsi hk', htc k (Nat.le_of_not_lt hn)] at hk
    cases hk

/-- **E2b's hypotheses at the merge**: `MergeHyps` on the cells out of the later segments, E2c's
`hunX`, and `replay_recRel`'s. -/
theorem mergeHyps_of (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hvc : v.1.Clean) (hv : v.1.LinkedLinks)
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hσt : MemRel t.1 σt) (htc : t.1.Clean) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false)
    (hoff : MemOff (fun k ↦ ∃ j, 0 + c < j ∧ j + 1 < (bounds n (segmentCount n threads)).length ∧
      SegCells p (bounds n (segmentCount n threads)) j k) si'.1 s'.1)
    (hm : segMerge m g p (bound n (segmentCount n threads) (c + 1))
      (Nat.beq (c + 1) (segmentCount n threads)) = some m')
    (hm' : segMerge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m') :
    let bs := bounds n (segmentCount n threads)
    let skip := mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads))
    let E := g.2.1.events.toList
    let X := fun k ↦ ¬ Later p bs (c + 1) k
    MergeHyps m.1 g.2.1 skip E X ∧
    (∀ c, Event.unwritten c ∈ E → skip c = false → X c) ∧
    (∀ x y, y ∈ (mergeMem0 m.1 g.2.1).links x → (m.1.cells x).state = .linked) ∧
    (∀ x y, y ∈ (mergeMem0 m.1 g.2.1).links x → y < max m.1.used g.2.1.used) ∧
    (∀ c v, Event.put c v ∈ E → skip c = false → c < max m.1.used g.2.1.used) ∧
    (∀ x, X x → (m.1.cells x).state ≠ .written → (m.1.cells x).word = 0) := by
  intro bs skip E X
  have hoffL : MemOff (Later p bs (c + 1)) si'.1 s'.1 :=
    hoff.mono fun k ⟨j, hj, hj', hk⟩ ↦ ⟨j, by omega, hj', hk⟩
  have hclean := segInit_cleanY Ar hq hvc hc hsi
  have hown : g.2.1.own = segOwn p bs c := (segWalk_frame hw).1.trans (segInit_own si p bs c)
  have hgown : ∀ k, g.2.1.ownIn k = true → ownIn (segOwn p bs c) k = true := fun k h ↦ by
    rw [← hown]; exact h
  have hK := segWalk_keep hw (segInit_LB si bs c)
  obtain ⟨Xe, hXe, hP⟩ := hK.events
  have hXE : Xe = E := by
    have : (toSegMem (segInit si p bs c)).seg.events.toList = [] := rfl
    rw [this, List.nil_append] at hXe
    exact hXe.symm
  subst hXE
  have hsym := segWalk_linkSym hw (segInit_linkSym hclean)
  -- A cell own or entered, not held, is out of the later segments.
  have hentX : ∀ k, (g.2.1.ownIn k = true ∨ (g.2.1.overlay k).isSome) → skip k = false → X k := by
    intro k hk hs
    rcases hk with hk | hk
    · exact ownIn_not_later Ar hq hc k (hgown k hk)
    · rcases overlay_not_later hq hw hab hk with h | h
      · exact h
      · exact absurd (hs.symm.trans h) Bool.false_ne_true
  have hputE : ∀ c v, Event.put c v ∈ E → g.2.1.ownIn c = true ∨ (g.2.1.overlay c).isSome := by
    intro c v hcv
    cases ho : g.2.1.ownIn c
    · exact .inr ((hP.1 c v hcv).2 ho).1
    · exact .inl rfl
  -- `mergeMem0`'s links: `m`'s, or an own cell's.
  have hm0 : ∀ x y, y ∈ (mergeMem0 m.1 g.2.1).links x →
      y ∈ m.1.links x ∨ (g.2.1.ownIn x = true ∧ y ∈ g.2.1.links x) := by
    intro x y h
    simp only [mergeMem0, mergeUsed_links] at h
    split at h
    · rcases List.mem_append.1 h with h | h
      · exact .inl h
      · exact .inr ⟨by assumption, h⟩
    · exact .inl h
  have hmL : ∀ x y, y ∈ m.1.links x → X x ∧ X y := fun x y h ↦
    let ⟨h1, h2⟩ := m_link_out hq hv hrel hσt hc h
    ⟨fun hl ↦ h1 (later_of_succ hl), fun hl ↦ h2 (later_of_succ hl)⟩
  have hcX := merged_clean_off Ar hq hrel htc hc hsi hw hoffL
  -- An own cell with links is linked in `m`.
  have hownLk : ∀ x, g.2.1.ownIn x = true → g.2.1.links x ≠ [] →
      (m.1.cells x).state = .linked := by
    intro x hx hne
    have h1 := hsym.2.1 x hne
    have hxo : (toSegMem (si', g)).own x = true := hx
    simp only [SegMem.view, hxo, ↓reduceIte] at h1
    rw [own_m_cells Ar hq hrel hc hoff (hgown x hx)]
    exact h1
  refine ⟨⟨hcX, ?_, hl_of Ar hq hv hrel hσt hc hw hclean hoff, hr_of hq hv hrel hσt hc hw hclean,
    fun c v hcv hs ↦ hentX c (hputE c v hcv) hs, ?_,
    fun c v hcv hs ↦ held_put_written Ar hq hr hrel hc hw hm c v hcv hs⟩,
    fun c hcv hs ↦ hentX c ((hP.2 c hcv).imp (fun h ↦ h) id) hs, ?_, ?_, ?_, ?_⟩
  · -- links0
    intro x y h
    rcases hm0 x y h with h | ⟨hx, hy⟩
    · exact ⟨(hmL x y h).1, .inl (hmL x y h).2⟩
    · refine ⟨ownIn_not_later Ar hq hc x (hgown x hx), ?_⟩
      by_cases hL : Later p bs (c + 1) y
      · exact .inr (ownLink_later_written Ar hq hr hrel hc hw hab hm' hx hy hL)
      · exact .inl hL
  · -- linkX
    intro a b hab' ha hb
    obtain ⟨h1, h2⟩ := hlinkG_of Ar hq hw hab hc hm' a b hab'
    refine ⟨h1.resolve_right fun h ↦ ?_, h2.resolve_right fun h ↦ ?_⟩
    · exact absurd (ha.symm.trans h.1) Bool.false_ne_true
    · exact absurd (hb.symm.trans h.1) Bool.false_ne_true
  · -- hlk
    intro x y h
    rcases hm0 x y h with h | ⟨hx, hy⟩
    · exact (m_link hq hv hrel hσt hc h).1
    · exact hownLk x hx (List.ne_nil_of_mem hy)
  · -- hU0
    intro x y h
    rcases hm0 x y h with h | ⟨hx, hy⟩
    · have hly := (m_link hq hv hrel hσt hc h).2.1
      by_contra hn
      have := hcX y (Nat.le_of_not_lt hn) (hmL x y h).2
      rw [this] at hly; cases hly
    · exact lt_of_lt_of_le (hsym.1.links x y hy) (le_max_right _ _)
  · -- hUput
    intro c v hcv _
    exact lt_of_lt_of_le (hP.1 c v hcv).1 (le_max_right _ _)
  · -- hz
    intro x hX hnw
    by_cases hLc : Later p bs c x
    · -- One of segment `c`'s own cells: the segment kept its start's word, `t`'s.
      obtain ⟨j, hj, hjl, hkj⟩ := hLc
      have hjc : j = c := by
        rcases Nat.eq_or_lt_of_le hj with h | h
        · exact h.symm
        · exact absurd ⟨j, h, hjl, hkj⟩ hX
      subst hjc
      have hko := segCells_ownIn hq hc x hkj
      have hxo : (toSegMem (si', g)).own x = true := by
        rw [show (toSegMem (si', g)).own x = ownIn g.2.1.own x from rfl, hown]
        exact hko
      have hxo0 : (toSegMem (segInit si p bs j)).own x = true := by
        rw [show (toSegMem (segInit si p bs j)).own x = ownIn (segOwn p bs j) x from rfl]
        exact hko
      rw [own_m_cells Ar hq hrel hc hoff hko] at hnw ⊢
      have hv1 : (toSegMem (si', g)).view x = si'.1.cells x := by
        simp only [SegMem.view, hxo, ↓reduceIte]; rfl
      have hv0 : (toSegMem (segInit si p bs j)).view x = t.1.cells x := by
        simp only [SegMem.view, hxo0, ↓reduceIte]
        exact segInit_own_t Ar hq hrel hc hsi hko
      have hwu := hK.wordU x (by rw [hv1]; exact hnw)
      rw [hv1, hv0] at hwu
      rw [hwu]
      refine word_zero_of_memRel hσt fun ht ↦ hnw ?_
      have := (hK.written x (by rw [hv0]; exact ht)).1
      rwa [hv1] at this
    · rw [hrel.cellsOut x hLc] at hnw ⊢
      exact word_zero_of_memRel hσt hnw

/-- **`replay_recRel`'s `hUlink`**: a `link` event's ends are below the segment's `used`, or written
at its start (`LinkU`), below `t`'s `used` (`start_written_lt`). -/
theorem hUlink_of (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (htc : t.1.Clean) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    {stop : Stop} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g))))
    (hfw : ∀ k, (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).own k = false →
      ((toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).fresh k).state =
        .written → t.1.isWritten k = true) :
    ∀ a b, Event.link a b ∈ g.2.1.events.toList →
      a < max m.1.used g.2.1.used ∧ b < max m.1.used g.2.1.used := by
  intro a b hab'
  obtain ⟨h1, h2⟩ := (segWalk_lInv hw).2.2 a b hab'
  have hmu : m.1.used = t.1.used := hrel.used
  have hlt : ∀ k, (k < g.2.1.used ∨
      ((toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).view k).state =
        .written) → k < max m.1.used g.2.1.used := by
    intro k hk
    rcases hk with hk | hk
    · exact lt_of_lt_of_le hk (le_max_right _ _)
    · have := start_written_lt Ar hq hrel htc hc hsi hfw hk
      omega
  exact ⟨hlt a h1, hlt b h2⟩

end Merge

end

end ProverAsm.Model.Segments
