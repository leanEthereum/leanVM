module

public import ProverAsm.Model.Segments.Inv
public import ProverAsm.Model.Execute.Link

/-!
# The merge's claim from its step

`DispatchSoundRel` for the segment executor reduces to the merge's invariant's step
(`dispatchSoundRel_of_step`): from a dispatch start related to a statement's state, the merges
follow the serial run (`dispatchSound_of_merges_of`, with `mergeInv_start` and `mergeInv_fin`);
from any other start, the merged state keeps the start's unwritten reads (`dispatch_reads`), so a
start past an unwritten read gives a merged state past one.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable StRelG MemRel
  CellState)
open ProverAsm.Model.Execute.Mem (reads_put reads_ensure reads_setCell linkTo_reads)

@[expose] public section

variable {T : Type}

/-- A replayed event keeps the unwritten reads. -/
theorem replay_reads {skip : Nat → Bool} {m m' : Mem T} {e : Event}
    (h : replay skip m e = some m') : m'.unwrittenReads = m.unwrittenReads := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; rfl
    · rcases hp : m.put c v with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact reads_put hp
  | link a b =>
    simp only [replay] at h
    split at h
    · rcases hp : m.derefCell a b with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h
        cases h
        simp only [Mem.derefCell] at hp
        split at hp
        · exact reads_put hp
        split at hp
        · exact reads_put hp
        · cases hp; simp only [Mem.link, linkTo_reads]
    · cases h
    · split at h
      · cases h; rfl
      · cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; rfl
    · cases h

/-- The replay of a segment's events keeps the unwritten reads. -/
theorem replayAll_reads {skip : Nat → Bool} :
    ∀ {evs : List Event} {m m' : Mem T}, evs.foldlM (replay skip) m = some m' →
      m'.unwrittenReads = m.unwrittenReads
  | [], m, m', h => by cases h; rfl
  | e :: evs, m, m', h => by
    simp only [List.foldlM_cons] at h
    rcases he : replay skip m e with _ | m1
    · rw [he] at h; cases h
    · rw [he] at h
      exact (replayAll_reads h).trans (replay_reads he)

/-- Making an overlay cell's count serial keeps the unwritten reads. -/
theorem putCount_reads (skip : Nat → Bool) (overlay : Nat → Option Over) (m : Mem T) (c : Nat) :
    (putCount skip overlay m c).unwrittenReads = m.unwrittenReads := by
  unfold putCount
  split
  · split
    · dsimp only
      rw [reads_setCell, reads_ensure]
    · rfl
  · rfl

/-- Making the overlay cells' counts serial keeps the unwritten reads. -/
theorem foldl_putCount_reads (skip : Nat → Bool) (overlay : Nat → Option Over) :
    ∀ (l : List Nat) (m : Mem T), (l.foldl (putCount skip overlay) m).unwrittenReads =
      m.unwrittenReads
  | [], _ => rfl
  | c :: l, m => by rw [List.foldl_cons, foldl_putCount_reads, putCount_reads]

/-- **A merge keeps the unwritten reads.** -/
theorem segMerge_reads {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : segMerge s g p b last = some s') :
    s'.1.unwrittenReads = s.1.unwrittenReads := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, lanes⟩ := g
  simp only [segMerge] at h
  split_ifs at h
  all_goals
    split at h
    · cases h
    · rename_i m1 hr
      cases h
      dsimp only
      simp only [foldl_putCount_reads,
        replayAll_reads (evs := seg.events.toList) (by rw [Array.foldlM_toList]; exact hr),
        reads_ensure]

variable [GPowTable T] [SharedGPowTable T]

/-- The merges in turn keep the unwritten reads. -/
theorem mergeAll_reads {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {c : Nat} {s s' : WalkState T} {gs : List SegOut},
      mergeAll (segMachine (T := T) plan) p bs segs c s gs = some s' →
      s'.1.unwrittenReads = s.1.unwrittenReads
  | _, s, s', [], h => by cases h; rfl
  | c, s, s', g :: gs, h => by
    simp only [mergeAll] at h
    rcases hm : segMerge s g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with _ | s1
    · rw [show (segMachine (T := T) plan).merge = segMerge from rfl, hm] at h; cases h
    · rw [show (segMachine (T := T) plan).merge = segMerge from rfl, hm] at h
      exact (mergeAll_reads h).trans (segMerge_reads hm)

/-- **A merged dispatch keeps the start's unwritten reads.** -/
theorem dispatch_reads {plan : Plan} {p : Prediction Arg} {bs : List Nat} {v w : WalkState T}
    {r : Nat} (h : Dispatch (segMachine plan) p bs ((execDriver plan).prepare v r) (some w)) :
    w.1.unwrittenReads = v.1.unwrittenReads := by
  generalize hw : (some w : Option (WalkState T)) = d at h
  cases h with
  | failed => cases hw
  | @ran s' gs hrs =>
    rcases hm : mergeAll (segMachine plan) p bs (bs.length - 1) 0 s' gs with _ | m
    · rw [hm] at hw; cases hw
    · rw [hm, Option.map_some, Option.some.injEq] at hw
      subst hw
      obtain ⟨-, ⟨-, hrest⟩, -⟩ := runSegs_get hrs
      have hs' := congrArg Mem.unwrittenReads hrest
      exact (mergeAll_reads hm).trans hs'

section Stopped

variable {S E C A : Type}

/-- A walk that stopped is at its stop. -/
theorem Walk.reached_of_stopped {I : Interp S E} {stop : Stop} {s t : S}
    (h : Walk I stop s (.ok (true, t))) : reached I stop t = true := by
  generalize hr : (Except.ok (true, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | stopped _ hst => cases hr; exact hst
  | fail => cases hr
  | next _ _ _ _ ih => exact ih hr

/-- Where the checked iterations lead: out of the pass, or to `k` from a state at the last checked
iteration's stop. -/
theorem checks_reached {D : Driver S E C A} {p : Prediction A} {k : S → Prep S E A → Prop} :
    ∀ (ks : List Nat) (u : S) (q : Prep S E A), checks D p k ks u q →
      (∃ o, q = .exit o) ∨
        ∃ v, k v q ∧ ∀ h : ks ≠ [], reached D.toInterp (p.stop (ks.getLast h)) v = true
  | [], u, q, h => .inr ⟨u, h, fun h ↦ (h rfl).elim⟩
  | i :: is, u, q, h => by
    rcases walkThen_cases h with ⟨e, rfl⟩ | ⟨t, rfl⟩ | ⟨t, hw, ht⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · split at ht
      · cases is with
        | nil =>
          rw [checks] at ht
          exact .inr ⟨t, ht, fun _ ↦ Walk.reached_of_stopped hw⟩
        | cons j js =>
          rcases checks_reached (j :: js) t q ht with ho | ⟨v, hk, hl⟩
          · exact .inl ho
          · refine .inr ⟨v, hk, fun _ ↦ ?_⟩
            simpa only [List.getLast_cons_cons] using hl (List.cons_ne_nil j js)
      · exact .inl ⟨_, ht⟩

/-- **A dispatch starts at the loop's pc**: the tests before it stopped there. -/
theorem prep_reached {D : Driver S E C A} {threads : Nat} {s : S} {p : Prediction A} {n : Nat}
    {v : S} (h : prep D threads s (.ready p n v)) :
    reached D.toInterp (p.stop firstIter) v = true := by
  unfold prep at h
  split at h
  · exact h.elim
  · rcases walkThen_cases h with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, -, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, -, hu⟩
    · cases he
    · cases hu
    split at hu
    · cases hu
    · split at hu
      · cases hu
      · rcases checks_reached _ u _ hu with ⟨o, ho⟩ | ⟨v', hk, hl⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            exact hl (by decide)
          · cases hk

end Stopped

omit [SharedGPowTable T] in
/-- At a stop of the loop `p`, the run is at the loop's pc. -/
theorem reached_pc {plan : Plan} {p : Prediction Arg} {i : Nat} {t : WalkState T}
    (h : reached (execInterp plan) (p.stop i) t = true) : t.2.1.pc = p.pc := by
  simp only [Prediction.stop, reached, execInterp, Execute.interpPc, Bool.and_eq_true,
    beq_iff_eq] at h
  exact h.1.2

omit [SharedGPowTable T] in
/-- **A dispatch starts at the loop's pc.** -/
theorem prep_pc {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg} {n : Nat}
    (h : prep (execDriver plan) threads s (.ready p n v)) : v.2.1.pc = p.pc :=
  reached_pc (prep_reached h)

/-- A cell no segment from `c` on writes, written at the dispatch's start `s0`, is written in `t`
with its word: the serial run and the merges only write. -/
def StartKept (s0 : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat)
    (t : WalkState T) : Prop :=
  ∀ k, ¬ Later p bs c k → (s0.1.cells k).state = .written →
    (t.1.cells k).state = .written ∧ (t.1.cells k).word = (s0.1.cells k).word

/-- **The merge's invariant at a related start**: `MergeInv`, the serial memory related to a
statement's, the dispatch start's written cells outside the later segments kept serially, a good
serial table, nothing past the serial `used`, no count past `counts` and a link at every linked
cell, the highest count at least the start's, the run at the loop's pc, and the streams' entries
the start's. -/
def MergeInvG [LawfulGPowTable T] (plan : Plan) (threads : Nat) (v : WalkState T) (p : Prediction Arg) (n : Nat)
    (gs : List SegOut) (c : Nat) (m t : WalkState T) : Prop :=
  MergeInv plan threads v p n gs c m t ∧ (∃ σ, MemRel t.1 σ) ∧
    StartKept (dispatchStart plan v p n) p (bounds n (segmentCount n threads)) c t ∧
    LawfulGPowTable.Inv t.1.g ∧ t.1.Clean ∧ t.1.CountsLe ∧ t.1.LinkedLinks ∧
    v.1.counts ≤ t.1.counts ∧ t.2.1.pc = p.pc ∧
    t.2.1.streams.map (·.entries) = v.2.1.streams.map (·.entries)

variable [LawfulGPowTable T]

/-- **The merge's claim from the invariant's step**: where each merge from a dispatch start
related to a statement's state keeps the invariant while the serial run goes through the
segment's iterations, a merged dispatch is sound. -/
theorem dispatchSoundRel_of_step {names : Array String} {C : Exec.Ctx} {plan : Plan}
    {threads : Nat}
    (step : ∀ v p n gs c m t g m' σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      MergeInvG plan threads v p n gs c m t → gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' →
      ∃ t', Walk (execDriver (T := T) plan).toInterp (p.stop (bound n (segmentCount n threads) (c + 1))) t
        (.ok (true, t')) ∧ MergeInvG plan threads v p n gs (c + 1) m' t') :
    DispatchSoundRel names C plan (segMachine (T := T) plan) threads := by
  have hs := dispatchSound_of_merges_of (D := execDriver (T := T) plan) (M := segMachine plan)
    (threads := threads)
    (R := fun v w t ↦ ∀ σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      WalkRel t w ∧ LawfulGPowTable.Inv w.1.g)
    (fun v ↦ (∃ σ, StRelG names C v.1 v.2.1 σ) ∧ v.1.SerialOk) (MergeInvG plan threads)
    (fun _ _ _ _ _ _ ⟨⟨σ, hσ⟩, hc⟩ hq hr ↦
      ⟨mergeInv_start hq hr fun _ hx ↦ MemRel.linked_of_self hσ.1.mem hx, ⟨σ.mem, hσ.1.mem⟩,
        fun _ _ h ↦ ⟨h, rfl⟩, hσ.2, hc.1, hc.2.1, hc.2.2, le_rfl, prep_pc hq, rfl⟩)
    (fun v p n gs c m t g m' ⟨⟨σ, hσ⟩, hc⟩ ↦ step v p n gs c m t g m' σ hσ hc)
    (fun _ _ _ _ _ _ _ hi σ hσ _ ↦ (mergeInv_fin hi.1).imp_right fun h ↦ h hσ.2)
  intro s p n v w hq hd
  obtain ⟨t, ht, hr⟩ := hs s p n v w hq hd
  by_cases hg : (∃ σ, StRelG names C v.1 v.2.1 σ) ∧ v.1.SerialOk
  · obtain ⟨⟨σ, hσ⟩, hc⟩ := hg
    exact ⟨t, ht, hr ⟨⟨σ, hσ⟩, hc⟩, fun hb ↦ absurd hσ.1.mem.reads hb⟩
  · refine ⟨v, .refl v, fun σ hσ hc ↦ absurd ⟨⟨σ, hσ⟩, hc⟩ hg, fun hb ↦ ?_⟩
    show w.1.unwrittenReads ≠ #[]
    rw [dispatch_reads hd]
    exact hb

end

end ProverAsm.Model.Segments
