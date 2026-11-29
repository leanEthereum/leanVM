/-
  LeanVM.Compiler.Complete.ExecInv

  How the walk's invariant (`IW.WInv`) carries over when the instance's events go on: the steps
  of the events entered, their writes and names, the new track.
-/

module

public import LeanVM.Compiler.Complete.ExecStmt
public import LeanVM.Compiler.ModedPass

/-!
# Carrying the walk's invariant

`WInv.extend`: from `WInv` at the events entered `en`, the events entered `en ++ as` (atoms), the
events done growing by the atoms `ys` (`doneEv`), the track growing, the invariant holds again
once the new events' names and writes are on the track and the bookkeeping (bump pointer,
cursors, queues) is the new one. The steps of the instance's events (`weave`) are its own (its
frame, valuation and parameters, the events before them as their `pre`) or its callees'.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## Steps of events -/

theorem weave_append (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (l1 l2 pre : List Ev) (kss : List (List Step)),
      weave id σ ps (l1 ++ l2) pre kss =
        weave id σ ps l1 pre kss ++ weave id σ ps l2 (pre ++ l1) (kss.drop (calls l1).length)
  | [], l2, pre, kss => by simp [weave, calls]
  | e :: l1, l2, pre, kss => by
      cases hc : e.call? with
      | none =>
          simp only [List.cons_append, weave, hc, weave_append id σ ps l1 l2 (pre ++ [e]) kss]
          simp [calls, hc]
      | some c =>
          simp only [List.cons_append, weave, hc, weave_append id σ ps l1 l2 (pre ++ [e]) kss.tail]
          simp [calls, hc, List.drop_tail]

theorem weave_mem (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (l pre : List Ev) (kss : List (List Step)) (s : Step), s ∈ weave id σ ps l pre kss →
      (∃ ks ∈ kss, s ∈ ks) ∨ (s.id = id ∧ s.σ = σ ∧ s.params = ps ∧ s.pre ++ [s.ev] <+: pre ++ l)
  | [], _, _, s, h => by simp [weave] at h
  | e :: l, pre, kss, s, h => by
      simp only [weave] at h
      split at h
      · rw [List.mem_append, List.mem_cons] at h
        rcases h with h | rfl | h
        · left
          cases kss with
          | nil => simp at h
          | cons k ks => exact ⟨k, List.mem_cons_self, h⟩
        · exact Or.inr ⟨rfl, rfl, rfl, ⟨l, by simp⟩⟩
        · rcases weave_mem id σ ps l (pre ++ [e]) kss.tail s h with ⟨ks, hk, hs⟩ | ⟨h1, h2, h3, h4⟩
          · exact Or.inl ⟨ks, List.mem_of_mem_tail hk, hs⟩
          · exact Or.inr ⟨h1, h2, h3, by simpa using h4⟩
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr ⟨rfl, rfl, rfl, ⟨l, by simp⟩⟩
        · rcases weave_mem id σ ps l (pre ++ [e]) kss s h with ⟨ks, hk, hs⟩ | ⟨h1, h2, h3, h4⟩
          · exact Or.inl ⟨ks, hk, hs⟩
          · exact Or.inr ⟨h1, h2, h3, by simpa using h4⟩

theorem weave_mem_atoms (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (ys : List Atom) (pre : List Ev) (kss : List (List Step)) (s : Step),
      s ∈ weave id σ ps (ys.map .atom) pre kss →
      s.id = id ∧ s.σ = σ ∧ s.params = ps ∧ s.pre ++ [s.ev] <+: pre ++ ys.map .atom
  | [], _, _, s, h => by simp [weave] at h
  | y :: ys, pre, kss, s, h => by
      simp only [List.map_cons, weave, Ev.call?] at h
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨rfl, rfl, rfl, ⟨ys.map .atom, by simp⟩⟩
      · obtain ⟨h1, h2, h3, h4⟩ := weave_mem_atoms id σ ps ys (pre ++ [.atom y]) kss s h
        exact ⟨h1, h2, h3, by simpa using h4⟩

theorem calls_atoms (ys : List Atom) : calls (ys.map .atom) = [] := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [calls, Ev.call?]

namespace IW

variable {X : IW}

theorem stepsOf_append_atoms (l : List Ev) (ys : List Atom) :
    X.stepsOf (l ++ ys.map .atom) =
      X.stepsOf l ++ weave X.id X.σ X.tf.core.params (ys.map .atom) l (X.kss.drop (calls l).length) := by
  simp only [stepsOf, weave_append, List.nil_append]

/-- An instance's own step of its events. -/
theorem Ok.own_step (hX : X.Ok) {l : List Ev} {s : Step} (hs : s ∈ X.stepsOf l) (hid : s.id = X.id) :
    s.σ = X.σ ∧ s.params = X.tf.core.params ∧ s.pre ++ [s.ev] <+: l := by
  rcases weave_mem _ _ _ l [] _ s hs with ⟨ks, hk, hs'⟩ | ⟨-, h2, h3, h4⟩
  · exact absurd hid (hX.kidIds ks hk s hs')
  · exact ⟨h2, h3, by simpa using h4⟩

theorem doneEv_prefix (en : List Ev) (st : MSt) : doneEv en st <+: en := by
  unfold doneEv
  split
  · exact List.prefix_refl _
  · exact List.dropLast_prefix _
  · exact List.prefix_refl _

theorem vcell_eq (locs : VMap Loc) (v : V) : vcell locs v = cellP locs v := rfl

theorem Ok.mem_reads_uses (_hX : X.Ok) {e : Ev} (he : e ∈ X.es) {v : V} (hv : v ∈ e.uses) : v ∈ X.reads := by
  simp only [reads, readsP, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, hv⟩)))

theorem names_sub_uses : ∀ (e : Ev) (v : V), v ∈ e.names → v ∈ e.uses
  | .atom (.frameAddr p run), v, h => by
      simp only [Ev.names, atomNames, List.mem_singleton] at h
      subst h; simp [Ev.uses, atomUses]
  | .atom (.hint h), v, hv => by
      cases h <;> simp_all [Ev.names, Ev.uses, atomNames, atomUses, hintUses]
  | .atom (.const ..), _, h | .atom (.add ..), _, h | .atom (.mul ..), _, h | .atom (.copy ..), _, h
  | .atom (.load ..), _, h | .atom (.assertEq ..), _, h | .atom (.assertNe ..), _, h
  | .atom (.rangeCheck ..), _, h | .atom (.assertInK ..), _, h | .atom (.keccak ..), _, h
  | .atom (.touch ..), _, h => h
  | .inK _, _, h | .call .., _, h | .skip .., _, h => h

/-- A value the path names held in a cell is in a frame cell. -/
theorem Ok.cell_lt (hX : X.Ok) {e : Ev} (he : e ∈ X.es) {v : V} (hv : v ∈ e.names) {c : ℕ}
    (hc : vcell X.pf.locs v = some c) : c < X.frame :=
  (hX.cell v (hX.mem_reads_uses he (names_sub_uses e v hv)) c hc).1

/-- A `HeapBuf` atom of the path, by its place among them. -/
theorem bufHints_at {pre : List Ev} {h : Core.Hint} {es : List Ev} (hb : isHeapBufB h = true)
    (hp : pre ++ [Ev.atom (Atom.hint h)] <+: es) : (bufHints es)[(bufHints pre).length]? = some h := by
  obtain ⟨t, rfl⟩ := hp
  simp [bufHints, List.filterMap_append, hb]

/-! ## The invariant carried -/

/-- **The walk's invariant carries over** to more events entered `en ++ as`, the events done
growing by the atoms `ys`, more `HeapBuf` hints fired (`nb'`), a grown track `a'`: given the
check's state on `a'`, the new bookkeeping, the names of the new events done and of the `HeapBuf`s
fired on `a'`, and the writes of the new steps done on `a'`. -/
theorem WInv.extend (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {as ys : List Atom} {nb' nxt' : ℕ} {st' : MSt} {a' : Track}
    (hpfx : en ++ as.map .atom <+: X.es)
    (hd : doneEv (en ++ as.map .atom) st' = doneEv en st ++ ys.map .atom)
    (hg : LeanVM.Compiler.Grows a a') (hm : MInv X.M X.fp st' a')
    (hnx : a'.next = nxt')
    (hcur : ∀ s, a'.cur s = ((X.pops ++ X.popsOf (en ++ as.map .atom)).filter (·.1 == s)).length)
    (hbufs : (bufHints (en ++ as.map .atom)).length + st'.bq.length = nb' + st'.cq.length)
    (hq : st'.hq = [])
    (hlast : ∀ c, st'.cur = some c → (en ++ as.map Ev.atom).getLast? = some (Ev.atom c))
    (hn : ∀ y ∈ ys, isBufEv (Ev.atom y) = false → ∀ v ∈ atomNames y, ∀ c,
      vcell X.pf.locs v = some c → a'.W (X.fp + c))
    (hnb' : ∀ k, nb ≤ k → k < nb' → ∀ h, (bufHints X.es)[k]? = some h → ∀ c,
      vcell X.pf.locs (bufDst h) = some c → a'.W (X.fp + c))
    (hw : ∀ s ∈ weave X.id X.σ X.tf.core.params (ys.map .atom) (doneEv en st)
        (X.kss.drop (calls (doneEv en st)).length), X.keep nb' s = true →
      ∀ x, s.Writes x → ∀ b, x = addressOfIndex b → b < X.U → a'.W b) :
    X.WInv (en ++ as.map .atom) nb' nxt' st' a' := by
  -- names
  have hnames : ∀ v c, X.Named (en ++ as.map .atom) st' nb' v → vcell X.pf.locs v = some c →
      a'.W (X.fp + c) := by
    intro v c hv hc
    rcases hv with hv | ⟨e, he, hbe, hv⟩ | ⟨k, hk, h, hh, rfl⟩
    · exact hg _ (hI.names v c (Or.inl hv) hc)
    · rw [hd, List.mem_append] at he
      rcases he with he | he
      · exact hg _ (hI.names v c (Or.inr (Or.inl ⟨e, he, hbe, hv⟩)) hc)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
        exact hn y hy hbe v hv c hc
    · by_cases hkn : k < nb
      · exact hg _ (hI.names _ c (Or.inr (Or.inr ⟨k, hkn, h, hh, rfl⟩)) hc)
      · exact hnb' k (by omega) hk h hh c hc
  -- the steps done
  have hds : X.dsteps (en ++ as.map .atom) st' nb' =
      (X.stepsOf (doneEv en st)).filter (X.keep nb') ++
        (weave X.id X.σ X.tf.core.params (ys.map .atom) (doneEv en st)
          (X.kss.drop (calls (doneEv en st)).length)).filter (X.keep nb') := by
    rw [dsteps, hd, stepsOf_append_atoms, List.filter_append]
  have hnew : ∀ s ∈ weave X.id X.σ X.tf.core.params (ys.map .atom) (doneEv en st)
      (X.kss.drop (calls (doneEv en st)).length), s.id = X.id ∧ s.σ = X.σ ∧
        s.params = X.tf.core.params ∧ s.pre ++ [s.ev] <+: doneEv en st ++ ys.map .atom :=
    fun s hs => weave_mem_atoms _ _ _ ys _ _ s hs
  have hdpfx : doneEv en st ++ ys.map .atom <+: X.es := by
    rw [← hd]; exact (doneEv_prefix _ _).trans hpfx
  -- an old step kept by `nb'` is old kept by `nb`, or a `HeapBuf` atom, which writes nothing
  have hold : ∀ s ∈ (X.stepsOf (doneEv en st)).filter (X.keep nb'),
      s ∈ X.dsteps en st nb ∨ ∃ h, s.ev = .atom (.hint h) ∧ isHeapBufB h = true := by
    intro s hs
    rw [List.mem_filter] at hs
    by_cases hk : X.keep nb s = true
    · exact Or.inl (List.mem_filter.mpr ⟨hs.1, hk⟩)
    · right
      simp only [keep, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne,
        ne_eq, not_or, Bool.not_eq_true] at hk
      obtain ⟨-, hk⟩ := hk
      split at hk
      · next h e => exact ⟨h, e, by revert hk; cases isHeapBufB h <;> simp⟩
      · cases hk
  -- a step of another instance named in the new list is named in the old one
  have hNamed : ∀ id' ps v, id' ≠ X.id →
      NamedIn (X.pre ++ X.dsteps (en ++ as.map .atom) st' nb') id' ps v →
      NamedIn (X.pre ++ X.dsteps en st nb) id' ps v := by
    intro id' ps v hid hv
    rcases hv with hv | ⟨s, hs, hsid, hv⟩
    · exact Or.inl hv
    · refine Or.inr ⟨s, ?_, hsid, hv⟩
      rw [List.mem_append] at hs ⊢
      rcases hs with hs | hs
      · exact Or.inl hs
      · rw [hds, List.mem_append] at hs
        rcases hs with hs | hs
        · rcases hold s hs with hs | ⟨h, he, hb⟩
          · exact Or.inr hs
          · -- a `HeapBuf` atom of this instance: not of `id'`
            have hs' := (List.mem_filter.mp hs).2
            simp only [keep, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
              beq_eq_false_iff_ne, ne_eq] at hs'
            rw [hsid] at hs'
            exact Or.inr (List.mem_filter.mpr ⟨(List.mem_filter.mp hs).1, by simp [keep, hsid, hid]⟩)
        · exact absurd ((hnew s (List.mem_filter.mp hs).1).1 ▸ hsid).symm hid
  refine ⟨hm, hnames, ?_, hnx, hcur, hbufs, hq, fun s hs => hg _ (hI.tables s hs),
    hpfx, hlast⟩
  intro x b hx hxb hb
  rcases hx with hx | hx | ⟨s, hs, hw'⟩ | ⟨s, hs, p, run, k, hev, hk, hN, hxc⟩
  · exact hg _ (hI.written x b (Or.inl hx) hxb hb)
  · exact hg _ (hI.written x b (Or.inr (Or.inl hx)) hxb hb)
  · rw [List.mem_append] at hs
    rcases hs with hs | hs
    · exact hg _ (hI.written x b (Or.inr (Or.inr (Or.inl ⟨s, List.mem_append_left _ hs, hw'⟩))) hxb hb)
    · rw [hds, List.mem_append] at hs
      rcases hs with hs | hs
      · rcases hold s hs with hs | ⟨h, he, hbuf⟩
        · exact hg _ (hI.written x b (Or.inr (Or.inr (Or.inl ⟨s, List.mem_append_right _ hs, hw'⟩)))
            hxb hb)
        · simp only [Step.Writes, he] at hw'
          obtain ⟨p, off, len, hd', -⟩ := hw'
          cases h <;> simp_all [Hint.heapDest, isHeapBufB]
      · exact hw s (List.mem_filter.mp hs).1 (List.mem_filter.mp hs).2 x hw' b hxb hb
  · by_cases hid : s.id = X.id
    · -- this instance's `frameAddr`: its run's cell is named, so written
      have hs' : s ∈ X.dsteps (en ++ as.map .atom) st' nb' := by
        rw [List.mem_append] at hs
        rcases hs with hs | hs
        · exact absurd (hid ▸ List.prefix_refl _) (hX.preId s hs)
        · exact hs
      have hsteps : s ∈ X.stepsOf (doneEv (en ++ as.map .atom) st') := (List.mem_filter.mp hs').1
      obtain ⟨hσ, hps, hpre⟩ := hX.own_step hsteps hid
      have hes : s.ev ∈ X.es := by
        have := (hpre.trans (doneEv_prefix _ _)).trans hpfx
        exact this.subset (by simp)
      rw [hev] at hes
      obtain ⟨c, hc, hcell⟩ := hX.faddr p run hes k hk
      have hlt : c < X.frame :=
        (hX.cell run[k] (hX.mem_reads_uses hes (by simp [Ev.uses, atomUses])) c hc).1
      have hfp : X.fp + c < maxCells := lt_of_le_of_lt (Nat.add_le_add_left hlt.le _) hX.nextFrame
      have hU := hX.U28
      have eb : b = X.fp + c := by
        have e1 : addressOfIndex b = addressOfIndex (X.fp + c) := by
          rw [← hxb, hxc, hσ, hcell]
        exact gpow_inj (by unfold maxCells at hU; omega) (by unfold maxCells at hfp; omega) e1
      subst eb
      refine hnames _ c ?_ hc
      rcases hN with hN | ⟨s2, hs2, hs2id, hv⟩
      · exact Or.inl (hps ▸ hN)
      · have hs2' : s2 ∈ X.dsteps (en ++ as.map .atom) st' nb' := by
          rw [List.mem_append] at hs2
          rcases hs2 with hs2 | hs2
          · exact absurd ((hs2id.trans hid) ▸ List.prefix_refl _) (hX.preId s2 hs2)
          · exact hs2
        obtain ⟨hs2m, hkeep⟩ := List.mem_filter.mp hs2'
        obtain ⟨-, -, hpre2⟩ := hX.own_step hs2m (hs2id.trans hid)
        have he2 : s2.ev ∈ doneEv (en ++ as.map .atom) st' := hpre2.subset (by simp)
        cases hb2 : isBufEv s2.ev
        · exact Or.inr (Or.inl ⟨s2.ev, he2, hb2, hv⟩)
        · right; right
          obtain ⟨h, he⟩ : ∃ h, s2.ev = .atom (.hint h) ∧ isHeapBufB h = true := by
            unfold isBufEv at hb2
            split at hb2
            · next h e => exact ⟨h, e, hb2⟩
            · cases hb2
          simp only [keep, hs2id.trans hid, beq_self_eq_true, Bool.not_true, Bool.false_or, he.1,
            he.2, decide_eq_true_eq] at hkeep
          refine ⟨(bufHints s2.pre).length, hkeep, h, bufHints_at he.2 ?_, ?_⟩
          · rw [← he.1]; exact (hpre2.trans (doneEv_prefix _ _)).trans hpfx
          · rw [he.1] at hv
            have hb := he.2
            cases h <;> simp_all [isHeapBufB, Ev.names, atomNames, atomUses, hintUses, bufDst]
    · have hN' := hNamed _ _ _ hid hN
      have hs' : s ∈ X.pre ++ X.dsteps en st nb := by
        rw [List.mem_append] at hs ⊢
        rcases hs with hs | hs
        · exact Or.inl hs
        · rw [hds, List.mem_append] at hs
          rcases hs with hs | hs
          · rcases hold s hs with hs | ⟨h, he, -⟩
            · exact Or.inr hs
            · rw [hev] at he; cases he
          · exact absurd (hnew s (List.mem_filter.mp hs).1).1 hid
      exact hg _ (hI.written x b (Or.inr (Or.inr (Or.inr ⟨s, hs', p, run, k, hev, hk, hN', hxc⟩)))
        hxb hb)

end IW

end
end LeanVM.Compiler.Complete
