/-
  LeanVM.Compiler.Complete.ExecOp

  The events done after the check passes atoms, their names and writes on the track: what
  `WInv.extend` asks of a pass, for one plain instruction (`op_tracked`) and a control
  statement's head (`head_tracked`).
-/

module

public import LeanVM.Compiler.Complete.ExecInv

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

/-! ## The events done after a pass -/

/-- The walk is at an atom whose instructions may not have run: not a hint. -/
def pend (st : MSt) : Bool :=
  match st.cur with
  | some (.hint _) => false
  | some _ => true
  | none => false

theorem doneEv_eq (l : List Ev) (st : MSt) : doneEv l st = if pend st then l.dropLast else l := by
  unfold doneEv pend
  cases h : st.cur with
  | none => rfl
  | some x => cases x <;> rfl

theorem pend_true {st : MSt} (h : pend st = true) : ∃ x, st.cur = some x ∧ ∀ g, x ≠ .hint g := by
  unfold pend at h
  split at h
  · cases h
  · next x hx hc => exact ⟨x, hc, fun g e => hx g e⟩
  · cases h

theorem pend_false {st : MSt} (h : pend st = false) {x : Atom} (hx : st.cur = some x) :
    ∃ g, x = .hint g := by
  unfold pend at h
  rw [hx] at h
  cases x <;> first | exact ⟨_, rfl⟩ | cases h

theorem pend_of {st : MSt} {x : Atom} (hx : st.cur = some x) (hn : ∀ g, x ≠ .hint g) :
    pend st = true := by
  unfold pend; rw [hx]
  cases x <;> first | rfl | exact absurd rfl (hn _)

theorem pend_eq_false_hint {st : MSt} {g : Core.Hint} (h : st.cur = some (.hint g)) :
    pend st = false := by unfold pend; rw [h]

theorem pend_none {st : MSt} (h : st.cur = none) : pend st = false := by unfold pend; rw [h]

theorem eq_dropLast_append {α : Type} {x : α} : ∀ {l : List α}, l.getLast? = some x →
    l = l.dropLast ++ [x]
  | [], h => by simp at h
  | [a], h => by simp at h; simp [h]
  | a :: b :: t, h => by
      rw [List.getLast?_cons_cons] at h
      rw [List.dropLast_cons_cons, List.cons_append, ← eq_dropLast_append h]

theorem map_dropLast_append {E : List Ev} {L : List Atom} (hL : L ≠ []) :
    (E ++ L.map Ev.atom).dropLast = E ++ L.dropLast.map Ev.atom := by
  rw [List.dropLast_append_of_ne_nil (by simpa using hL), List.map_dropLast]

/-- **The events done after a pass**: those before, then the atoms `ys` the pass finished, or
hints it passed. -/
theorem pass_done {cx : MCx} {en : List Ev} {st st1 : MSt} {as : List Atom} {fl : Bool}
    (hp : Pass cx st st1 as fl) (hl : ∀ c, st.cur = some c → en.getLast? = some (Ev.atom c)) :
    ∃ ys : List Atom, doneEv (en ++ as.map Ev.atom) st1 = doneEv en st ++ ys.map Ev.atom ∧
      (∀ y ∈ ys, y ∈ (if fl then st.cur.toList ++ as else (st.cur.toList ++ as).dropLast) ∨
        ∃ g, y = .hint g ∧ y ∈ as) ∧ (∀ y ∈ ys, ∀ g, y = .hint g → y ∈ as) := by
  have hc1 : st1.cur = if fl then none else (st.cur.toList ++ as).getLast? := by rw [hp.eq]
  obtain ⟨E, hE⟩ : ∃ E, en = E ++ st.cur.toList.map Ev.atom := by
    cases hc : st.cur with
    | none => exact ⟨en, by simp⟩
    | some c =>
        exact ⟨en.dropLast, by simpa using eq_dropLast_append (hl c hc)⟩
  have hen : en ++ as.map Ev.atom = E ++ (st.cur.toList ++ as).map Ev.atom := by
    rw [hE]; simp
  rw [doneEv_eq, doneEv_eq, hen, hE]
  cases hp1 : pend st1
  · -- the walk is at no atom or at a hint: every atom passed is done
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- an atom passed but not finished is the walk's, a hint
    have hlast : ∀ y, y ∈ st.cur.toList ++ as → y ∈ (if fl then st.cur.toList ++ as else
        (st.cur.toList ++ as).dropLast) ∨ ∃ g, y = .hint g := by
      intro y hy
      cases fl
      · rcases mem_dropLast_or hy with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (pend_false hp1 (by rw [hc1]; simpa using h))
      · exact Or.inl (by simpa using hy)
    cases hc : st.cur with
    | none =>
        rw [pend_none hc]
        refine ⟨as, by simp, fun y hy => ?_, fun y hy _ _ => hy⟩
        rcases hlast y (by simpa [hc] using hy) with h | ⟨g, rfl⟩
        · exact Or.inl (by simpa [hc] using h)
        · exact Or.inr ⟨g, rfl, hy⟩
    | some c =>
        by_cases hch : ∃ g, c = .hint g
        · obtain ⟨g, rfl⟩ := hch
          rw [pend_eq_false_hint hc]
          refine ⟨as, by simp, fun y hy => ?_, fun y hy _ _ => hy⟩
          rcases hlast y (by simp [hc, hy]) with h | ⟨g', rfl⟩
          · exact Or.inl (by simpa [hc] using h)
          · exact Or.inr ⟨g', rfl, hy⟩
        · rw [pend_of hc (fun g e => hch ⟨g, e⟩)]
          refine ⟨c :: as, by simp, fun y hy => ?_, fun y hy g hg => ?_⟩
          rcases hlast y (by simpa [hc] using hy) with h | ⟨g', rfl⟩
          · exact Or.inl (by simpa [hc] using h)
          · refine Or.inr ⟨g', rfl, ?_⟩
            rcases List.mem_cons.mp hy with h | h
            · exact absurd ⟨g', h.symm⟩ hch
            · exact h
          · rcases List.mem_cons.mp hy with h | h
            · subst h; exact absurd ⟨g, hg⟩ hch
            · exact h
  · -- the walk is at an atom whose instructions may not have run: all but it are done
    simp only [↓reduceIte]
    obtain ⟨x, hx, hxn⟩ := pend_true hp1
    have hfl : fl = false := by cases fl <;> simp_all
    subst hfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
    have hL : st.cur.toList ++ as ≠ [] := by
      intro h; rw [h] at hc1; simp_all
    rw [map_dropLast_append hL]
    cases hc : st.cur with
    | none =>
        rw [pend_none hc]
        refine ⟨(st.cur.toList ++ as).dropLast, by simp [hc], fun y hy => Or.inl (by simpa [hc] using hy),
          fun y hy _ _ => List.dropLast_subset _ (by simpa [hc] using hy)⟩
    | some c =>
        by_cases hch : ∃ g, c = .hint g
        · obtain ⟨g, rfl⟩ := hch
          rw [pend_eq_false_hint hc]
          have has : as ≠ [] := by
            intro h; subst h; simp [hc] at hc1; rw [hc1] at hx
            cases hx; exact hxn g rfl
          refine ⟨as.dropLast, ?_, fun y hy => Or.inl ?_, fun y hy _ _ => List.dropLast_subset _ hy⟩
          · simp [List.dropLast_cons_of_ne_nil has]
          · simp only [Option.toList_some, List.singleton_append,
              List.dropLast_cons_of_ne_nil has]
            exact List.mem_cons_of_mem _ hy
        · rw [pend_of hc (fun g e => hch ⟨g, e⟩)]
          refine ⟨(st.cur.toList ++ as).dropLast, ?_, fun y hy => Or.inl (by simpa [hc] using hy),
            fun y hy g hg => ?_⟩
          · simp [hc]
          · have hy' : y ∈ c :: as := List.dropLast_subset _ (by simpa [hc] using hy)
            rcases List.mem_cons.mp hy' with h | h
            · subst h; exact absurd ⟨g, hg⟩ hch
            · exact h

/-! ## Atoms' pops, `HeapBuf`s, names and stores -/

theorem splice_append (rd : Reader) (σ : Val) :
    ∀ (l1 l2 : List Ev) (ks : List (List Pop)),
      splice rd σ (l1 ++ l2) ks = splice rd σ l1 ks ++ splice rd σ l2 (ks.drop (calls l1).length)
  | [], l2, ks => by simp [splice, calls]
  | .atom a :: l1, l2, ks => by
      simp [splice, splice_append rd σ l1 l2 ks, calls, Ev.call?, List.filterMap_cons]
  | .inK c :: l1, l2, ks => by
      simp [splice, splice_append rd σ l1 l2 ks, calls, Ev.call?, List.filterMap_cons]
  | .call f args rets :: l1, l2, ks => by
      simp [splice, splice_append rd σ l1 l2 ks.tail, calls, Ev.call?, List.drop_tail]
  | .skip f args :: l1, l2, ks => by
      simp [splice, splice_append rd σ l1 l2 ks.tail, calls, Ev.call?, List.drop_tail]

theorem splice_atoms (rd : Reader) (σ : Val) (ks : List (List Pop)) :
    ∀ as : List Atom, splice rd σ (as.map Ev.atom) ks = as.flatMap (Atom.pops rd σ)
  | [] => by simp [splice]
  | a :: as => by simp [splice, splice_atoms rd σ ks as]

theorem bufHints_atoms : ∀ as : List Atom, bufHints (as.map Ev.atom) = as.flatMap cOf
  | [] => rfl
  | a :: as => by
      have ih := bufHints_atoms as
      simp only [bufHints] at ih ⊢
      simp only [List.map_cons, List.filterMap_cons, List.flatMap_cons, ih]
      cases a with
      | hint h => cases hb : isHeapBufB h <;> simp [cOf, hb]
      | _ => simp [cOf]

variable {X : IW}

theorem popsOf_atoms (l : List Ev) (as : List Atom) :
    X.popsOf (l ++ as.map Ev.atom) = X.popsOf l ++ as.flatMap (Atom.pops X.rd X.σ) := by
  rw [popsOf, splice_append, splice_atoms]; rfl

/-- What finishing an atom but a hint checked: its values' cells written. -/
theorem FinOk.names {cx : MCx} {st : MSt} {y : Atom} (h : FinOk cx st y) (hy : ∀ g, y ≠ .hint g) :
    ∀ v ∈ atomNames y, ∀ c, vcell cx.locs v = some c → st.has c = true := by
  have hn : namesIn cx st (atomNames y) = true := by
    cases y with
    | hint g => exact absurd rfl (hy g)
    | load d p off => exact h.1
    | _ => exact h
  intro v hv c hc
  simp only [namesIn, List.all_eq_true] at hn
  have := hn v hv
  rw [hc] at this
  exact this

/-- The address a load names, through the cell the check reads its pointer from. -/
theorem Ok.cellAt_eq (hX : X.Ok) {d p : V} {off n o2 : ℕ} (he : Ev.atom (.load d p off) ∈ X.es)
    (hl : (X.pf.locs[p]? = some (.cell n) ∧ o2 = off) ∨
      ∃ ex, X.pf.locs[p]? = some (.shifted n ex) ∧ o2 = ex + off) :
    Memory.cellAt X.σ p off = (X.M (X.fp + n)).limb 0 * addressOfIndex o2 := by
  have hp : p ∈ X.reads := hX.mem_reads_uses he (by simp [Ev.uses, atomUses])
  unfold Memory.cellAt
  rcases hl with ⟨hc, rfl⟩ | ⟨ex, hc, rfl⟩
  · have hcp : cellP X.pf.locs p = some n := by simp [cellP, hc]
    rw [(hX.cell p hp n hcp).2]
  · obtain ⟨-, hσ, b', hb', -⟩ := hX.shifted _ p he rfl n ex hc
    rw [hσ, LeanVM.Compiler.limb_mul_ofK (by rw [hb']; exact isInK_ofK _), mul_assoc, addressOfIndex,
      addressOfIndex, addressOfIndex, ← pow_add]

theorem slotOf_cases {cx : MCx} {p : V} {off : ℕ} {x : ℕ × ℕ} (h : slotOf cx p off = some x) :
    (cx.locs[p]? = some (.cell x.1) ∧ x.2 = off) ∨
      ∃ ex, cx.locs[p]? = some (.shifted x.1 ex) ∧ x.2 = ex + off := by
  unfold slotOf at h
  split at h
  · next n hn => cases h; exact Or.inl ⟨hn, rfl⟩
  · next n ex hn => cases h; exact Or.inr ⟨ex, hn, rfl⟩
  · cases h

/-- **A store done is on the track**: the slot finishing it checked written. -/
theorem Ok.store_track (hX : X.Ok) {st : MSt} {a : Track} (hm : MInv X.M X.fp st a) {d p : V}
    {off : ℕ} (he : Ev.atom (.load d p off) ∈ X.es) (hf : FinOk X.cx st (.load d p off)) {b : ℕ}
    (hb : Memory.cellAt X.σ p off = addressOfIndex b) (hbU : b < X.U) : a.W b := by
  obtain ⟨-, hs⟩ := hf
  rw [Option.any_eq_true] at hs
  obtain ⟨x, hx, hh⟩ := hs
  have e := hX.cellAt_eq he (slotOf_cases hx)
  exact hm.H x.1 x.2 hh b (by rw [← e, hb]) (lt_of_lt_of_le hbU hX.U28)

theorem weave_atoms_ev (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (ys : List Atom) (pre : List Ev) (kss : List (List Step)) (s : Step),
      s ∈ weave id σ ps (ys.map .atom) pre kss → ∃ y ∈ ys, s.ev = .atom y
  | [], _, _, s, h => by simp [weave] at h
  | y :: ys, pre, kss, s, h => by
      simp only [List.map_cons, weave, Ev.call?] at h
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨y, List.mem_cons_self, rfl⟩
      · obtain ⟨y', hy', he⟩ := weave_atoms_ev id σ ps ys (pre ++ [.atom y]) kss s h
        exact ⟨y', List.mem_cons_of_mem _ hy', he⟩

/-- What a step writes: a store's cell, or a heap hint's run. -/
theorem Step.writes_cases {s : Step} {x : K} (h : s.Writes x) :
    (∃ d p off, s.ev = .atom (.load d p off) ∧ x = Memory.cellAt s.σ p off) ∨
      ∃ hh p off len, s.ev = .atom (.hint hh) ∧ Hint.heapDest hh = some (p, off, len) ∧
        ∃ k < len, x = Memory.cellAt s.σ p (off + k) := by
  unfold Step.Writes at h
  split at h
  · next d p off he => exact Or.inl ⟨d, p, off, he, h.2⟩
  · next hh he =>
      obtain ⟨p, off, len, hd, k, hk, hx⟩ := h
      exact Or.inr ⟨hh, p, off, len, he, hd, k, hk, hx⟩
  · exact h.elim

theorem pops_noq (rd : Reader) (σ : Val) {a : Atom} (h : qOf a = []) : Atom.pops rd σ a = [] := by
  cases a with
  | hint g =>
      cases g <;> simp_all [qOf, isHeapBufB, Atom.pops, Hint.pops]
  | _ => rfl

theorem heapBuf_of_noq {g : Core.Hint} (h : qOf (.hint g) = []) : isHeapBufB g = true := by
  simp only [qOf] at h
  split at h
  · assumption
  · cases h

theorem heapDest_buf {g : Core.Hint} (h : isHeapBufB g = true) : Hint.heapDest g = none := by
  cases g <;> simp_all [isHeapBufB, Hint.heapDest]

theorem _root_.LeanVM.Compiler.MInv.congr {M : ℕ → E} {fp : ℕ} {st st' : MSt} {a : Track} (h : MInv M fp st a)
    (hS : st'.S = st.S) (hH : st'.H = st.H) (ho : st'.ones = st.ones) (hs : st'.sets = st.sets) :
    MInv M fp st' a :=
  ⟨fun c hc => h.S c (by simpa [MSt.has, hS] using hc),
    fun o k hk => h.H o k (by simpa [MSt.hasH, hH] using hk),
    fun c hc => h.ones c (by simpa [ho] using hc),
    fun c l hl => by
      have := h.sets c l (by rwa [hs] at hl)
      exact ⟨by simpa [MSt.has, hS] using this.1, this.2⟩⟩

theorem getLast_cur {en : List Ev} {c0 : Option Atom} {as : List Atom} {c : Atom}
    (hl : ∀ c, c0 = some c → en.getLast? = some (Ev.atom c))
    (h : (c0.toList ++ as).getLast? = some c) : (en ++ as.map Ev.atom).getLast? = some (Ev.atom c) := by
  cases as using List.reverseRecOn with
  | nil =>
      simp only [List.append_nil, List.map_nil] at h ⊢
      cases c0 with
      | none => simp at h
      | some c' => simp at h; subst h; exact hl _ rfl
  | append_singleton as y _ =>
      rw [← List.append_assoc, List.getLast?_concat] at h
      cases h
      simp [List.map_append, ← List.append_assoc]

/-- **Passing atoms but core hints** keeps the walk's invariant on the same track. -/
theorem Ok.winv_pass (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st st1 : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {as : List Atom} {fl : Bool} (hp : Pass X.cx st st1 as fl)
    (hq : as.flatMap qOf = []) (hpfx : en ++ as.map Ev.atom <+: X.es) :
    X.WInv (en ++ as.map Ev.atom) nb nxt st1 a := by
  obtain ⟨ys, hd, hys1, hys2⟩ := pass_done hp hI.last
  have hqa : ∀ y ∈ as, qOf y = [] := fun y hy => List.flatMap_eq_nil_iff.mp hq y hy
  have hes : ∀ y ∈ ys, Ev.atom y ∈ X.es := fun y hy =>
    ((((doneEv_prefix _ st1).trans hpfx)).subset (by rw [hd]; simp [hy]))
  refine hI.extend hX hpfx hd (fun _ h => h) (hI.minv.congr hp.S hp.H hp.ones hp.sets) hI.next ?_ ?_ ?_ ?_
    ?_ (fun k h1 h2 => absurd h2 (by omega)) ?_
  · intro s
    rw [hI.cur s, popsOf_atoms, List.flatMap_eq_nil_iff.mpr fun y hy => pops_noq _ _ (hqa y hy)]
    simp
  · rw [bufHints, List.filterMap_append, ← bufHints, ← bufHints, bufHints_atoms, hp.bq, hp.cq]
    simp only [List.length_append]
    have := hI.bufs
    omega
  · rw [hp.hq, hq, hI.hq]; rfl
  · intro c hc
    rw [hp.eq] at hc
    cases fl
    · exact getLast_cur hI.last hc
    · simp at hc
  · intro y hy hb v hv c hc
    by_cases hh : ∃ g, y = .hint g
    · obtain ⟨g, rfl⟩ := hh
      have := heapBuf_of_noq (hqa _ (hys2 _ hy g rfl))
      simp [isBufEv, this] at hb
    · rcases hys1 y hy with hf | ⟨g, rfl, -⟩
      · exact hI.minv.S c (FinOk.names (hp.done y hf) (fun g e => hh ⟨g, e⟩) v hv c hc)
      · exact absurd ⟨g, rfl⟩ hh
  · intro s hs _ x hw b hxb hb
    obtain ⟨y, hy, hev⟩ := weave_atoms_ev _ _ _ ys _ _ s hs
    have hσ := (weave_mem_atoms _ _ _ ys _ _ s hs).2.1
    rcases Step.writes_cases hw with ⟨d, p, off, he, hx⟩ | ⟨g, p, off, len, he, hd', -⟩
    · rw [hev] at he; cases he
      rcases hys1 _ hy with hf | ⟨g, hg, -⟩
      · exact hX.store_track hI.minv (hes _ hy) (hp.done _ hf) (by rw [← hσ, ← hx, hxb]) hb
      · cases hg
    · rw [hev] at he; cases he
      rw [heapDest_buf (heapBuf_of_noq (hqa _ (hys2 _ hy g rfl)))] at hd'
      cases hd'

end IW

end
end LeanVM.Compiler.Complete
