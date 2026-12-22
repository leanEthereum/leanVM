/-
  LeanVM.Compiler.Complete.ExecBufs

  The `HeapBuf` hints a placed function's path fires pair, first with first, with the path's core
  `HeapBuf` atoms, and none fires once a callee's frame is reserved: what the modedness check gives
  of the future of a walk, before any track.
-/

module

public import LeanVM.Compiler.Complete.ExecWalk
public import LeanVM.Compiler.Complete.PathOps

/-!
# The path's `HeapBuf` hints

The modedness check pairs the `HeapBuf` hints fired with the core `HeapBuf` atoms passed only when
both are there (`pairQ`), so a hint that comes before its atom is paired later on. A tracked walk
needs the pairing when the hint fires. `pbL` lists the `HeapBuf` hints `σ`'s path through a placed
block fires, in order; `bufs_pair`: on a block the check accepts, the hints fired and the atoms
passed pair up beyond the queues (`BQ`, for any continuation), or, on a path that returns, pair up
exactly (`CQ`); after a callee frame's reservation (`MSt.res`) no `HeapBuf` hint fires.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The path's hints -/

section Path

variable (cx : MCx) (σ : Val)

/-- The `HeapBuf` hints at instruction `pos`. -/
abbrev bufsAt (pos : ℕ) : List RHint := IW.bufsOf (hintsAt cx pos)

open Classical in
mutual
/-- **The `HeapBuf` hints `σ`'s path fires through the placed statement `s`**, the first
instruction at `pos`, the core block from it on being `cs`. -/
noncomputable def pbS : PStmt → List Stmt → ℕ → List RHint
  | .op _ _, _, pos => bufsAt cx pos
  | .ite _ _ _ _ zero hasElse _ _ nonzero, cs, pos =>
      match ctrlSplit cs with
      | some (.ite cv z n, _) =>
          if σ cv = 0 then bufsAt cx pos ++ pbL zero z (pos + 2)
          else if hasElse then bufsAt cx pos ++ pbL nonzero n (elseAt pos zero true)
          else bufsAt cx pos
      | _ => []
  | .chain _ _ _ _ _ _ _ stages, cs, pos =>
      match ctrlSplit cs with
      | some (s, rest) => bufsAt cx pos ++ pbStages stages ((s :: rest).take stages.length) (pos + 3)
      | none => []
  | .call _ _, _, pos => bufsAt cx pos ++ bufsAt cx (pos + 1)
  | .loopNext .., _, pos => bufsAt cx pos
  | .dispatch .., _, pos => bufsAt cx pos
  | .ret _ _, _, pos => bufsAt cx pos
  | .halt _ _ _, _, pos => bufsAt cx pos

/-- Through a placed block, up to the path's return. -/
noncomputable def pbL : List PStmt → List Stmt → ℕ → List RHint
  | [], _, _ => []
  | s :: ss, cs, pos =>
      if (opsS σ s cs).2.2 then pbS s cs pos ++ pbL ss (opsS σ s cs).2.1 (pos + stmtSize s)
      else pbS s cs pos

/-- Through the stages of a chain, the core `match`es being `cms`. -/
noncomputable def pbStages : List (List (List PStmt)) → List Stmt → ℕ → List RHint
  | [], _, _ => []
  | st :: sts, cms, pos =>
      match cms with
      | .match_ xv arms :: cms' =>
          if (opsArms σ xv st arms 0).2 then
            pbArms xv st arms 0 pos ++ pbStages sts cms' (pos + armsSize st)
          else pbArms xv st arms 0 pos
      | _ => []

/-- Through the arm `σ` picks, from arm `j`. -/
noncomputable def pbArms (xv : V) : List (List PStmt) → List (List Stmt) → ℕ → ℕ → List RHint
  | [], _, _, _ => []
  | pa :: pas, arms, j, pos =>
      match arms with
      | a :: as => if σ xv = ofK (addressOfIndex j) then pbL pa a pos
          else pbArms xv pas as (j + 1) (pos + blockSize pa)
      | [] => []
end

end Path

/-! ## Pairing beyond the queues -/

deriving instance ReflBEq, LawfulBEq for BitsDest, RHint, LoopCount, LHint

section Pair

variable {locs : VMap Loc} {pk : V → ℕ → Bool}

/-- A `HeapBuf` hint placed as a core `HeapBuf` atom (`bufForB`, the function's folded sizes
`pk`). -/
abbrev PR (locs : VMap Loc) (pk : V → ℕ → Bool) (rh : RHint) (ch : Core.Hint) : Prop :=
  bufForB locs pk ch rh = true

/-- `pairQ` strips pairs off the fronts. -/
theorem pairQ_iff : ∀ (x : List RHint) (y : List Core.Hint) {b : List RHint} {c : List Core.Hint},
    pairQ locs pk x y = some (b, c) → ∀ KF KA,
      (List.Forall₂ (PR locs pk) (x ++ KF) (y ++ KA) ↔ List.Forall₂ (PR locs pk) (b ++ KF) (c ++ KA))
  | [], y, b, c, h, KF, KA => by
      have e : pairQ locs pk [] y = some ([], y) := by cases y <;> simp [pairQ]
      rw [e] at h
      cases h
      exact Iff.rfl
  | rh :: bq, [], b, c, h, KF, KA => by
      have e : pairQ locs pk (rh :: bq) [] = some (rh :: bq, []) := by simp [pairQ]
      rw [e] at h
      cases h
      exact Iff.rfl
  | rh :: bq, ch :: cq, b, c, h, KF, KA => by
      simp only [pairQ] at h
      split at h
      · next hr =>
        rw [List.cons_append, List.cons_append, List.forall₂_cons]
        exact ⟨fun hh => (pairQ_iff bq cq h KF KA).mp hh.2,
          fun hh => ⟨hr, (pairQ_iff bq cq h KF KA).mpr hh⟩⟩
      · cases h

/-- **The queues of `st` and `st'` pair up beyond `F` and `A`**: whatever the queues at `st'`
pair up with, the queues at `st` with `F`, `A` before it do; once a callee frame is reserved no
`HeapBuf` hint fires, and the reservation stays. -/
def BQ (locs : VMap Loc) (pk : V → ℕ → Bool) (st st' : MSt) (F : List RHint) (A : List Core.Hint) :
    Prop :=
  (∀ KF KA, List.Forall₂ (PR locs pk) (st'.bq ++ KF) (st'.cq ++ KA) →
    List.Forall₂ (PR locs pk) (st.bq ++ F ++ KF) (st.cq ++ A ++ KA)) ∧
  (st.res = true → F = [] ∧ st'.res = true)

/-- **The queues of `st` pair up exactly with `F` and `A`.** -/
def CQ (locs : VMap Loc) (pk : V → ℕ → Bool) (st : MSt) (F : List RHint) (A : List Core.Hint) :
    Prop :=
  List.Forall₂ (PR locs pk) (st.bq ++ F) (st.cq ++ A) ∧ (st.res = true → F = [])

/-- The same queues and reservation. -/
def QEq (st st' : MSt) : Prop := st'.bq = st.bq ∧ st'.cq = st.cq ∧ st'.res = st.res

theorem QEq.refl (st : MSt) : QEq st st := ⟨rfl, rfl, rfl⟩

theorem QEq.weak {st st' : MSt} (h : QEq st st') :
    st'.bq = st.bq ∧ st'.cq = st.cq ∧ (st.res = true → st'.res = true) :=
  ⟨h.1, h.2.1, fun r => by rw [h.2.2]; exact r⟩

theorem QEq.trans {s1 s2 s3 : MSt} (h : QEq s1 s2) (h' : QEq s2 s3) : QEq s1 s3 :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem BQ.of_qeq {st st' : MSt} (h : QEq st st') : BQ locs pk st st' [] [] := by
  refine ⟨fun KF KA hk => ?_, fun hr => ⟨rfl, h.2.2 ▸ hr⟩⟩
  rw [h.1, h.2.1] at hk
  simpa using hk

theorem BQ.trans {s1 s2 s3 : MSt} {F1 F2 : List RHint} {A1 A2 : List Core.Hint}
    (h : BQ locs pk s1 s2 F1 A1) (h' : BQ locs pk s2 s3 F2 A2) : BQ locs pk s1 s3 (F1 ++ F2) (A1 ++ A2) := by
  refine ⟨fun KF KA hk => ?_, fun hr => ?_⟩
  · have := h.1 (F2 ++ KF) (A2 ++ KA) (by simpa using h'.1 KF KA hk)
    simpa using this
  · obtain ⟨e1, r2⟩ := h.2 hr
    obtain ⟨e2, r3⟩ := h'.2 r2
    exact ⟨by simp [e1, e2], r3⟩

theorem BQ.close {s1 s2 : MSt} {F1 F2 : List RHint} {A1 A2 : List Core.Hint}
    (h : BQ locs pk s1 s2 F1 A1) (h' : CQ locs pk s2 F2 A2) : CQ locs pk s1 (F1 ++ F2) (A1 ++ A2) := by
  refine ⟨?_, fun hr => ?_⟩
  · have := h.1 F2 A2 h'.1
    simpa using this
  · obtain ⟨e1, r2⟩ := h.2 hr
    simp [e1, h'.2 r2]

theorem BQ.qeq_left {s0 s1 s2 : MSt} {F : List RHint} {A : List Core.Hint} (h0 : QEq s0 s1)
    (h : BQ locs pk s1 s2 F A) : BQ locs pk s0 s2 F A := by
  simpa using (BQ.of_qeq (locs := locs) (pk := pk) h0).trans h

theorem BQ.qeq_right {s0 s1 s2 : MSt} {F : List RHint} {A : List Core.Hint} (h : BQ locs pk s0 s1 F A)
    (h1 : QEq s1 s2) : BQ locs pk s0 s2 F A := by
  simpa using h.trans (BQ.of_qeq (locs := locs) (pk := pk) h1)

theorem CQ.qeq_left {s0 s1 : MSt} {F : List RHint} {A : List Core.Hint} (h0 : QEq s0 s1)
    (h : CQ locs pk s1 F A) : CQ locs pk s0 F A := by
  simpa using (BQ.of_qeq (locs := locs) (pk := pk) h0).close h

/-- Hints firing: the queues pair beyond the `HeapBuf` hints among them. -/
theorem BQ.of_pair {st st' : MSt} {F : List RHint} (h : pairQ locs pk (st.bq ++ F) st.cq = some (st'.bq, st'.cq))
    (hr : st.res = true → F = [] ∧ st'.res = true) : BQ locs pk st st' F [] := by
  refine ⟨fun KF KA hk => ?_, hr⟩
  have := (pairQ_iff _ _ h KF KA).mpr hk
  simpa using this

end Pair

/-! ## The check's steps on the queues -/

section Steps

variable {cx : MCx}

theorem qeq_add (st : MSt) (c : Cell) : QEq st (st.add c) := ⟨rfl, rfl, rfl⟩

theorem qeq_addH (st : MSt) (o k : ℕ) : QEq st (st.addH o k) := ⟨rfl, rfl, rfl⟩

theorem qeq_addOne (st : MSt) (c : Cell) : QEq st (st.addOne c) := ⟨rfl, rfl, rfl⟩

theorem qeq_fresh (st : MSt) : QEq st st.fresh := ⟨rfl, rfl, rfl⟩

theorem qeq_foldAdd (b : ℕ) : ∀ (l : List ℕ) (st : MSt), QEq st (l.foldl (fun st k => st.add (b + k)) st)
  | [], st => QEq.refl st
  | k :: l, st => (qeq_add st (b + k)).trans (qeq_foldAdd b l _)

theorem qeq_foldAddH (o lo : ℕ) : ∀ (l : List ℕ) (st : MSt),
    QEq st (l.foldl (fun st k => st.addH o (lo + k)) st)
  | [], st => QEq.refl st
  | k :: l, st => (qeq_addH st o (lo + k)).trans (qeq_foldAddH o lo l _)

theorem qeq_addRun (st : MSt) (b len : ℕ) : QEq st (st.addRun b len) := qeq_foldAdd b _ st

theorem qeq_addHRun (st : MSt) (o lo len : ℕ) : QEq st (st.addHRun o lo len) := qeq_foldAddH o lo _ st

theorem qeq_need {b : Bool} {st st' : MSt} (h : need b st = some st') : QEq st st' := by
  obtain ⟨-, rfl⟩ := need_some h
  exact QEq.refl _

theorem qeq_opIn {cur : Option Atom} {st st' : MSt} : ∀ {o : LOp}, opIn cx cur st o = some st' → QEq st st'
  | .mulNextFrame .., h => qeq_need h
  | .setNextFrame .., h => by simp only [opIn, Option.some.injEq] at h; subst h; exact QEq.refl _
  | .set o k, h => by
      simp only [opIn] at h
      split at h <;> (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩)
  | .xor .., h => by obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl⟩
  | .mul .., h => by obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl⟩
  | .deref o1 o2 o3 mode, h => by
      simp only [opIn] at h
      split at h
      · cases h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
          · split at h
            · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
            · split at h
              · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
              · simp only [Option.some.injEq] at h; subst h; exact QEq.refl _
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  | .jump .., h => qeq_need h
  | .slot .., h => by obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl⟩
  | .keccak .., h => by obtain ⟨-, rfl⟩ := need_some h; exact qeq_addRun _ _ _

theorem qeq_finish {st st' : MSt} (h : finish cx st = some st') : QEq st st' := by
  unfold finish at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl⟩
  · simp only [Option.some.injEq] at h; subst h; exact QEq.refl _

theorem bufHints_atom (a : Atom) : bufHints [.atom a] = queuedBuf [] a := by
  cases a with
  | hint h => cases hb : isHeapBufB h <;> simp [bufHints, queuedBuf, hb]
  | _ => simp [bufHints, queuedBuf]

theorem queuedBuf_eq (cq : List Core.Hint) (a : Atom) : queuedBuf cq a = cq ++ bufHints [.atom a] := by
  rw [bufHints_atom]
  cases a with
  | hint h => cases hb : isHeapBufB h <;> simp [queuedBuf, hb]
  | _ => simp [queuedBuf]

@[simp] theorem bufHints_nil : bufHints [] = [] := rfl

theorem bufHints_append (a b : List Ev) : bufHints (a ++ b) = bufHints a ++ bufHints b := by
  simp [bufHints, List.filterMap_append]

theorem bufHints_cons (e : Ev) (b : List Ev) : bufHints (e :: b) = bufHints [e] ++ bufHints b := by
  rw [← bufHints_append]; rfl

/-- Passing one atom: finished, then entered. -/
theorem bq_pass {st st1 : MSt} {a : Atom} (h : finish cx st = some st1) :
    BQ cx.locs cx.pk st (enter st1 a) [] (bufHints [.atom a]) := by
  have hq := qeq_finish h
  refine ⟨fun KF KA hk => ?_, fun hr => ⟨rfl, ?_⟩⟩
  · simp only [enter, queuedBuf_eq] at hk
    rw [hq.1, hq.2.1] at hk
    simpa using hk
  · simp only [enter]; rw [hq.2.2]; exact hr

/-- Atoms passed, as events. -/
abbrev atomsEv (as : List Atom) : List Ev := as.map Ev.atom

theorem bq_cons {st s1 st' : MSt} {a : Atom} {as : List Atom}
    (h : BQ cx.locs cx.pk st s1 [] (bufHints [.atom a])) (h' : BQ cx.locs cx.pk s1 st' [] (bufHints (atomsEv as))) :
    BQ cx.locs cx.pk st st' [] (bufHints (atomsEv (a :: as))) := by
  have := h.trans h'
  rw [List.nil_append] at this
  rw [atomsEv, List.map_cons, bufHints_cons]
  exact this

theorem drain_bq : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    drain cx st cs = some (st', cs') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs cx.pk st st' [] (bufHints (atomsEv as))
  | st, [], st', cs', h => by
      simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨st1, h1, rfl, rfl⟩ := h
      exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (qeq_finish h1)⟩
  | st, s :: cs, st', cs', h => by
      cases s with
      | atom a =>
          simp only [drain] at h
          split at h
          · next st1 h1 =>
            obtain ⟨as, rfl, hb⟩ := drain_bq h
            refine ⟨a :: as, rfl, ?_⟩
            exact bq_cons (bq_pass h1) hb
          · cases h
      | _ =>
          simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨st1, h1, rfl, rfl⟩ := h
          exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (qeq_finish h1)⟩

theorem fill_bq {k : ℕ} : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    fill cx k st cs = some (st', cs') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs cx.pk st st' [] (bufHints (atomsEv as))
  | st, [], st', cs', h => by
      unfold fill at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (QEq.refl st)⟩
      · cases h
  | st, s :: cs, st', cs', h => by
      unfold fill at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (QEq.refl st)⟩
      · cases s with
        | atom a =>
            simp only at h
            split at h
            · next st1 h1 =>
              obtain ⟨as, rfl, hb⟩ := fill_bq h
              exact ⟨a :: as, rfl, bq_cons (bq_pass h1) hb⟩
            · cases h
        | _ => simp at h

theorem seekNext_bq {p : Atom → Bool} : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    seekNext cx p st cs = some (st', cs') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs cx.pk st st' [] (bufHints (atomsEv as))
  | st, [], st', cs', h => by simp [seekNext] at h
  | st, s :: cs, st', cs', h => by
      cases s with
      | atom a =>
          simp only [seekNext] at h
          split at h
          · next st1 h1 =>
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨[a], rfl, by simpa [atomsEv] using bq_pass (a := a) h1⟩
            · obtain ⟨as, rfl, hb⟩ := seekNext_bq h
              refine ⟨a :: as, rfl, ?_⟩
              exact bq_cons (bq_pass h1) hb
          · cases h
      | _ => simp [seekNext] at h

theorem seek_bq {p : Atom → Bool} {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt}
    (h : seek cx p st cs = some (st', cs')) :
    ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs cx.pk st st' [] (bufHints (atomsEv as)) := by
  unfold seek at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (QEq.refl st)⟩
  · exact seekNext_bq h

theorem opAt_bq {st : MSt} {o : LOp} {cs : List Stmt} {st' : MSt} {cs' : List Stmt}
    (h : opAt cx st o cs = some (st', cs')) :
    ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs cx.pk st st' [] (bufHints (atomsEv as)) := by
  have plain : ∀ {st'' cs''}, (opIn cx none st o).map (·, cs) = some (st'', cs'') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs'' ∧ BQ cx.locs cx.pk st st'' [] (bufHints (atomsEv as)) := by
    intro st'' cs'' hp
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
    obtain ⟨s1, h1, rfl, rfl⟩ := hp
    exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (qeq_opIn h1)⟩
  have atom : ∀ (q : Atom → Bool) {st'' cs''}, (match seek cx q st cs with
      | some (st', cs') =>
          if st'.hq.isEmpty && decide (st'.cq.length ≤ st'.bq.length) then
            (opIn cx st'.cur st' o).map (·, cs')
          else (opIn cx none st o).map (·, cs)
      | none => (opIn cx none st o).map (·, cs)) = some (st'', cs'') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs'' ∧ BQ cx.locs cx.pk st st'' [] (bufHints (atomsEv as)) := by
    intro q st'' cs'' hp
    split at hp
    · next s1 c1 hs =>
      split at hp
      · obtain ⟨as, rfl, hb⟩ := seek_bq hs
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
        obtain ⟨s2, h2, rfl, rfl⟩ := hp
        exact ⟨as, rfl, by simpa using hb.qeq_right (qeq_opIn h2)⟩
      · exact plain hp
    · exact plain hp
  unfold opAt at h
  split at h
  · split at h
    · exact atom _ h
    · exact plain h
  · split at h
    · exact atom _ h
    · exact plain h
  · cases h
  · split at h
    · exact atom _ h
    · exact plain h
  · exact plain h

theorem res_lhintIn {fired : List Core.Hint} {st st' : MSt} {lh : LHint}
    (h : lhintIn cx fired st lh = some st') : st'.bq = st.bq ∧ st'.cq = st.cq ∧ (st.res = true → st'.res = true) := by
  cases lh with
  | nextFrameAddress => simp only [lhintIn, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, id⟩
  | allocLoopFrames ptr _ count _ =>
      simp only [lhintIn] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, fun _ => rfl⟩
      · obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | allocFrame ptr _ => simp only [lhintIn, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | allocFrameSel ptr sel _ =>
      simp only [lhintIn] at h
      obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | resolved rh =>
      simp only [lhintIn] at h
      cases rh with
      | frameAddress => simp only [rhintIn, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, id⟩
      | allocFrames => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, id⟩
      | alloc => simp only [rhintIn, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, id⟩
      | allocDyn => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, id⟩
      | allocSel => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, id⟩
      | witnessStack =>
          simp only [rhintIn, Option.some.injEq] at h; subst h
          exact QEq.weak (qeq_addRun _ _ _)
      | witnessHeap =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          exact QEq.weak (qeq_addHRun _ _ _ _)
      | log2Ceil => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, id⟩
      | bitDecompose value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact QEq.weak (qeq_addRun _ _ _)
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact QEq.weak (qeq_addHRun _ _ _ _)
              · cases h
          · cases h
      | bitDecomposeExp value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact QEq.weak (qeq_addRun _ _ _)
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact QEq.weak (qeq_addHRun _ _ _ _)
              · cases h
          · cases h
      | digitDecomposeExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact QEq.weak (qeq_addRun _ _ _)
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact QEq.weak (qeq_addHRun _ _ _ _)
              · cases h
          · cases h
      | windowsExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact QEq.weak (qeq_addRun _ _ _)
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact QEq.weak (qeq_addHRun _ _ _ _)
              · cases h
          · cases h
      | fieldLimbs =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          exact QEq.weak (qeq_addRun _ _ _)
      | inverse => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, id⟩
      | cellAddress => simp only [rhintIn, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, id⟩

theorem res_foldlM {fired : List Core.Hint} : ∀ (hs : List LHint) {st st' : MSt},
    hs.foldlM (lhintIn cx fired) st = some st' →
      st'.bq = st.bq ∧ st'.cq = st.cq ∧ (st.res = true → st'.res = true)
  | [], st, st', h => by
      simp only [List.foldlM_nil] at h
      cases h; exact ⟨rfl, rfl, id⟩
  | lh :: hs, st, st', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      obtain ⟨a1, b1, c1⟩ := res_lhintIn h1
      obtain ⟨a2, b2, c2⟩ := res_foldlM hs h2
      exact ⟨a2.trans a1, b2.trans b1, fun r => c2 (c1 r)⟩

/-- **Hints firing**: the queues pair beyond the `HeapBuf` hints among them, none once a callee
frame is reserved. -/
theorem fire_bq {st st' : MSt} {hs : List LHint} (h : fire cx st hs = some st') :
    BQ cx.locs cx.pk st st' (IW.bufsOf hs) [] := by
  unfold fire at h
  dsimp only at h
  split at h
  · cases h
  · next hres =>
    split at h
    · next st1 h1 =>
      split at h
      · obtain ⟨hb, hc, hr⟩ := res_foldlM hs h1
        unfold pairBufs at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨q, hq, rfl⟩ := h
        refine BQ.of_pair (st := st) ?_ fun r => ⟨?_, hr r⟩
        · simp only [firedSt, hb, hc] at hq
          simp only [IW.bufsOf, hq]
        · have : (List.filterMap bufHint? hs).isEmpty = true := by simpa [r] using hres
          simpa [IW.bufsOf] using List.isEmpty_iff.mp this
      · cases h
    · cases h

theorem ite_none {p : Prop} [Decidable p] {α : Type} {x : Option α} {y : α}
    (h : (if p then none else x) = some y) : ¬p ∧ x = some y := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem fireH_bq {st st' : MSt} {hs : List LHint} (h : fireH cx st hs = some st') :
    BQ cx.locs cx.pk st st' (IW.bufsOf hs) [] := by
  unfold fireH at h
  replace h := (ite_none (ite_none h).2).2
  split at h
  · next s1 h1 =>
    obtain ⟨-, rfl⟩ := need_some h
    exact fire_bq h1
  · cases h

theorem stepOp_bq {st : MSt} {hs : List LHint} {o : LOp} {cs : List Stmt} {st' : MSt}
    {cs' : List Stmt} (h : stepOp cx st hs o cs = some (st', cs')) :
    ∃ as bs : List Atom, cs = as.map Stmt.atom ++ bs.map Stmt.atom ++ cs' ∧
      BQ cx.locs cx.pk st st' (IW.bufsOf hs) (bufHints (atomsEv as) ++ bufHints (atomsEv bs)) := by
  unfold stepOp at h
  replace h := (ite_none (ite_none h).2).2
  · split at h
    · next s1 c1 h1 =>
      split at h
      · next s2 h2 =>
        obtain ⟨as, rfl, b1⟩ := fill_bq h1
        obtain ⟨bs, rfl, b3⟩ := opAt_bq h
        refine ⟨as, bs, by simp, ?_⟩
        have := (b1.trans (fire_bq h2)).trans b3
        simpa using this
      · cases h
    · cases h

end Steps

/-! ## More steps -/

section More

variable {cx : MCx}

theorem qeq_foldl {α : Type} (f : MSt → α → MSt) (hf : ∀ st x, QEq st (f st x)) :
    ∀ (l : List α) (st : MSt), QEq st (l.foldl f st)
  | [], st => QEq.refl st
  | x :: l, st => (hf st x).trans (qeq_foldl f hf l _)

theorem qeq_storeArgs {st st' : MSt} {nfp : Cell} {args : List Cell} (h : storeArgs st nfp args = some st') :
    QEq st st' := by
  unfold storeArgs at h
  obtain ⟨-, rfl⟩ := need_some h
  exact qeq_foldl _ (fun st k => qeq_addH st _ _) _ _

theorem qeq_readRets (st : MSt) (nfp nargs : ℕ) (rets : List Cell) : QEq st (readRets st nfp nargs rets) :=
  qeq_foldl _ (fun st _ => (qeq_add st _).trans (qeq_addH _ _ _)) _ _

theorem bq_res {st st' : MSt} (h1 : st'.bq = st.bq) (h2 : st'.cq = st.cq) (h3 : st.res = true → st'.res = true) :
    BQ cx.locs cx.pk st st' [] [] := by
  refine ⟨fun KF KA hk => ?_, fun hr => ⟨rfl, h3 hr⟩⟩
  rw [h1, h2] at hk
  simpa using hk

theorem fireHD_bq {st st' : MSt} {hs : List LHint} {ptr sel : Cell} (h : fireHD cx st hs ptr sel = some st') :
    BQ cx.locs cx.pk st st' (IW.bufsOf hs.dropLast) [] := by
  unfold fireHD at h
  split at h
  · next s1 h1 =>
    obtain ⟨-, rfl⟩ := need_some h
    simpa using (fireH_bq h1).trans (bq_res (cx := cx) (st := s1) (st' := { s1 with res := true }.add ptr) rfl rfl
      (fun _ => rfl))
  · cases h

/-- A list of hints whose last is no `HeapBuf` hint: its `HeapBuf` hints are those before it. -/
theorem bufsOf_of_last {hs : List LHint} {h : LHint} (hl : hs.getLast? = some h) (hb : bufHint? h = none) :
    IW.bufsOf hs = IW.bufsOf hs.dropLast := by
  conv_lhs => rw [← List.dropLast_append_getLast? _ hl]
  simp [IW.bufsOf, List.filterMap_append, hb]

/-- A function's exit: the queues pair up exactly. -/
theorem cq_done {st : MSt} (h : bufsDone cx st = true) : CQ cx.locs cx.pk st [] [] := by
  refine ⟨?_, fun _ => rfl⟩
  unfold bufsDone at h
  split at h
  · next st3 h3 =>
    unfold pairBufs at h3
    simp only [Option.map_eq_some_iff] at h3
    obtain ⟨q, hq, rfl⟩ := h3
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    have := (pairQ_iff _ _ hq [] []).mpr (by simp only [h.1, h.2]; exact List.Forall₂.nil)
    simpa using this
  · cases h

theorem joinAll_q (base : MSt) : ∀ ws : List MSt, (joinAll base ws).bq = base.bq ∧
    (joinAll base ws).cq = base.cq ∧ (base.res = true → (joinAll base ws).res = true) ∧
    ∀ w ∈ ws, w.res = true → (joinAll base ws).res = true
  | [] => ⟨rfl, rfl, id, fun _ h => by simp at h⟩
  | w :: ws => by
      refine ⟨rfl, rfl, fun h => ?_, fun w' hw h => ?_⟩
      · simp [joinAll, h]
      · simp only [joinAll, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨w', hw, h⟩

/-- A way joined, its queues paired as the base's. -/
theorem bq_join {base w : MSt} {ws : List MSt} (h : sameBufs cx base w = true) (hw : w ∈ ws) :
    BQ cx.locs cx.pk w (joinAll base ws) [] [] := by
  obtain ⟨j1, j2, -, j4⟩ := joinAll_q base ws
  refine ⟨fun KF KA hk => ?_, fun hr => ⟨rfl, j4 w hw hr⟩⟩
  rw [j1, j2] at hk
  unfold sameBufs at h
  split at h
  · next b w' hb hw' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold pairBufs at hb hw'
    simp only [Option.map_eq_some_iff] at hb hw'
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨q', hq', rfl⟩ := hw'
    have e1 := (pairQ_iff _ _ hq KF KA).mp hk
    simp only at h
    rw [← h.1, ← h.2] at e1
    simpa using (pairQ_iff _ _ hq' KF KA).mpr e1
  · cases h

theorem bq_base {base : MSt} {ws : List MSt} : BQ cx.locs cx.pk base (joinAll base ws) [] [] := by
  obtain ⟨j1, j2, j3, -⟩ := joinAll_q base ws
  exact bq_res j1 j2 j3

/-- The `HeapBuf` hints at a call's first store are those moved there. -/
theorem bufsOf_callStore {hs moved : List LHint} {c : CallSite} (h : callStoreHints hs c = some moved) :
    IW.bufsOf hs = IW.bufsOf moved := by
  unfold callStoreHints at h
  split at h
  · next r hr =>
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hr
      have hb : bufHint? r = none := by
        simp only [Bool.and_eq_true] at hc
        have h1 := hc.1
        cases r with
        | resolved rh =>
            exfalso
            unfold callRes at h1
            split at h1 <;> exact absurd (beq_iff_eq.mp h1) (by simp)
        | _ => rfl
      simp [IW.bufsOf, List.filterMap_append, hb]
    · cases h
  · cases h

end More

/-! ## Cursors and paths -/

section Cursor

variable (σ : Val)

theorem ctrlSplit_atoms : ∀ (as : List Atom) (cs : List Stmt), ctrlSplit (as.map Stmt.atom ++ cs) = ctrlSplit cs
  | [], _ => rfl
  | a :: as, cs => by
      simp only [List.map_cons, List.cons_append, ctrlSplit]
      exact ctrlSplit_atoms as cs

theorem walk_atoms : ∀ (as : List Atom) (cs : List Stmt),
    walk σ (as.map Stmt.atom ++ cs) = (walk σ cs).pre (atomsEv as)
  | [], cs => by simp [pre_nil]
  | a :: as, cs => by
      rw [List.map_cons, List.cons_append, walk_cons, walk1, walk_atoms as cs]
      show ((walk σ cs).pre (atomsEv as)).pre [.atom a] = _
      rw [pre_pre]
      rfl

/-- The selectors after a statement the path falls through follow its own. -/
theorem pathSels_fall_cons {s : Stmt} {ss : List Stmt} {E : List Ev} (h : walk1 σ s = .fall E) :
    pathSels σ (s :: ss) = sels1 σ s ++ pathSels σ ss := by
  simp only [pathSels, h]

/-- Atoms name no selector. -/
theorem pathSels_atoms : ∀ (as : List Atom) (cs : List Stmt), pathSels σ (as.map Stmt.atom ++ cs) = pathSels σ cs
  | [], _ => rfl
  | a :: as, cs => by
      rw [List.map_cons, List.cons_append, pathSels_fall_cons σ (E := [.atom a]) (by rw [walk1]),
        pathSels_atoms as cs]
      simp [sels1]

/-- The selectors of a block are those from its first control statement on. -/
theorem pathSels_split : ∀ cs : List Stmt, pathSels σ cs = match ctrlSplit cs with
    | some (c, r) => pathSels σ (c :: r)
    | none => []
  | [] => by simp [pathSels, ctrlSplit]
  | s :: cs => by
      by_cases hs : ∃ a, s = .atom a
      · obtain ⟨a, rfl⟩ := hs
        have := pathSels_atoms σ [a] cs
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at this
        rw [this, pathSels_split cs]
        rfl
      · rw [ctrlSplit_ctl (fun a h => hs ⟨a, h⟩)]

theorem pathSels_ctrl {cs cs' : List Stmt} (h : ctrlSplit cs = ctrlSplit cs') : pathSels σ cs = pathSels σ cs' := by
  rw [pathSels_split σ cs, pathSels_split σ cs', h]

/-- The selectors after a control statement the path falls through are the block's. -/
theorem sels_tail {as : List Atom} {s : Stmt} {rest : List Stmt} {E : List Ev} (h : walk1 σ s = .fall E) :
    ∀ v ∈ pathSels σ rest, v ∈ pathSels σ (as.map Stmt.atom ++ s :: rest) := fun v hv => by
  rw [pathSels_atoms, pathSels_fall_cons σ h]
  exact List.mem_append_right _ hv

/-- A statement's own selectors are the path's from it on. -/
theorem sels1_pathSels (s : Stmt) (ss : List Stmt) : ∀ v ∈ sels1 σ s, v ∈ pathSels σ (s :: ss) := by
  intro v hv
  simp only [pathSels]
  split <;> simp [hv]

theorem walk_ret_cons (vs : List V) (rest : List Stmt) : walk σ (.ret vs :: rest) = .ret [] vs := by
  rw [walk_cons, walk1]
  rfl

theorem walk_retNext {rest : List Stmt} (h : retNext rest = true) : ∃ vs, walk σ rest = .ret [] vs := by
  match rest, h with
  | .ret [] :: rest, _ => exact ⟨[], walk_ret_cons σ [] rest⟩

theorem walk_retNext_nil {rest : List Stmt} (h : retNext rest = true) : walk σ rest = .ret [] [] := by
  match rest, h with
  | .ret [] :: rest, _ => exact walk_ret_cons σ [] rest

theorem opsS_ctrl {cs₁ cs₂ : List Stmt} (h : ctrlSplit cs₁ = ctrlSplit cs₂) : ∀ s : PStmt,
    (opsS σ s cs₁).1 = (opsS σ s cs₂).1 ∧ (opsS σ s cs₁).2.2 = (opsS σ s cs₂).2.2 ∧
      ctrlSplit (opsS σ s cs₁).2.1 = ctrlSplit (opsS σ s cs₂).2.1
  | .op _ _ => ⟨rfl, rfl, h⟩
  | .ret _ _ => ⟨rfl, rfl, h⟩
  | .halt _ _ _ => ⟨rfl, rfl, h⟩
  | .ite .. => by simp [opsS, h]
  | .chain .. => by simp [opsS, h]
  | .call .. => by simp [opsS, h]
  | .loopNext .. => by simp [opsS, h]
  | .dispatch .. => by simp [opsS, h]

theorem pbS_ctrl (cx : MCx) {cs₁ cs₂ : List Stmt} (h : ctrlSplit cs₁ = ctrlSplit cs₂) (pos : ℕ) :
    ∀ s : PStmt, pbS cx σ s cs₁ pos = pbS cx σ s cs₂ pos
  | .op _ _ => rfl
  | .ret _ _ => rfl
  | .halt _ _ _ => rfl
  | .call .. => rfl
  | .loopNext .. => rfl
  | .dispatch .. => rfl
  | .ite .. => by simp only [pbS, h]
  | .chain .. => by simp only [pbS, h]

theorem opsL_ctrl (cx : MCx) : ∀ (ps : List PStmt) {cs₁ cs₂ : List Stmt}, ctrlSplit cs₁ = ctrlSplit cs₂ →
    opsL σ ps cs₁ = opsL σ ps cs₂ ∧ ∀ pos, pbL cx σ ps cs₁ pos = pbL cx σ ps cs₂ pos
  | [], _, _, _ => ⟨rfl, fun _ => rfl⟩
  | s :: ss, cs₁, cs₂, h => by
      obtain ⟨e1, e2, e3⟩ := opsS_ctrl σ h s
      obtain ⟨i1, i2⟩ := opsL_ctrl cx ss e3
      refine ⟨?_, fun pos => ?_⟩
      · simp only [opsL, e1, e2, i1]
      · simp only [pbL, e2, i2, pbS_ctrl σ cx h pos s]

@[simp] theorem bufHints_inK_cons (c : V) (l : List Ev) : bufHints (.inK c :: l) = bufHints l := rfl

@[simp] theorem bufHints_call_cons (f : FnId) (args rets : List V) (l : List Ev) :
    bufHints (.call f args rets :: l) = bufHints l := rfl

@[simp] theorem bufHints_skip_cons (f : FnId) (args : List V) (l : List Ev) :
    bufHints (.skip f args :: l) = bufHints l := rfl

theorem bufHints_call (f : FnId) (args rets : List V) : bufHints [.call f args rets] = [] := rfl

theorem bufHints_inK (c : V) (e : Ev) (he : bufHints [e] = []) : bufHints [.inK c, e] = [] := by
  rw [bufHints_cons, he]; rfl

theorem pick_bufs : ∀ (x : V) (args rets : List V) (fs : List FnId) (j : ℕ) (es : List Ev),
    pick σ x args rets j fs = .fall es → bufHints es = []
  | _, _, _, [], _, _, h => by simp [pick] at h
  | x, args, rets, f :: fs, j, es, h => by
      unfold pick at h
      split at h
      · simp only [Out.fall.injEq] at h
        subst h
        rfl
      · exact pick_bufs x args rets fs (j + 1) es h

end Cursor

/-! ## The lookahead -/

section Look

variable (cx : MCx) (σ : Val)

/-- What the check says of the `HeapBuf` hints `σ`'s path fires through a placed statement (and
of the selectors the path reads after it, among those it reads from it on). -/
def LS (s : PStmt) : Prop :=
  ∀ (pos : ℕ) (exit : Bool) (cs : List Stmt) (st st' : MSt) (cs' : List Stmt),
    chkS cx s pos exit cs st = some (st', cs') → NS (walk σ cs) →
    ((opsS σ s cs).2.2 = true → ctrlSplit (opsS σ s cs).2.1 = ctrlSplit cs' ∧
        (∀ v ∈ pathSels σ cs', v ∈ pathSels σ cs) ∧
        ∃ E, walk σ cs = (walk σ cs').pre E ∧ BQ cx.locs cx.pk st st' (pbS cx σ s cs pos) (bufHints E)) ∧
    ((opsS σ s cs).2.2 = false →
      ∃ E vs, walk σ cs = .ret E vs ∧ CQ cx.locs cx.pk st (pbS cx σ s cs pos) (bufHints E))

/-- Through a placed block. -/
def LL (ps : List PStmt) : Prop :=
  ∀ (pos ex : ℕ) (cs : List Stmt) (st st' : MSt), chkL cx ps pos ex cs st = some st' → NS (walk σ cs) →
    ((opsL σ ps cs).2 = true → ∃ E, walk σ cs = .fall E ∧ BQ cx.locs cx.pk st st' (pbL cx σ ps cs pos) (bufHints E)) ∧
    ((opsL σ ps cs).2 = false →
      ∃ E vs, walk σ cs = .ret E vs ∧ CQ cx.locs cx.pk st (pbL cx σ ps cs pos) (bufHints E))

/-- Through a chain's stages. -/
def LSt (sts : List (List (List PStmt))) : Prop :=
  ∀ (pos : ℕ) (cms : List Stmt) (st st' : MSt) (cs' : List Stmt), chkStages cx sts pos cms st = some (st', cs') →
    NS (walk σ cms) →
    ((opsStages σ sts (cms.take sts.length)).2 = true → cs' = cms.drop sts.length ∧
        (∀ v ∈ pathSels σ cs', v ∈ pathSels σ cms) ∧
        ∃ E, walk σ cms = (walk σ cs').pre E ∧
          BQ cx.locs cx.pk st st' (pbStages cx σ sts (cms.take sts.length) pos) (bufHints E)) ∧
    ((opsStages σ sts (cms.take sts.length)).2 = false → ∃ E vs, walk σ cms = .ret E vs ∧
        CQ cx.locs cx.pk st (pbStages cx σ sts (cms.take sts.length) pos) (bufHints E))

/-- Through a stage's arms. -/
def LA (xv : V) (pas : List (List PStmt)) : Prop :=
  ∀ (arms : List (List Stmt)) (pos j n : ℕ) (more : Bool) (base : MSt) (ws : List MSt),
    chkArms cx pas arms pos j n more base = some ws → NS (walkArms σ xv j arms) →
    ((opsArms σ xv pas arms j).2 = true → ∃ w ∈ ws, ∃ E, walkArms σ xv j arms = .fall E ∧
        BQ cx.locs cx.pk base.fresh w (pbArms cx σ xv pas arms j pos) (bufHints E)) ∧
    ((opsArms σ xv pas arms j).2 = false → ∃ E vs, walkArms σ xv j arms = .ret E vs ∧
        CQ cx.locs cx.pk base.fresh (pbArms cx σ xv pas arms j pos) (bufHints E))

variable {cx σ}

theorem look_nil : LL cx σ [] := by
  intro pos ex cs st st' h hns
  simp only [chkL] at h
  split at h
  · next st1 h1 =>
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨as, rfl, hb⟩ := drain_bq h1
      refine ⟨fun _ => ⟨atomsEv as, ?_, by simpa [pbL] using hb⟩, fun h => by simp [opsL] at h⟩
      rw [walk_atoms, walk]
      simp [Out.pre]
    · cases h
  · cases h

theorem look_cons {s : PStmt} {ss : List PStmt} (hs : LS cx σ s) (hss : LL cx σ ss) :
    LL cx σ (s :: ss) := by
  intro pos ex cs st st' h hns
  simp only [chkL] at h
  split at h
  · next st1 cs1 h1 =>
    obtain ⟨hf, hr⟩ := hs pos _ cs st st1 cs1 h1 hns
    by_cases hfo : (opsS σ s cs).2.2 = true
    · obtain ⟨hc, -, E1, hw, hb⟩ := hf hfo
      have hns1 : NS (walk σ cs1) := by rw [hw, ns_pre] at hns; exact hns
      obtain ⟨hf2, hr2⟩ := hss _ ex cs1 st1 st' h hns1
      obtain ⟨i1, i2⟩ := opsL_ctrl σ cx ss hc
      have eo : opsL σ (s :: ss) cs = ((opsS σ s cs).1 + (opsL σ ss cs1).1, (opsL σ ss cs1).2) := by
        simp [opsL, hfo, i1]
      have ep : pbL cx σ (s :: ss) cs pos = pbS cx σ s cs pos ++ pbL cx σ ss cs1 (pos + stmtSize s) := by
        simp [pbL, hfo, i2]
      rw [eo, ep]
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · obtain ⟨E2, hw2, hb2⟩ := hf2 h2
        refine ⟨E1 ++ E2, by rw [hw, hw2]; rfl, ?_⟩
        rw [bufHints_append]
        exact hb.trans hb2
      · obtain ⟨E2, vs, hw2, hb2⟩ := hr2 (by simpa using h2)
        refine ⟨E1 ++ E2, vs, by rw [hw, hw2]; rfl, ?_⟩
        rw [bufHints_append]
        exact hb.close hb2
    · have hfo' : (opsS σ s cs).2.2 = false := by simpa using hfo
      obtain ⟨E, vs, hw, hb⟩ := hr hfo'
      have eo : opsL σ (s :: ss) cs = ((opsS σ s cs).1, false) := by simp [opsL, hfo']
      have ep : pbL cx σ (s :: ss) cs pos = pbS cx σ s cs pos := by simp [pbL, hfo']
      rw [eo, ep]
      exact ⟨fun h => by simp at h, fun _ => ⟨E, vs, hw, hb⟩⟩
  · cases h

theorem look_op (h : List LHint) (o : LOp) : LS cx σ (.op h o) := by
  intro pos exit cs st st' cs' hc hns
  have eo : opsS σ (.op h o) cs = (lopCnt o, cs, true) := rfl
  rw [eo]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  simp only [chkS] at hc
  split at hc
  · split at hc
    · cases hc
    · next hne =>
      split at hc
      · next st1 h1 =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
        obtain ⟨st2, h2, rfl, rfl⟩ := hc
        obtain ⟨as, rfl, hb⟩ := drain_bq h1
        have he : pbS cx σ (.op h o) (as.map Stmt.atom ++ []) pos = [] := by
          simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not] at hne
          simp [pbS, bufsAt, IW.bufsOf, List.isEmpty_iff.mp (by simpa using hne)]
        refine ⟨ctrlSplit_atoms as _, fun v hv => by simp [pathSels] at hv, atomsEv as, walk_atoms σ as _, ?_⟩
        rw [he]
        simpa using hb.qeq_right (qeq_opIn h2)
      · cases hc
  · obtain ⟨as, bs, rfl, hb⟩ := stepOp_bq hc
    refine ⟨?_, fun v hv => ?_, atomsEv as ++ atomsEv bs, ?_, ?_⟩
    · rw [List.append_assoc, ctrlSplit_atoms, ctrlSplit_atoms]
    · rw [List.append_assoc, pathSels_atoms, pathSels_atoms]; exact hv
    · rw [List.append_assoc, walk_atoms, walk_atoms, pre_pre]
    · rw [bufHints_append]
      exact hb

theorem look_ret (h : List LHint) (one : Cell) : LS cx σ (.ret h one) := by
  intro pos exit cs st st' cs' hc hns
  have eo : opsS σ (.ret h one) cs = (jumpCnt, cs, false) := rfl
  rw [eo]
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  simp only [chkS] at hc
  split at hc
  · next st1 vs rest h1 =>
    split at hc
    · next st2 h2 =>
      split at hc
      · cases hc
      · next hcnd =>
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcnd
        obtain ⟨as, rfl, hb⟩ := drain_bq h1
        refine ⟨atomsEv as, vs, by rw [walk_atoms, walk_ret_cons]; simp [Out.pre], ?_⟩
        have := (hb.trans (fireH_bq h2)).close (cq_done hcnd.2)
        simpa [pbS, bufsAt] using this
    · cases hc
  · cases hc

theorem look_halt (h : List LHint) (one dest : Cell) : LS cx σ (.halt h one dest) := by
  intro pos exit cs st st' cs' hc hns
  have eo : opsS σ (.halt h one dest) cs = (setJump, cs, false) := rfl
  rw [eo]
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  simp only [chkS] at hc
  split at hc
  · cases hc
  · split at hc
    · next st1 vs rest h1 =>
      split at hc
      · next st2 h2 =>
        split at hc
        · cases hc
        · next hcnd =>
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcnd
          obtain ⟨as, rfl, hb⟩ := drain_bq h1
          refine ⟨atomsEv as, vs, by rw [walk_atoms, walk_ret_cons]; simp [Out.pre], ?_⟩
          have := (hb.trans (fireH_bq h2)).close (cq_done hcnd.2)
          simpa [pbS, bufsAt] using this
      · cases hc
    · cases hc

open Classical in
theorem look_loopNext (h : List LHint) (callee : FnId) (nfp entry oc one : Cell) (args : List Cell)
    (consts : List (ℕ × ℕ × ℕ × ℕ)) : LS cx σ (.loopNext h callee nfp entry oc one args consts) := by
  intro pos exit cs st st' cs' hc hns
  simp only [chkS] at hc
  split at hc
  · cases hc
  · split at hc
    · next st1 cv f as' rest h1 =>
      split at hc
      · cases hc
      · next hrn =>
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hrn
        split at hc
        · next st2 h2 =>
          split at hc
          · cases hc
          · split at hc
            · cases hc
            · next hcnd =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcnd
              obtain ⟨as, rfl, hb⟩ := drain_bq h1
              have hcs : ctrlSplit (as.map Stmt.atom ++ Stmt.callIf cv f as' :: rest) =
                  some (.callIf cv f as', rest) := by rw [ctrlSplit_atoms]; rfl
              have eo : opsS σ (.loopNext h callee nfp entry oc one args consts)
                  (as.map Stmt.atom ++ Stmt.callIf cv f as' :: rest) =
                  (opsCnt (loopPre callee nfp entry one args consts) + jumpCnt, rest,
                    if callTaken σ (.callIf cv f as') then false else true) := by
                simp only [opsS, hcs]
              rw [eo]
              have hb' := (hb.trans (fireH_bq h2)).qeq_right (qeq_add _ entry)
              have hw1 : walk1 σ (.callIf cv f as') =
                  .fall [.inK cv, if σ cv = 0 then .skip f as' else .call f as' []] := by rw [walk1]
              have hbe : bufHints [.inK cv, if σ cv = 0 then .skip f as' else .call f as' []] = [] := by
                split <;> rfl
              refine ⟨fun hf => ?_, fun hf => ?_⟩
              · refine ⟨rfl, sels_tail σ hw1, atomsEv as ++ [.inK cv, if σ cv = 0 then .skip f as' else .call f as' []],
                  ?_, ?_⟩
                · rw [walk_atoms, walk_fall_cons hw1, pre_pre]
                · rw [bufHints_append, hbe]
                  simpa [pbS, bufsAt] using hb'
              · obtain ⟨vs, hvs⟩ := walk_retNext σ hrn
                refine ⟨atomsEv as ++ [.inK cv, if σ cv = 0 then .skip f as' else .call f as' []], vs,
                  by rw [walk_atoms, walk_fall_cons hw1, hvs]; simp [Out.pre], ?_⟩
                rw [bufHints_append, hbe]
                have := hb'.close (cq_done hcnd.2)
                simpa [pbS, bufsAt] using this
        · cases hc
    · cases hc

theorem look_dispatch (h : List LHint) (callees : List FnId) (nfp joinCell x entry one : Cell) (first : ℕ)
    (args rets : List Cell) : LS cx σ (.dispatch h callees nfp joinCell x entry one first args rets) := by
  intro pos exit cs st st' cs' hc hns
  simp only [chkS] at hc
  split at hc
  · cases hc
  next hne =>
  have hl : (hintsAt cx pos).getLast? = some (.allocFrameSel nfp x callees) := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hne
    exact hne.2
  · split at hc
    · next st1 xv fs as' rs rest h1 =>
      split at hc
      · next st2 h2 =>
        split at hc
        · cases hc
        · split at hc
          · next st3 h3 =>
            split at hc
            · cases hc
            · simp only [Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              obtain ⟨as, rfl, hb⟩ := drain_bq h1
              have hcs : ctrlSplit (as.map Stmt.atom ++ Stmt.dispatch xv fs as' rs :: rest) =
                  some (.dispatch xv fs as' rs, rest) := by rw [ctrlSplit_atoms]; rfl
              have eo : (opsS σ (.dispatch h callees nfp joinCell x entry one first args rets)
                  (as.map Stmt.atom ++ Stmt.dispatch xv fs as' rs :: rest)).2 = (rest, true) := by
                simp only [opsS, hcs]
              rw [eo]
              refine ⟨fun _ => ?_, fun h => by simp at h⟩
              have hns' := hns
              rw [walk_atoms, ns_pre] at hns'
              have hp : NS (pick σ xv as' rs 0 fs) := by
                have := ns_head hns'
                rwa [walk1] at this
              obtain ⟨es, hes⟩ := pick_fall σ xv as' rs fs 0 hp
              have hw1 : walk1 σ (.dispatch xv fs as' rs) = .fall es := by rw [walk1]; exact hes
              refine ⟨rfl, sels_tail σ hw1, atomsEv as ++ es, by rw [walk_atoms, walk_fall_cons hw1, pre_pre], ?_⟩
              rw [bufHints_append, pick_bufs σ xv as' rs fs 0 es hes]
              have hq : QEq st2 (readRets ((((st3.addH nfp 1).add joinCell).addH nfp 0).add entry) nfp
                  args.length rets) :=
                (qeq_storeArgs h3).trans ((((qeq_addH _ _ _).trans (qeq_add _ _)).trans
                  (qeq_addH _ _ _)).trans ((qeq_add _ _).trans (qeq_readRets _ _ _ _)))
              have := (hb.trans (fireHD_bq h2)).qeq_right hq
              simp only [pbS, bufsAt]
              rw [bufsOf_of_last hl rfl]
              simpa using this
          · cases hc
      · cases hc
    · cases hc

open Classical in
theorem look_call_of {h : List LHint} {c : CallSite} {pos : ℕ} {as : List Atom} {s : Stmt}
    {rest : List Stmt} {st st5 st' : MSt} {moved : List LHint}
    (hm : callStoreHints (hintsAt cx (pos + 1)) c = some moved)
    (hs2 : (∃ f a r, s = .call f a r) ∨ (∃ cv f a, s = .callIf cv f a))
    (hB5 : BQ cx.locs cx.pk st st5 (IW.bufsOf (hintsAt cx pos) ++ IW.bufsOf moved) (bufHints (atomsEv as)))
    (hq : QEq st5 st') (htr : c.tail = true → retNext rest = true ∧ bufsDone cx st5 = true) :
    ((opsS σ (.call h c) (as.map Stmt.atom ++ s :: rest)).2.2 = true →
        ctrlSplit (opsS σ (.call h c) (as.map Stmt.atom ++ s :: rest)).2.1 = ctrlSplit rest ∧
        (∀ v ∈ pathSels σ rest, v ∈ pathSels σ (as.map Stmt.atom ++ s :: rest)) ∧
        ∃ E, walk σ (as.map Stmt.atom ++ s :: rest) = (walk σ rest).pre E ∧
          BQ cx.locs cx.pk st st' (pbS cx σ (.call h c) (as.map Stmt.atom ++ s :: rest) pos) (bufHints E)) ∧
    ((opsS σ (.call h c) (as.map Stmt.atom ++ s :: rest)).2.2 = false →
      ∃ E vs, walk σ (as.map Stmt.atom ++ s :: rest) = .ret E vs ∧
        CQ cx.locs cx.pk st (pbS cx σ (.call h c) (as.map Stmt.atom ++ s :: rest) pos) (bufHints E)) := by
  have hnot : ∀ a, s ≠ .atom a := by
    rintro a rfl; rcases hs2 with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  have hcs : ctrlSplit (as.map Stmt.atom ++ s :: rest) = some (s, rest) := by
    rw [ctrlSplit_atoms, ctrlSplit_ctl hnot]
  have hev : ∃ evs, walk1 σ s = .fall evs ∧ bufHints evs = [] := by
    rcases hs2 with ⟨f, a, r, rfl⟩ | ⟨cv, f, a, rfl⟩
    · exact ⟨_, by rw [walk1], rfl⟩
    · refine ⟨_, by rw [walk1], ?_⟩
      split <;> rfl
  obtain ⟨evs, hw1, hbe⟩ := hev
  have hpb : pbS cx σ (.call h c) (as.map Stmt.atom ++ s :: rest) pos =
      IW.bufsOf (hintsAt cx pos) ++ IW.bufsOf moved := by
    simp only [pbS, bufsAt, bufsOf_callStore hm]
  rw [hpb]
  refine ⟨fun hf => ⟨?_, sels_tail σ hw1, atomsEv as ++ evs, ?_, ?_⟩, fun hf => ?_⟩
  · simp only [opsS, hcs]; split <;> rfl
  · rw [walk_atoms, walk_fall_cons hw1, pre_pre]
  · rw [bufHints_append, hbe, List.append_nil]
    exact hB5.qeq_right hq
  · simp only [opsS, hcs] at hf
    split at hf
    · next hct =>
      obtain ⟨hrn, hdone⟩ := htr hct.1
      obtain ⟨vs, hvs⟩ := walk_retNext σ hrn
      refine ⟨atomsEv as ++ evs, vs, by rw [walk_atoms, walk_fall_cons hw1, hvs]; simp [Out.pre], ?_⟩
      rw [bufHints_append, hbe, List.append_nil]
      simpa using hB5.close (cq_done hdone)
    · cases hf

theorem call_st0 {c : CallSite} {st3 st0 : MSt}
    (h : (match c.loop with
      | some (.bound cell _) => need (st3.has cell) ({ st3 with res := true }.add c.nfp)
      | _ => some ({ st3 with res := true }.add c.nfp)) = some st0) :
    st0.bq = st3.bq ∧ st0.cq = st3.cq ∧ st0.res = true := by
  split at h
  · obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem call_tail {c : CallSite} {rest cs' : List Stmt} {st' : MSt} (o : Option MSt)
    (h : (match o.bind (storeArgs · c.nfp c.args) with
      | some st =>
          let st := if c.loop.isSome then st.addH c.nfp (2 + c.args.length) else st
          if c.tail && !(st.has 0 && st.has 1 && bufsDone cx st) then none else
          let st := (st.addH c.nfp 1).addH c.nfp 0
          if !st.has c.oc then none else
          some (readRets st c.nfp c.args.length c.rets, rest)
      | none => none) = some (st', cs')) :
    ∃ st0 st5, o = some st0 ∧ QEq st0 st5 ∧ QEq st5 st' ∧ cs' = rest ∧
      (c.tail = true → bufsDone cx st5 = true) := by
  split at h
  · next st4 h4 =>
    simp only [Option.bind_eq_some_iff] at h4
    obtain ⟨st0, h0, h4⟩ := h4
    have q4 := qeq_storeArgs h4
    refine ⟨st0, if c.loop.isSome then st4.addH c.nfp (2 + c.args.length) else st4, h0, ?_, ?_⟩
    · refine q4.trans ?_
      split
      · exact qeq_addH _ _ _
      · exact QEq.refl _
    · dsimp only at h
      obtain ⟨htl, h⟩ := ite_none h
      obtain ⟨-, h⟩ := ite_none h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨((qeq_addH _ _ _).trans (qeq_addH _ _ _)).trans (qeq_readRets _ _ _ _), rfl, fun ht => ?_⟩
      simp only [ht, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at htl
      exact htl.2
  · cases h

theorem look_call (h : List LHint) (c : CallSite) : LS cx σ (.call h c) := by
  intro pos exit cs st st' cs' hc hns
  simp only [chkS] at hc
  replace hc := (ite_none hc).2
  cases hm : callStoreHints (hintsAt cx (pos + 1)) c with
  | none => simp [hm] at hc
  | some moved =>
  simp only [hm] at hc
  cases h1 : drain cx st cs with
  | none => simp [h1] at hc
  | some p =>
  obtain ⟨st1, cs1⟩ := p
  cases cs1 with
  | nil => simp [h1] at hc
  | cons s rest =>
  simp only [h1] at hc
  have htr := (ite_none hc).1
  replace hc := (ite_none hc).2
  cases h2 : fireH cx st1 (hintsAt cx pos) with
  | none => simp [h2] at hc
  | some st2 =>
  simp only [h2] at hc
  have hs2 : (∃ f a r, s = .call f a r) ∨ (∃ cv f a, s = .callIf cv f a) := by
    cases s <;> simp at hc ⊢
  have htr' : c.tail = true → retNext rest = true := by
    intro ht; simp [ht] at htr
  obtain ⟨as, rfl, hb⟩ := drain_bq h1
  have key : ∃ st3, fireH cx (st2.add c.entry) moved = some st3 ∧
      ∃ st0 st5, (match c.loop with
        | some (.bound cell _) => need (st3.has cell) ({ st3 with res := true }.add c.nfp)
        | _ => some ({ st3 with res := true }.add c.nfp)) = some st0 ∧ QEq st0 st5 ∧ QEq st5 st' ∧
        cs' = rest ∧ (c.tail = true → bufsDone cx st5 = true) := by
    rcases hs2 with ⟨f, a, r, rfl⟩ | ⟨cv, f, a, rfl⟩ <;>
    · simp only at hc
      split at hc
      · cases hc
      split at hc
      · cases hc
      next st3 h3 =>
      exact ⟨st3, h3, call_tail _ hc⟩
  obtain ⟨st3, h3, st0, st5, h0, q05, q5, rfl, hd⟩ := key
  obtain ⟨b0, c0, r0⟩ := call_st0 h0
  have hB5 := (((((hb.trans (fireH_bq h2)).trans (BQ.of_qeq (qeq_add _ _))).trans (fireH_bq h3)).trans
    (bq_res b0 c0 fun _ => r0)).trans (BQ.of_qeq q05))
  simp only [List.append_nil, List.nil_append] at hB5
  exact look_call_of hm hs2 hB5 q5 fun ht => ⟨htr' ht, hd ht⟩

theorem look_ite {h : List LHint} {c bdest sfp : Cell} {zero : List PStmt} {hasElse : Bool}
    {edest one : Cell} {nonzero : List PStmt} (hz : LL cx σ zero) (hn : LL cx σ nonzero) :
    LS cx σ (.ite h c bdest sfp zero hasElse edest one nonzero) := by
  intro pos exit cs st st' cs' hc hns
  simp only [chkS] at hc
  split at hc
  · cases hc
  split at hc
  · next st1 cv z n rest h1 =>
    split at hc
    · next st2 h2 =>
      split at hc
      · cases hc
      obtain ⟨as, rfl, hb⟩ := drain_bq h1
      have hcs : ctrlSplit (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) = some (.ite cv z n, rest) := by
        rw [ctrlSplit_atoms]; rfl
      have hb00 : BQ cx.locs cx.pk st (st2.add bdest) (IW.bufsOf (hintsAt cx pos)) (bufHints (atomsEv as)) := by
        simpa using (hb.trans (fireH_bq h2)).qeq_right (qeq_add _ _)
      have hb0 : BQ cx.locs cx.pk st (st2.add bdest).fresh (IW.bufsOf (hintsAt cx pos)) (bufHints (atomsEv as)) :=
        hb00.qeq_right (qeq_fresh _)
      have hns1 : NS (walk σ (Stmt.ite cv z n :: rest)) := by rw [walk_atoms, ns_pre] at hns; exact hns
      have hw1 : walk1 σ (.ite cv z n) = (if σ cv = 0 then walk σ z else walk σ n).pre [.inK cv] := by
        rw [walk1]
      have hwf : ∀ E, (if σ cv = 0 then walk σ z else walk σ n) = .fall E →
          walk1 σ (.ite cv z n) = .fall (.inK cv :: E) := fun E hE => by rw [hw1, hE]; rfl
      have hnsb : NS (if σ cv = 0 then walk σ z else walk σ n) := by
        have := ns_head hns1; rw [hw1, ns_pre] at this; exact this
      have hwalk : ∀ E, (if σ cv = 0 then walk σ z else walk σ n) = .fall E →
          walk σ (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) = (walk σ rest).pre (atomsEv as ++ .inK cv :: E) := by
        intro E hE
        rw [walk_atoms, walk_fall_cons (e := .inK cv :: E) (by rw [hw1, hE]; rfl), pre_pre]
      have hwret : ∀ E vs, (if σ cv = 0 then walk σ z else walk σ n) = .ret E vs →
          walk σ (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) = .ret (atomsEv as ++ .inK cv :: E) vs := by
        intro E vs hE
        rw [walk_atoms, walk_cons, hw1, hE]
        simp [Out.pre, Out.seq]
      split at hc
      · next stZ hZ =>
        cases hasElse
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc
          split at hc
          · cases hc
          next hne =>
          split at hc
          · cases hc
          next hsZ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hsZ
          simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at hne
          subst hne
          by_cases hcv : σ cv = 0
          · simp only [hcv, ↓reduceIte] at hnsb hwalk hwret hwf
            have eo : opsS σ (.ite h c bdest sfp zero false edest one nonzero)
                (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest) =
                (setJump + (opsL σ zero z).1 + (if false && (opsL σ zero z).2 then setJump else 0), rest,
                  (opsL σ zero z).2) := by simp only [opsS, hcs, hcv, ↓reduceIte]
            have ep : pbS cx σ (.ite h c bdest sfp zero false edest one nonzero)
                (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest) pos =
                bufsAt cx pos ++ pbL cx σ zero z (pos + 2) := by simp only [pbS, hcs, hcv, ↓reduceIte]
            rw [eo, ep]
            obtain ⟨hzf, hzr⟩ := hz _ 0 z _ stZ hZ hnsb
            refine ⟨fun hf => ?_, fun hf => ?_⟩
            · obtain ⟨E, hE, hbz⟩ := hzf hf
              refine ⟨rfl, sels_tail σ (hwf E hE), _, hwalk E hE, ?_⟩
              rw [bufHints_append, bufHints_inK_cons]
              simpa using (hb0.trans hbz).trans (bq_join (ws := [stZ, (st2.add bdest).fresh]) hsZ List.mem_cons_self)
            · obtain ⟨E, vs, hE, hcz⟩ := hzr hf
              refine ⟨_, vs, hwret E vs hE, ?_⟩
              rw [bufHints_append, bufHints_inK_cons]
              exact hb0.close hcz
          · simp only [hcv, ↓reduceIte] at hnsb hwalk hwret hwf
            have eo : opsS σ (.ite h c bdest sfp zero false edest one nonzero)
                (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest) = (setJump, rest, true) := by
              simp only [opsS, hcs, hcv, ↓reduceIte, Bool.false_eq_true]
            have ep : pbS cx σ (.ite h c bdest sfp zero false edest one nonzero)
                (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest) pos = bufsAt cx pos := by
              simp only [pbS, hcs, hcv, ↓reduceIte, Bool.false_eq_true]
            rw [eo, ep]
            refine ⟨fun _ => ⟨rfl, sels_tail σ (hwf [] (by rw [walk])), _, hwalk [] (by rw [walk]), ?_⟩,
              fun hf => by simp at hf⟩
            simpa [bufHints_append] using hb00.trans (bq_base (cx := cx))
        · simp only [↓reduceIte] at hc
          split at hc
          · cases hc
          split at hc
          · next stN hN =>
            split at hc
            · cases hc
            next hsZ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hsZ
            by_cases hcv : σ cv = 0
            · simp only [hcv, ↓reduceIte] at hnsb hwalk hwret hwf
              have eo : opsS σ (.ite h c bdest sfp zero true edest one nonzero)
                  (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) =
                  (setJump + (opsL σ zero z).1 + (if true && (opsL σ zero z).2 then setJump else 0), rest,
                    (opsL σ zero z).2) := by simp only [opsS, hcs, hcv, ↓reduceIte]
              have ep : pbS cx σ (.ite h c bdest sfp zero true edest one nonzero)
                  (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) pos =
                  bufsAt cx pos ++ pbL cx σ zero z (pos + 2) := by simp only [pbS, hcs, hcv, ↓reduceIte]
              rw [eo, ep]
              obtain ⟨hzf, hzr⟩ := hz _ 0 z _ stZ hZ hnsb
              refine ⟨fun hf => ?_, fun hf => ?_⟩
              · obtain ⟨E, hE, hbz⟩ := hzf hf
                refine ⟨rfl, sels_tail σ (hwf E hE), _, hwalk E hE, ?_⟩
                rw [bufHints_append, bufHints_inK_cons]
                have := ((hb0.trans hbz).qeq_right (qeq_add _ _)).trans
                  (bq_join (ws := [stZ.add edest, stN]) hsZ.1 List.mem_cons_self)
                simpa using this
              · obtain ⟨E, vs, hE, hcz⟩ := hzr hf
                refine ⟨_, vs, hwret E vs hE, ?_⟩
                rw [bufHints_append, bufHints_inK_cons]
                exact hb0.close hcz
            · simp only [hcv, ↓reduceIte] at hnsb hwalk hwret hwf
              have eo : opsS σ (.ite h c bdest sfp zero true edest one nonzero)
                  (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) =
                  (setJump + (opsL σ nonzero n).1, rest, (opsL σ nonzero n).2) := by
                simp only [opsS, hcs, hcv, ↓reduceIte]
              have ep : pbS cx σ (.ite h c bdest sfp zero true edest one nonzero)
                  (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) pos =
                  bufsAt cx pos ++ pbL cx σ nonzero n (elseAt pos zero true) := by
                simp only [pbS, hcs, hcv, ↓reduceIte]
              rw [eo, ep]
              have hN' : chkL cx nonzero (elseAt pos zero true) 0 n (st2.add bdest).fresh = some stN := by
                simpa [elseAt] using hN
              obtain ⟨hnf, hnr⟩ := hn _ 0 n _ stN hN' hnsb
              refine ⟨fun hf => ?_, fun hf => ?_⟩
              · obtain ⟨E, hE, hbn⟩ := hnf hf
                refine ⟨rfl, sels_tail σ (hwf E hE), _, hwalk E hE, ?_⟩
                rw [bufHints_append, bufHints_inK_cons]
                have := (hb0.trans hbn).trans
                  (bq_join (ws := [stZ.add edest, stN]) hsZ.2 (List.mem_cons_of_mem _ List.mem_cons_self))
                simpa using this
              · obtain ⟨E, vs, hE, hcn⟩ := hnr hf
                refine ⟨_, vs, hwret E vs hE, ?_⟩
                rw [bufHints_append, bufHints_inK_cons]
                exact hb0.close hcn
          · cases hc
      · cases hc
    · cases hc
  · cases hc

theorem look_armsNil (xv : V) : LA cx σ xv [] := by
  intro arms pos j n more base ws h hns
  cases arms with
  | nil => simp [walkArms, NS] at hns
  | cons a as => simp [chkArms] at h

theorem look_armsCons {xv : V} {pa : List PStmt} {pas : List (List PStmt)} (hpa : LL cx σ pa)
    (hpas : LA cx σ xv pas) : LA cx σ xv (pa :: pas) := by
  intro arms pos j n more base ws h hns
  cases arms with
  | nil => simp [chkArms] at h
  | cons a as =>
      simp only [chkArms] at h
      split at h
      · next w hw =>
        split at h
        · next ws' hws =>
          simp only [Option.some.injEq] at h
          subst h
          by_cases hx : σ xv = ofK (addressOfIndex j)
          · have e1 : walkArms σ xv j (a :: as) = walk σ a := by simp [walkArms, hx]
            have e2 : opsArms σ xv (pa :: pas) (a :: as) j = opsL σ pa a := by simp [opsArms, hx]
            have e3 : pbArms cx σ xv (pa :: pas) (a :: as) j pos = pbL cx σ pa a pos := by simp [pbArms, hx]
            rw [e1] at hns ⊢
            rw [e2, e3]
            obtain ⟨hf, hr⟩ := hpa pos _ a _ w hw hns
            exact ⟨fun h => by obtain ⟨E, hE, hb⟩ := hf h; exact ⟨w, by simp, E, hE, hb⟩, hr⟩
          · have e1 : walkArms σ xv j (a :: as) = walkArms σ xv (j + 1) as := by simp [walkArms, hx]
            have e2 : opsArms σ xv (pa :: pas) (a :: as) j = opsArms σ xv pas as (j + 1) := by
              simp [opsArms, hx]
            have e3 : pbArms cx σ xv (pa :: pas) (a :: as) j pos =
                pbArms cx σ xv pas as (j + 1) (pos + blockSize pa) := by simp [pbArms, hx]
            rw [e1] at hns ⊢
            rw [e2, e3]
            obtain ⟨hf, hr⟩ := hpas as _ (j + 1) n more base ws' hws hns
            exact ⟨fun h => by
              obtain ⟨w', hw', E, hE, hb⟩ := hf h
              exact ⟨w', List.mem_cons_of_mem _ hw', E, hE, hb⟩, hr⟩
        · cases h
      · cases h

theorem look_stagesNil : LSt cx σ [] := by
  intro pos cms st st' cs' h hns
  simp only [chkStages, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun _ => ⟨by simp, fun v hv => hv, [], by rw [pre_nil],
    by simpa [pbStages] using BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (QEq.refl st)⟩,
    fun h => by simp [opsStages] at h⟩

theorem look_stagesCons {pas : List (List PStmt)} {sts : List (List (List PStmt))}
    (har : ∀ xv, LA cx σ xv pas) (hsts : LSt cx σ sts) : LSt cx σ (pas :: sts) := by
  intro pos cms st st' cs' h hns
  match cms, h with
  | .match_ xv arms :: cms0, h =>
    simp only [chkStages] at h
    split at h
    · cases h
    split at h
    · next ws hws =>
      split at h
      · cases h
      next hall =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hall
      have hw1 : walk1 σ (.match_ xv arms) = walkArms σ xv 0 arms := by rw [walk1]
      have hns0 : NS (walkArms σ xv 0 arms) := by rw [← hw1]; exact ns_head hns
      obtain ⟨haf, har'⟩ := har xv arms pos 0 arms.length (!sts.isEmpty) st ws hws hns0
      have et : (Stmt.match_ xv arms :: cms0).take (pas :: sts).length =
          .match_ xv arms :: cms0.take sts.length := by simp
      have ed : (Stmt.match_ xv arms :: cms0).drop (pas :: sts).length = cms0.drop sts.length := by simp
      rw [et, ed]
      by_cases hf : (opsArms σ xv pas arms 0).2 = true
      · obtain ⟨w, hw, E1, hE1, hb1⟩ := haf hf
        have hbj : BQ cx.locs cx.pk st (joinAll st ws) (pbArms cx σ xv pas arms 0 pos) (bufHints E1) := by
          simpa using ((BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (qeq_fresh st)).trans hb1).trans
            (bq_join (hall w hw) hw)
        have hwc : walk σ (Stmt.match_ xv arms :: cms0) = (walk σ cms0).pre E1 := walk_fall_cons (hw1.trans hE1)
        have hns1 : NS (walk σ cms0) := by rw [hwc, ns_pre] at hns; exact hns
        obtain ⟨hsf, hsr⟩ := hsts (pos + armsSize pas) cms0 (joinAll st ws) st' cs' h hns1
        have eo : opsStages σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length) =
            ((opsArms σ xv pas arms 0).1 + (opsStages σ sts (cms0.take sts.length)).1,
              (opsStages σ sts (cms0.take sts.length)).2) := by simp [opsStages, hf]
        have ep : pbStages cx σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length) pos =
            pbArms cx σ xv pas arms 0 pos ++ pbStages cx σ sts (cms0.take sts.length) (pos + armsSize pas) := by
          simp [pbStages, hf]
        rw [eo, ep]
        refine ⟨fun h2 => ?_, fun h2 => ?_⟩
        · obtain ⟨hcs', hs2, E2, hE2, hb2⟩ := hsf h2
          refine ⟨hcs', fun v hv => ?_, E1 ++ E2, by rw [hwc, hE2, pre_pre], ?_⟩
          · rw [pathSels_fall_cons σ (hw1.trans hE1)]
            exact List.mem_append_right _ (hs2 v hv)
          rw [bufHints_append]
          exact hbj.trans hb2
        · obtain ⟨E2, vs, hE2, hc2⟩ := hsr h2
          refine ⟨E1 ++ E2, vs, by rw [hwc, hE2]; rfl, ?_⟩
          rw [bufHints_append]
          exact hbj.close hc2
      · have hf' : (opsArms σ xv pas arms 0).2 = false := by simpa using hf
        have eo : (opsStages σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length)).2 = false := by
          simp [opsStages, hf']
        have ep : pbStages cx σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length) pos =
            pbArms cx σ xv pas arms 0 pos := by simp [pbStages, hf']
        rw [eo, ep]
        obtain ⟨E1, vs, hE1, hc1⟩ := har' hf'
        refine ⟨fun h => by simp at h, fun _ => ⟨E1, vs, by rw [walk_cons, hw1, hE1]; rfl, ?_⟩⟩
        exact (BQ.of_qeq (locs := cx.locs) (pk := cx.pk) (qeq_fresh st)).close hc1 |> fun h => by simpa using h
    · cases h
  | [], h => simp [chkStages] at h
  | .atom _ :: _, h => simp [chkStages] at h
  | .ite .. :: _, h => simp [chkStages] at h
  | .call .. :: _, h => simp [chkStages] at h
  | .callIf .. :: _, h => simp [chkStages] at h
  | .dispatch .. :: _, h => simp [chkStages] at h
  | .ret _ :: _, h => simp [chkStages] at h

theorem look_chain {h : List LHint} {join x entry one sfp : Cell} {firsts : List ℕ}
    {stages : List (List (List PStmt))} (hst : LSt cx σ stages) :
    LS cx σ (.chain h join x entry one sfp firsts stages) := by
  intro pos exit cs st st' cs' hc hns
  simp only [chkS] at hc
  split at hc
  · cases hc
  split at hc
  · next st1 xv arms rest h1 =>
    split at hc
    · next st2 h2 =>
      split at hc
      · cases hc
      obtain ⟨as, rfl, hb⟩ := drain_bq h1
      have hcs : ctrlSplit (as.map Stmt.atom ++ Stmt.match_ xv arms :: rest) = some (.match_ xv arms, rest) := by
        rw [ctrlSplit_atoms]; rfl
      have hb0 : BQ cx.locs cx.pk st ((st2.add join).add entry) (IW.bufsOf (hintsAt cx pos))
          (bufHints (atomsEv as)) := by
        simpa using ((hb.trans (fireH_bq h2)).qeq_right (qeq_add _ _)).qeq_right (qeq_add _ _)
      have hns1 : NS (walk σ (Stmt.match_ xv arms :: rest)) := by rw [walk_atoms, ns_pre] at hns; exact hns
      obtain ⟨hsf, hsr⟩ := hst (pos + 3) _ _ st' cs' hc hns1
      have eo : opsS σ (.chain h join x entry one sfp firsts stages) (as.map Stmt.atom ++ Stmt.match_ xv arms :: rest) =
          (chainHead + (opsStages σ stages ((Stmt.match_ xv arms :: rest).take stages.length)).1,
            (Stmt.match_ xv arms :: rest).drop stages.length,
            (opsStages σ stages ((Stmt.match_ xv arms :: rest).take stages.length)).2) := by
        simp only [opsS, hcs]
      have ep : pbS cx σ (.chain h join x entry one sfp firsts stages)
          (as.map Stmt.atom ++ Stmt.match_ xv arms :: rest) pos =
          bufsAt cx pos ++ pbStages cx σ stages ((Stmt.match_ xv arms :: rest).take stages.length) (pos + 3) := by
        simp only [pbS, hcs]
      rw [eo, ep]
      refine ⟨fun hf => ?_, fun hf => ?_⟩
      · obtain ⟨hcs', hs2, E, hE, hb2⟩ := hsf hf
        refine ⟨by rw [hcs'], fun v hv => by rw [pathSels_atoms]; exact hs2 v hv, atomsEv as ++ E,
          by rw [walk_atoms, hE, pre_pre], ?_⟩
        rw [bufHints_append]
        exact hb0.trans hb2
      · obtain ⟨E, vs, hE, hc2⟩ := hsr hf
        refine ⟨atomsEv as ++ E, vs, by rw [walk_atoms, hE]; rfl, ?_⟩
        rw [bufHints_append]
        exact hb0.close hc2
    · cases hc
  · cases hc

mutual
/-- **The lookahead through a placed statement.** -/
theorem look_stmt : ∀ s : PStmt, LS cx σ s
  | .op h o => look_op h o
  | .ite _ _ _ _ zero _ _ _ nonzero => look_ite (look_block zero) (look_block nonzero)
  | .chain _ _ _ _ _ _ _ stages => look_chain (look_stages stages)
  | .call h c => look_call h c
  | .loopNext h callee nfp entry oc one args consts => look_loopNext h callee nfp entry oc one args consts
  | .dispatch h callees nfp joinCell x entry one first args rets =>
      look_dispatch h callees nfp joinCell x entry one first args rets
  | .ret h one => look_ret h one
  | .halt h one dest => look_halt h one dest

/-- **The lookahead through a placed block.** -/
theorem look_block : ∀ ps : List PStmt, LL cx σ ps
  | [] => look_nil
  | s :: ss => look_cons (look_stmt s) (look_block ss)

/-- The lookahead through a chain's stages. -/
theorem look_stages : ∀ sts : List (List (List PStmt)), LSt cx σ sts
  | [] => look_stagesNil
  | st :: sts => look_stagesCons (fun xv => look_arms st xv) (look_stages sts)

/-- The lookahead through a stage's arms. -/
theorem look_arms : ∀ (pas : List (List PStmt)) (xv : V), LA cx σ xv pas
  | [], xv => look_armsNil xv
  | pa :: pas, xv => look_armsCons (look_block pa) (look_arms pas xv)
end

/-- **The `HeapBuf` hints of a returning path pair with its `HeapBuf` atoms**, from a state with
empty queues. -/
theorem bufs_pair {ps : List PStmt} {cs : List Stmt} {st st' : MSt} {es : List Ev} {vs : List V}
    (h : chkL cx ps 0 0 cs st = some st') (hw : walk σ cs = .ret es vs) (hb : st.bq = []) (hc : st.cq = []) :
    (opsL σ ps cs).2 = false ∧ List.Forall₂ (PR cx.locs cx.pk) (pbL cx σ ps cs 0) (bufHints es) := by
  obtain ⟨hf, hr⟩ := look_block ps 0 0 cs st st' h (by rw [hw]; trivial)
  cases ho : (opsL σ ps cs).2
  · obtain ⟨E, vs', hE, hq⟩ := hr ho
    rw [hw] at hE
    cases hE
    have := hq.1
    rw [hb, hc] at this
    exact ⟨rfl, by simpa using this⟩
  · obtain ⟨E, hE⟩ := hf ho
    rw [hw] at hE
    cases hE.1

end Look

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.bufs_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.bufs_pair
