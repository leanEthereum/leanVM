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
both are there (`pairQ`), so a hint hoisted before its atom is paired later on. A tracked walk
needs the pairing when the hint fires. `pbL` lists the `HeapBuf` hints `σ`'s path through a placed
block fires, in order; `chkL_bufs`: on a block the check accepts, the hints fired and the atoms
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
def bufsAt (pos : ℕ) : List RHint := IW.bufsOf (hintsAt cx pos)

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

section Pair

variable {locs : VMap Loc}

/-- A `HeapBuf` hint placed as a core `HeapBuf` atom. -/
abbrev PR (locs : VMap Loc) (rh : RHint) (ch : Core.Hint) : Prop := hintForB locs ch rh = true

/-- `pairQ` strips pairs off the fronts. -/
theorem pairQ_iff : ∀ (x : List RHint) (y : List Core.Hint) {b : List RHint} {c : List Core.Hint},
    pairQ locs x y = some (b, c) → ∀ KF KA,
      (List.Forall₂ (PR locs) (x ++ KF) (y ++ KA) ↔ List.Forall₂ (PR locs) (b ++ KF) (c ++ KA))
  | [], y, b, c, h, KF, KA => by
      have e : pairQ locs [] y = some ([], y) := by cases y <;> simp [pairQ]
      rw [e] at h
      cases h
      exact Iff.rfl
  | rh :: bq, [], b, c, h, KF, KA => by
      have e : pairQ locs (rh :: bq) [] = some (rh :: bq, []) := by simp [pairQ]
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
def BQ (locs : VMap Loc) (st st' : MSt) (F : List RHint) (A : List Core.Hint) : Prop :=
  (∀ KF KA, List.Forall₂ (PR locs) (st'.bq ++ KF) (st'.cq ++ KA) →
    List.Forall₂ (PR locs) (st.bq ++ F ++ KF) (st.cq ++ A ++ KA)) ∧
  (st.res = true → F = [] ∧ st'.res = true)

/-- **The queues of `st` pair up exactly with `F` and `A`.** -/
def CQ (locs : VMap Loc) (st : MSt) (F : List RHint) (A : List Core.Hint) : Prop :=
  List.Forall₂ (PR locs) (st.bq ++ F) (st.cq ++ A) ∧ (st.res = true → F = [])

/-- The same queues and reservation. -/
def QEq (st st' : MSt) : Prop := st'.bq = st.bq ∧ st'.cq = st.cq ∧ st'.res = st.res

theorem QEq.refl (st : MSt) : QEq st st := ⟨rfl, rfl, rfl⟩

theorem QEq.trans {s1 s2 s3 : MSt} (h : QEq s1 s2) (h' : QEq s2 s3) : QEq s1 s3 :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem BQ.of_qeq {st st' : MSt} (h : QEq st st') : BQ locs st st' [] [] := by
  refine ⟨fun KF KA hk => ?_, fun hr => ⟨rfl, h.2.2 ▸ hr⟩⟩
  rw [h.1, h.2.1] at hk
  simpa using hk

theorem BQ.trans {s1 s2 s3 : MSt} {F1 F2 : List RHint} {A1 A2 : List Core.Hint}
    (h : BQ locs s1 s2 F1 A1) (h' : BQ locs s2 s3 F2 A2) : BQ locs s1 s3 (F1 ++ F2) (A1 ++ A2) := by
  refine ⟨fun KF KA hk => ?_, fun hr => ?_⟩
  · have := h.1 (F2 ++ KF) (A2 ++ KA) (by simpa using h'.1 KF KA hk)
    simpa using this
  · obtain ⟨e1, r2⟩ := h.2 hr
    obtain ⟨e2, r3⟩ := h'.2 r2
    exact ⟨by simp [e1, e2], r3⟩

theorem BQ.close {s1 s2 : MSt} {F1 F2 : List RHint} {A1 A2 : List Core.Hint}
    (h : BQ locs s1 s2 F1 A1) (h' : CQ locs s2 F2 A2) : CQ locs s1 (F1 ++ F2) (A1 ++ A2) := by
  refine ⟨?_, fun hr => ?_⟩
  · have := h.1 F2 A2 h'.1
    simpa using this
  · obtain ⟨e1, r2⟩ := h.2 hr
    simp [e1, h'.2 r2]

theorem BQ.qeq_left {s0 s1 s2 : MSt} {F : List RHint} {A : List Core.Hint} (h0 : QEq s0 s1)
    (h : BQ locs s1 s2 F A) : BQ locs s0 s2 F A := by
  simpa using (BQ.of_qeq (locs := locs) h0).trans h

theorem BQ.qeq_right {s0 s1 s2 : MSt} {F : List RHint} {A : List Core.Hint} (h : BQ locs s0 s1 F A)
    (h1 : QEq s1 s2) : BQ locs s0 s2 F A := by
  simpa using h.trans (BQ.of_qeq (locs := locs) h1)

theorem CQ.qeq_left {s0 s1 : MSt} {F : List RHint} {A : List Core.Hint} (h0 : QEq s0 s1)
    (h : CQ locs s1 F A) : CQ locs s0 F A := by
  simpa using (BQ.of_qeq (locs := locs) h0).close h

/-- Hints firing: the queues pair beyond the `HeapBuf` hints among them. -/
theorem BQ.of_pair {st st' : MSt} {F : List RHint} (h : pairQ locs (st.bq ++ F) st.cq = some (st'.bq, st'.cq))
    (hr : st.res = true → F = [] ∧ st'.res = true) : BQ locs st st' F [] := by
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

theorem bufHints_append (a b : List Ev) : bufHints (a ++ b) = bufHints a ++ bufHints b := by
  simp [bufHints, List.filterMap_append]

theorem bufHints_cons (e : Ev) (b : List Ev) : bufHints (e :: b) = bufHints [e] ++ bufHints b := by
  rw [← bufHints_append]; rfl

/-- Passing one atom: finished, then entered. -/
theorem bq_pass {st st1 : MSt} {a : Atom} (h : finish cx st = some st1) :
    BQ cx.locs st (enter st1 a) [] (bufHints [.atom a]) := by
  have hq := qeq_finish h
  refine ⟨fun KF KA hk => ?_, fun hr => ⟨rfl, ?_⟩⟩
  · simp only [enter, queuedBuf_eq] at hk
    rw [hq.1, hq.2.1] at hk
    simpa using hk
  · simp only [enter]; rw [hq.2.2]; exact hr

/-- Atoms passed, as events. -/
abbrev atomsEv (as : List Atom) : List Ev := as.map Ev.atom

theorem drain_bq : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    drain cx st cs = some (st', cs') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs st st' [] (bufHints (atomsEv as))
  | st, [], st', cs', h => by
      simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨st1, h1, rfl, rfl⟩ := h
      exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (qeq_finish h1)⟩
  | st, s :: cs, st', cs', h => by
      cases s with
      | atom a =>
          simp only [drain] at h
          split at h
          · next st1 h1 =>
            obtain ⟨as, rfl, hb⟩ := drain_bq h
            refine ⟨a :: as, rfl, ?_⟩
            have := (bq_pass (a := a) h1).trans hb
            simpa [atomsEv, bufHints_cons (Ev.atom a)] using this
          · cases h
      | _ =>
          simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨st1, h1, rfl, rfl⟩ := h
          exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (qeq_finish h1)⟩

theorem fill_bq {k : ℕ} : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    fill cx k st cs = some (st', cs') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs st st' [] (bufHints (atomsEv as))
  | st, cs, st', cs', h => by
      unfold fill at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (QEq.refl st)⟩
      · split at h
        · next a cs0 =>
          split at h
          · next st1 h1 =>
            obtain ⟨as, rfl, hb⟩ := fill_bq h
            refine ⟨a :: as, rfl, ?_⟩
            have := (bq_pass (a := a) h1).trans hb
            simpa [atomsEv, bufHints_cons (Ev.atom a)] using this
          · cases h
        · cases h
  termination_by st cs => cs.length
  decreasing_by all_goals simp_all

theorem seekNext_bq {p : Atom → Bool} : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    seekNext cx p st cs = some (st', cs') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs st st' [] (bufHints (atomsEv as))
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
              have := (bq_pass (a := a) h1).trans hb
              simpa [atomsEv, bufHints_cons (Ev.atom a)] using this
          · cases h
      | _ => simp [seekNext] at h

theorem seek_bq {p : Atom → Bool} {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt}
    (h : seek cx p st cs = some (st', cs')) :
    ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs st st' [] (bufHints (atomsEv as)) := by
  unfold seek at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (QEq.refl st)⟩
  · exact seekNext_bq h

theorem opAt_bq {st : MSt} {o : LOp} {cs : List Stmt} {st' : MSt} {cs' : List Stmt}
    (h : opAt cx st o cs = some (st', cs')) :
    ∃ as : List Atom, cs = as.map Stmt.atom ++ cs' ∧ BQ cx.locs st st' [] (bufHints (atomsEv as)) := by
  have plain : ∀ {st'' cs''}, (opIn cx none st o).map (·, cs) = some (st'', cs'') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs'' ∧ BQ cx.locs st st'' [] (bufHints (atomsEv as)) := by
    intro st'' cs'' hp
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
    obtain ⟨s1, h1, rfl, rfl⟩ := hp
    exact ⟨[], rfl, by simpa using BQ.of_qeq (locs := cx.locs) (qeq_opIn h1)⟩
  have atom : ∀ (q : Atom → Bool) {st'' cs''}, (match seek cx q st cs with
      | some (st', cs') =>
          if st'.hq.isEmpty && decide (st'.cq.length ≤ st'.bq.length) then
            (opIn cx st'.cur st' o).map (·, cs')
          else (opIn cx none st o).map (·, cs)
      | none => (opIn cx none st o).map (·, cs)) = some (st'', cs'') →
      ∃ as : List Atom, cs = as.map Stmt.atom ++ cs'' ∧ BQ cx.locs st st'' [] (bufHints (atomsEv as)) := by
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
          have := qeq_addRun st _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
      | witnessHeap =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          have := qeq_addHRun st _ _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
      | log2Ceil => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, id⟩
      | bitDecompose value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              have := qeq_addRun st _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                have := qeq_addHRun st _ _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
              · cases h
          · cases h
      | bitDecomposeExp value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              have := qeq_addRun st _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                have := qeq_addHRun st _ _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
              · cases h
          · cases h
      | digitDecomposeExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              have := qeq_addRun st _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                have := qeq_addHRun st _ _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
              · cases h
          · cases h
      | windowsExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              have := qeq_addRun st _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                have := qeq_addHRun st _ _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
              · cases h
          · cases h
      | fieldLimbs =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          have := qeq_addRun st _ _; exact ⟨this.1, this.2.1, fun h => this.2.2 ▸ h⟩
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
    BQ cx.locs st st' (IW.bufsOf hs) [] := by
  unfold fire at h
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
          rw [hq]
        · simp only [r, Bool.true_and, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true,
            List.isEmpty_eq_false_iff, ne_eq] at hres
          simpa [IW.bufsOf] using hres
      · cases h
    · cases h

theorem fireH_bq {st st' : MSt} {hs : List LHint} (h : fireH cx st hs = some st') :
    BQ cx.locs st st' (IW.bufsOf hs) [] := by
  unfold fireH at h
  split at h
  · next s1 h1 =>
    obtain ⟨-, rfl⟩ := need_some h
    exact fire_bq h1
  · cases h

theorem stepOp_bq {st : MSt} {hs : List LHint} {o : LOp} {cs : List Stmt} {st' : MSt}
    {cs' : List Stmt} (h : stepOp cx st hs o cs = some (st', cs')) :
    ∃ as bs : List Atom, cs = as.map Stmt.atom ++ bs.map Stmt.atom ++ cs' ∧
      BQ cx.locs st st' (IW.bufsOf hs) (bufHints (atomsEv as) ++ bufHints (atomsEv bs)) := by
  unfold stepOp at h
  split at h
  · cases h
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

end
end LeanVM.Compiler.Complete
