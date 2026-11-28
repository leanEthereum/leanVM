/-
  LeanVM.Compiler.Complete.ExecIte

  The tracked walk through a runtime branch (`PStmt.ite`): its head, its jump, the way taken, the
  join.
-/

module

public import LeanVM.Compiler.Complete.ExecJoin

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-- **An event that is neither an atom nor a call entered** (a branch's condition): the walk's
invariant carries to it, on the same track, its values' cells written. -/
def EnterStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (en : List Ev) (nb nxt : ℕ) (st : MSt) (a : Track) (e : Ev),
    X.WInv en nb nxt st a → st.cur = none → en ++ [e] <+: X.es → e.call? = none → (∀ x, e ≠ .atom x) →
    (∀ v ∈ e.names, ∀ c, vcell X.pf.locs v = some c → a.W (X.fp + c)) →
    X.WInv (en ++ [e]) nb nxt st a

namespace IW

variable {X : IW}

theorem finish_cur {cx : MCx} {st st' : MSt} (h : finish cx st = some st') : st'.cur = none := by
  unfold finish at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · simp only [Option.some.injEq] at h; subst h; assumption

theorem drain_cur {cx : MCx} : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    drain cx st cs = some (st', cs') → st'.cur = none
  | st, [], st', cs', h => by
      simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨st1, h1, rfl, rfl⟩ := h
      exact finish_cur h1
  | st, s :: cs, st', cs', h => by
      cases s with
      | atom a =>
          simp only [drain] at h
          split at h
          · exact drain_cur h
          · cases h
      | _ =>
          simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨st1, h1, rfl, rfl⟩ := h
          exact finish_cur h1

theorem cur_foldl {α : Type} (f : MSt → α → MSt) (hf : ∀ st x, (f st x).cur = st.cur) :
    ∀ (l : List α) (st : MSt), (l.foldl f st).cur = st.cur
  | [], _ => rfl
  | x :: l, st => (cur_foldl f hf l _).trans (hf st x)

theorem cur_addRun (st : MSt) (b len : ℕ) : (st.addRun b len).cur = st.cur := by
  unfold MSt.addRun; exact cur_foldl (fun st k => st.add (b + k)) (fun _ _ => rfl) _ _

theorem cur_addHRun (st : MSt) (o lo len : ℕ) : (st.addHRun o lo len).cur = st.cur := by
  unfold MSt.addHRun; exact cur_foldl (fun st k => st.addH o (lo + k)) (fun _ _ => rfl) _ _

theorem cur_lhintIn {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {lh : LHint}
    (h : lhintIn cx fired st lh = some st') : st'.cur = st.cur := by
  cases lh with
  | nextFrameAddress => simp only [lhintIn, Option.some.injEq] at h; subst h; rfl
  | allocLoopFrames ptr _ count _ =>
      simp only [lhintIn] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · obtain ⟨-, rfl⟩ := need_some h; rfl
  | allocFrame ptr _ => simp only [lhintIn, Option.some.injEq] at h; subst h; rfl
  | allocFrameSel ptr sel _ =>
      simp only [lhintIn] at h
      obtain ⟨-, rfl⟩ := need_some h; rfl
  | resolved rh =>
      simp only [lhintIn] at h
      cases rh with
      | frameAddress => simp only [rhintIn, Option.some.injEq] at h; subst h; rfl
      | allocFrames => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | alloc => simp only [rhintIn, Option.some.injEq] at h; subst h; rfl
      | allocDyn => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | allocSel => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | witnessStack =>
          simp only [rhintIn, Option.some.injEq] at h; subst h
          exact cur_addRun _ _ _
      | witnessHeap =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          exact cur_addHRun _ _ _ _
      | log2Ceil => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | bitDecompose value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | bitDecomposeExp value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | digitDecomposeExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | windowsExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | fieldLimbs =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          exact cur_addRun _ _ _
      | inverse => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | cellAddress => simp only [rhintIn, Option.some.injEq] at h; subst h; rfl

theorem cur_foldlM {cx : MCx} {fired : List Core.Hint} : ∀ (hs : List LHint) {st st' : MSt},
    hs.foldlM (lhintIn cx fired) st = some st' → st'.cur = st.cur
  | [], st, st', h => by simp only [List.foldlM_nil] at h; cases h; rfl
  | lh :: hs, st, st', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      exact (cur_foldlM hs h2).trans (cur_lhintIn h1)

theorem fire_cur {cx : MCx} {st st' : MSt} {hs : List LHint} (h : fire cx st hs = some st') :
    st'.cur = st.cur := by
  unfold fire at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_none h
  split at h
  · next st1 h1 =>
    split at h
    · unfold pairBufs at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨q, -, rfl⟩ := h
      show st1.cur = st.cur
      exact cur_foldlM hs h1
    · cases h
  · cases h

theorem fireH_cur {cx : MCx} {st st' : MSt} {hs : List LHint} (h : fireH cx st hs = some st') :
    st'.cur = st.cur ∧ st'.hq = [] := by
  unfold fireH at h
  obtain ⟨-, h⟩ := ite_none h
  split at h
  · next s1 h1 =>
    obtain ⟨hq, rfl⟩ := need_some h
    exact ⟨fire_cur h1, by simpa using hq⟩
  · cases h

end IW

end
end LeanVM.Compiler.Complete
