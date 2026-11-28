/-
  LeanVM.Compiler.Complete.ExecFire

  The hints at an instruction fire on the track: each finds what the executor needs (`HintAt`),
  from the check's state (its inputs), D/E (the words of witness and computed hints), C (the
  `HeapBuf` reservations) and (a) (heap bits a `log2Ceil` reads).
-/

module

public import LeanVM.Compiler.Complete.ExecOp
public import LeanVM.Compiler.ModedHint

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## Hints on a track -/

theorem hintOf_exec (rh : RHint) : LeanVM.Compiler.HintOf (.resolved rh) (execHint rh) := by
  cases rh <;> constructor

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem hintAt_grows {C : LeanVM.Prover.Exec.Ctx} {M : ℕ → E} {U fp : ℕ} {a a' : Track} {h : XHint}
    (hh : HintAt C M U fp a h a') : LeanVM.Compiler.Grows a a' := by
  intro c hc
  cases h <;> simp only [HintAt] at hh
  all_goals first
    | (obtain ⟨-, rfl⟩ := hh; first | exact hc | exact Or.inl hc)
    | (obtain ⟨_, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, _, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, -, rfl⟩ := hh; exact Or.inl hc)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A hint keeps the cursors but a witness's, which moves one entry on. -/
theorem hintAt_cur {C : LeanVM.Prover.Exec.Ctx} {M : ℕ → E} {U fp : ℕ} {a a' : Track} {h : XHint}
    (hh : HintAt C M U fp a h a') :
    ∀ s, a'.cur s = a.cur s + (match h with
      | .witnessStack name _ _ => if s = name then 1 else 0
      | .witnessHeap name _ _ _ => if s = name then 1 else 0
      | _ => 0) := by
  intro s
  cases h <;> simp only [HintAt] at hh
  case witnessStack name base len =>
    obtain ⟨_, -, -, -, -, rfl⟩ := hh
    by_cases e : s = name
    · subst e; simp [Track.addRun, Track.add, Track.pop]
    · simp [Track.addRun, Track.add, Track.pop, e]
  case witnessHeap name ptr lo len =>
    obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh
    by_cases e : s = name
    · subst e; simp [Track.addRun, Track.add, Track.pop]
    · simp [Track.addRun, Track.add, Track.pop, e]
  all_goals first
    | (obtain ⟨-, rfl⟩ := hh; rfl)
    | (obtain ⟨_, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨_, _, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, -, rfl⟩ := hh; rfl)

/-! ## Lists -/

theorem bases_get : ∀ (b : ℕ) (ss : List ℕ) (k : ℕ), k < ss.length →
    (bases b ss)[k]? = some (b + (ss.take k).sum)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | b, s :: ss, 0, _ => by simp [bases]
  | b, s :: ss, k + 1, h => by
      simp only [bases, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [bases_get (b + s) ss k (by simpa using h)]
      simp [Nat.add_assoc]

theorem sum_take_add (l : List ℕ) (m n : ℕ) :
    (l.take (m + n)).sum = (l.take m).sum + ((l.drop m).take n).sum := by
  rw [← List.sum_append, List.take_add]

/-- The `j`-th core hint queued by atoms, and the atoms before it. -/
theorem split_q : ∀ (as : List Atom) (j : ℕ), j < (as.flatMap qOf).length →
    ∃ pre ch post, as = pre ++ .hint ch :: post ∧ pre.flatMap qOf = (as.flatMap qOf).take j ∧
      (as.flatMap qOf)[j]? = some ch ∧ isHeapBufB ch = false
  | [], j, h => by simp at h
  | a :: as, j, h => by
      by_cases ha : qOf a = []
      · have h' : j < (as.flatMap qOf).length := by simpa [ha] using h
        obtain ⟨pre, ch, post, e1, e2, e3, e4⟩ := split_q as j h'
        refine ⟨a :: pre, ch, post, by rw [e1]; rfl, ?_, by simpa [ha] using e3, e4⟩
        simp [ha, e2]
      · obtain ⟨g, hg, hb⟩ : ∃ g, a = .hint g ∧ isHeapBufB g = false := by
          cases a with
          | hint g => refine ⟨g, rfl, ?_⟩; simp only [qOf] at ha; split at ha <;> simp_all
          | _ => simp [qOf] at ha
        subst hg
        have hq : qOf (.hint g) = [g] := by simp [qOf, hb]
        cases j with
        | zero => exact ⟨[], g, as, by simp, by simp, by simp [hq], hb⟩
        | succ j =>
            have h' : j < (as.flatMap qOf).length := by
              simp only [List.flatMap_cons, hq, List.length_append, List.length_singleton] at h; omega
            obtain ⟨pre, ch, post, e1, e2, e3, e4⟩ := split_q as j h'
            refine ⟨.hint g :: pre, ch, post, by rw [e1]; rfl, ?_, by simpa [hq] using e3, e4⟩
            simp [hq, e2]

theorem atom_pops_qOf (rd : Reader) (σ : Val) (a : Atom) :
    Atom.pops rd σ a = (qOf a).flatMap (Hint.pops rd σ) := by
  cases a with
  | hint g => cases hb : isHeapBufB g <;> cases g <;> simp_all [qOf, Atom.pops, Hint.pops, isHeapBufB]
  | _ => rfl

theorem flatMap_pops_qOf (rd : Reader) (σ : Val) (as : List Atom) :
    as.flatMap (Atom.pops rd σ) = (as.flatMap qOf).flatMap (Hint.pops rd σ) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [atom_pops_qOf, ih]

/-! ## `fire` -/

/-- **What `fire` checked.** -/
theorem fire_spec {cx : MCx} {st st2 : MSt} {hs : List LHint} (h : fire cx st hs = some st2) :
    ∃ st1, hs.foldlM (lhintIn cx (st.hq.take (hs.countP isCoreHint))) st = some st1 ∧
      (st.hq.take (hs.countP isCoreHint)).length = hs.countP isCoreHint ∧
      firedOk cx hs (st.hq.take (hs.countP isCoreHint)) = true ∧
      pairBufs cx (firedSt st st1 hs) = some st2 ∧
      (st.res = false ∨ hs.filterMap bufHint? = []) := by
  unfold fire at h
  split at h
  · cases h
  · next hres =>
    dsimp only at h
    split at h
    · next st1 hf =>
      split at h
      · next hok =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        refine ⟨st1, hf, hok.1.1, hok.2, h, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          List.isEmpty_eq_false_iff, ne_eq, not_and] at hres
        cases hr : st.res
        · exact Or.inl rfl
        · exact Or.inr (by by_contra hne; exact absurd (hres hr) (by simpa using hne))
      · cases h
    · cases h

theorem pairQ_len {locs : VMap Loc} : ∀ {bq : List RHint} {cq : List Core.Hint} {q},
    pairQ locs bq cq = some q → bq.length + q.2.length = cq.length + q.1.length
  | [], _, q, h => by simp [pairQ] at h; subst h; simp
  | _ :: _, [], q, h => by simp [pairQ] at h; subst h; simp
  | rh :: bq, ch :: cq, q, h => by
      simp only [pairQ] at h
      split at h
      · have := pairQ_len h; simp; omega
      · cases h

theorem pairBufs_eq {cx : MCx} {st st' : MSt} (h : pairBufs cx st = some st') :
    st'.S = st.S ∧ st'.H = st.H ∧ st'.ones = st.ones ∧ st'.hq = st.hq ∧ st'.cur = st.cur ∧
      st.bq.length + st'.cq.length = st.cq.length + st'.bq.length := by
  unfold pairBufs at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl, pairQ_len hq⟩

/-- Two check states with the same queues and atom. -/
def SameQ (st st' : MSt) : Prop := st'.hq = st.hq ∧ st'.cur = st.cur ∧ st'.bq = st.bq ∧ st'.cq = st.cq

theorem SameQ.trans {st st' st'' : MSt} (h : SameQ st st') (h' : SameQ st' st'') : SameQ st st'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem sameQ_refl (st : MSt) : SameQ st st := ⟨rfl, rfl, rfl, rfl⟩

theorem sameQ_add (st : MSt) (c : ℕ) : SameQ st (st.add c) := ⟨rfl, rfl, rfl, rfl⟩

theorem sameQ_res (st : MSt) (b : Bool) (c : ℕ) : SameQ st ({ st with res := b }.add c) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sameQ_foldAdd (b : ℕ) : ∀ (l : List ℕ) (st : MSt), SameQ st (l.foldl (fun st k => st.add (b + k)) st)
  | [], st => sameQ_refl st
  | k :: l, st => (sameQ_add st (b + k)).trans (sameQ_foldAdd b l _)

theorem sameQ_foldAddH (o lo : ℕ) :
    ∀ (l : List ℕ) (st : MSt), SameQ st (l.foldl (fun st k => st.addH o (lo + k)) st)
  | [], st => sameQ_refl st
  | k :: l, st => (show SameQ st (st.addH o (lo + k)) from ⟨rfl, rfl, rfl, rfl⟩).trans
      (sameQ_foldAddH o lo l _)

theorem sameQ_addRun (st : MSt) (b len : ℕ) : SameQ st (st.addRun b len) := sameQ_foldAdd b _ st

theorem sameQ_addHRun (st : MSt) (o lo len : ℕ) : SameQ st (st.addHRun o lo len) :=
  sameQ_foldAddH o lo _ st

theorem sameQ_destIn {st st' : MSt} {d : BitsDest} {pos len : ℕ} (h : destIn st d pos len = some st') :
    SameQ st st' := by
  cases d with
  | stack base => cases h; exact sameQ_addRun _ _ _
  | heap ptr =>
      simp only [destIn] at h
      split at h
      · cases h; exact sameQ_addHRun _ _ _ _
      · cases h

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem lhintIn_keeps {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {lh : LHint}
    (h : lhintIn cx fired st lh = some st') : SameQ st st' := by
  cases lh with
  | nextFrameAddress => cases h; exact sameQ_refl _
  | allocLoopFrames ptr f count tail =>
      cases count <;> simp only [lhintIn] at h
      · cases h; exact sameQ_res _ _ _
      · obtain ⟨-, rfl⟩ := need_some h; exact sameQ_res _ _ _
  | allocFrame => cases h; exact sameQ_res _ _ _
  | allocFrameSel => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_res _ _ _
  | resolved rh =>
      simp only [lhintIn] at h
      cases rh <;> simp only [rhintIn] at h
      all_goals first
        | (cases h; first | exact sameQ_refl _ | exact sameQ_add _ _ | exact sameQ_addRun _ _ _)
        | (obtain ⟨-, rfl⟩ := need_some h
           first | exact sameQ_add _ _ | exact sameQ_addRun _ _ _ | exact sameQ_addHRun _ _ _ _)
        | (split at h
           · exact sameQ_destIn h
           · cases h)

theorem foldl_keeps {cx : MCx} {fired : List Core.Hint} :
    ∀ (hs : List LHint) {st st' : MSt}, hs.foldlM (lhintIn cx fired) st = some st' → SameQ st st'
  | [], st, st', h => by cases h; exact sameQ_refl _
  | lh :: hs, st, st', h => by
      rw [List.foldlM_cons] at h
      cases e : lhintIn cx fired st lh with
      | none => rw [e] at h; cases h
      | some st1 => rw [e] at h; exact (lhintIn_keeps e).trans (foldl_keeps hs h)

end
end LeanVM.Compiler.Complete
