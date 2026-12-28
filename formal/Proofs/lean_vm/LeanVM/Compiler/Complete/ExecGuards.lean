/-
  LeanVM.Compiler.Complete.ExecGuards

  `main`'s body runs tracked: past the branches at its start, the jump table slots of each group
  whose guard is not zero are written.
-/

module

public import LeanVM.Compiler.Complete.ExecFire
public import LeanVM.Compiler.Complete.ExecIteRun

/-!
# The slots that `main` writes

A body that starts as `guardsB` says writes a group's slots in its branch on the group's guard. The walk's state keeps the
slots known written (`IW.tab`), and `guards_tracked` walks the start of the body with a state that gains, at each branch,
the group's slots where its guard is not zero (`ts_iteTo`): the check's state holds every cell the branch's block writes
(`sets_has`), so the track does (`tl_sets`). Past the branches each callee finds its slots (`callTab_of`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## The cells written stay written in the check's state -/

/-- Every cell written in `st` is in `st'`. -/
def SKeeps (st st' : MSt) : Prop := ∀ c, st.has c = true → st'.has c = true

theorem SKeeps.trans {a b c : MSt} (h : SKeeps a b) (h' : SKeeps b c) : SKeeps a c := fun x hx => h' x (h x hx)

theorem sKeeps_of_eq {st st' : MSt} (h : st'.S = st.S) : SKeeps st st' := fun c hc => by
  unfold MSt.has at hc ⊢
  rwa [h]

theorem sKeeps_add (st : MSt) (c : Cell) : SKeeps st (st.add c) := fun _ h => MSt.has_add.mpr (.inr h)

theorem sKeeps_addRun (st : MSt) (b n : ℕ) : SKeeps st (st.addRun b n) := fun _ h => MSt.has_addRun.mpr (.inr h)

theorem sKeeps_addHRun (st : MSt) (p a n : ℕ) : SKeeps st (st.addHRun p a n) := sKeeps_of_eq (MSt.addHRun_S st p a n)

set_option linter.unusedTactic false in
set_option linter.extra.unreachableTactic false in
theorem sKeeps_lhintIn {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {lh : LHint}
    (h : lhintIn cx fired st lh = some st') : SKeeps st st' := by
  have hd : ∀ {d : BitsDest} {pos len : ℕ}, destIn st d pos len = some st' → SKeeps st st' := fun {d _ _} h => by
    cases d with
    | stack base => cases h; exact sKeeps_addRun _ _ _
    | heap ptr =>
        simp only [destIn] at h
        split at h
        · cases h; exact sKeeps_addHRun _ _ _ _
        · cases h
  cases lh with
  | nextFrameAddress => cases h; exact fun _ h => h
  | allocLoopFrames ptr f count tail =>
      cases count <;> simp only [lhintIn] at h
      · cases h; exact sKeeps_add _ _
      · obtain ⟨-, rfl⟩ := need_some h; exact sKeeps_add _ _
  | allocFrame => cases h; exact sKeeps_add _ _
  | allocFrameSel => obtain ⟨-, rfl⟩ := need_some h; exact sKeeps_add _ _
  | resolved rh =>
      simp only [lhintIn] at h
      cases rh <;> simp only [rhintIn] at h
      all_goals first
        | (cases h; first | exact fun _ h => h | exact sKeeps_add _ _ | exact sKeeps_addRun _ _ _)
        | (obtain ⟨-, rfl⟩ := need_some h
           first | exact sKeeps_add _ _ | exact sKeeps_addRun _ _ _ | exact sKeeps_addHRun _ _ _ _)
        | (split at h
           · exact hd h
           · cases h)

theorem sKeeps_foldlM {cx : MCx} {fired : List Core.Hint} :
    ∀ (hs : List LHint) {st st' : MSt}, hs.foldlM (lhintIn cx fired) st = some st' → SKeeps st st'
  | [], st, st', h => by cases h; exact fun _ h => h
  | lh :: hs, st, st', h => by
      rw [List.foldlM_cons] at h
      cases e : lhintIn cx fired st lh with
      | none => rw [e] at h; cases h
      | some st1 => rw [e] at h; exact (sKeeps_lhintIn e).trans (sKeeps_foldlM hs h)

theorem sKeeps_fire {cx : MCx} {st st' : MSt} {hs : List LHint} (h : fire cx st hs = some st') : SKeeps st st' := by
  obtain ⟨st1, h1, -, -, h2, -⟩ := fire_spec h
  exact (sKeeps_foldlM hs h1).trans (sKeeps_of_eq (by rw [(pairBufs_eq h2).1]; rfl))

theorem finish_S {cx : MCx} {st st' : MSt} (h : finish cx st = some st') : st'.S = st.S := by
  unfold finish at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl

theorem drain_S {cx : MCx} : ∀ {cs cs' : List Stmt} {st st' : MSt}, drain cx st cs = some (st', cs') → st'.S = st.S
  | [], _, _, _, h => by
      simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨st1, h1, rfl, -⟩ := h
      exact finish_S h1
  | s :: cs, _, st, _, h => by
      cases s with
      | atom a =>
          simp only [drain] at h
          split at h
          · next st1 h1 => exact (drain_S h).trans (finish_S h1 :)
          · cases h
      | _ =>
          simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨st1, h1, rfl, -⟩ := h
          exact finish_S h1

theorem fill_S {cx : MCx} {k : ℕ} : ∀ {cs cs' : List Stmt} {st st' : MSt}, fill cx k st cs = some (st', cs') →
    st'.S = st.S
  | [], _, _, _, h => by
      unfold fill at h
      split at h
      · cases h; rfl
      · cases h
  | s :: cs, _, st, _, h => by
      unfold fill at h
      split at h
      · cases h; rfl
      · cases s with
        | atom a =>
            simp only at h
            split at h
            · next st1 h1 => exact (fill_S h).trans (finish_S h1 :)
            · cases h
        | _ => cases h

theorem opIn_set {cx : MCx} {st st' : MSt} {o : Cell} {k : KVal} (h : opIn cx none st (.set o k) = some st') :
    SKeeps st st' ∧ st'.has o = true := by
  have key : st'.S = (st.add o).S := by
    simp only [opIn] at h
    split at h <;> (cases h; rfl)
  exact ⟨(sKeeps_add _ _).trans (sKeeps_of_eq key), sKeeps_of_eq key _ (MSt.has_add.mpr (.inl rfl))⟩

/-- A `SET` the check runs: its cell is written after it, and what was before. -/
theorem chkS_set {cx : MCx} {hs : List LHint} {o : Cell} {k : KVal} {pos : ℕ} {ex : Bool} {cs cs' : List Stmt}
    {st st' : MSt} (h : chkS cx (.op hs (.set o k)) pos ex cs st = some (st', cs')) :
    SKeeps st st' ∧ st'.has o = true := by
  simp only [chkS] at h
  split at h
  · split at h
    · cases h
    · split at h
      · next st1 h1 =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨st2, h2, rfl, -⟩ := h
        have := opIn_set h2
        exact ⟨(sKeeps_of_eq (drain_S h1)).trans this.1, this.2⟩
      · cases h
  · unfold stepOp at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · next st1 cs1 h1 =>
      split at h
      · next st2 h2 =>
        simp only [opAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨st3, h3, rfl, -⟩ := h
        have := opIn_set h3
        exact ⟨((sKeeps_of_eq (fill_S h1)).trans (sKeeps_fire h2)).trans this.1, this.2⟩
      · cases h
    · cases h

/-- **The cells a block of `SET`s writes are written after it**, and what was before. -/
theorem sets_has {cx : MCx} : ∀ {ps : List PStmt} {vs : List KVal} {c pos ex : ℕ} {cs : List Stmt} {st st' : MSt},
    setsB c ps vs = true → chkL cx ps pos ex cs st = some st' →
      SKeeps st st' ∧ ∀ i < vs.length, st'.has (c + i) = true
  | [], [], _, _, _, _, _, _, _, h => by
      simp only [chkL] at h
      split at h
      · next st1 h1 =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨sKeeps_of_eq (drain_S h1), fun _ h => nomatch h⟩
      · cases h
  | [], _ :: _, _, _, _, _, _, _, h, _ => by simp [setsB] at h
  | .op _ o :: _, [], _, _, _, _, _, _, h, _ => by cases o <;> simp [setsB] at h
  | .op _ o :: ps, v :: vs, c, _, _, _, _, _, h, hc => by
      cases o with
      | set o k =>
          simp only [setsB, Bool.and_eq_true, Nat.beq_eq] at h
          obtain ⟨rfl, -, h⟩ := h
          simp only [chkL] at hc
          split at hc
          · next st1 cs1 h1 =>
            have h1 := chkS_set h1
            have h2 := sets_has h hc
            refine ⟨h1.1.trans h2.1, fun i hi => ?_⟩
            cases i with
            | zero => exact h2.1 _ h1.2
            | succ i =>
                have := h2.2 i (by simpa using hi)
                rwa [Nat.succ_add_eq_add_succ] at this
          · cases hc
      | _ => simp [setsB] at h
  | .ite .. :: _, _, _, _, _, _, _, _, h, _ | .chain .. :: _, _, _, _, _, _, _, _, h, _
  | .call .. :: _, _, _, _, _, _, _, _, h, _ | .loopNext .. :: _, _, _, _, _, _, _, _, h, _
  | .dispatch .. :: _, _, _, _, _, _, _, _, h, _ | .ret .. :: _, _, _, _, _, _, _, _, h, _
  | .halt .. :: _, _, _, _, _, _, _, _, h, _ => by simp [setsB] at h

theorem setsB_calls {ok : Option Cell → FnId → Bool} : ∀ {ps : List PStmt} {vs : List KVal} {c : ℕ},
    setsB c ps vs = true → callsL ok ps = true
  | [], _, _, _ => rfl
  | .op _ o :: ps, [], _, h => by cases o <;> simp [setsB] at h
  | .op _ o :: ps, _ :: _, _, h => by
      cases o with
      | set o k =>
          simp only [setsB, Bool.and_eq_true] at h
          simp only [callsL, PStmt.callsB, setsB_calls h.2.2, Bool.and_self]
      | _ => simp [setsB] at h
  | .ite .. :: _, _, _, h | .chain .. :: _, _, _, h | .call .. :: _, _, _, h | .loopNext .. :: _, _, _, h
  | .dispatch .. :: _, _, _, h | .ret .. :: _, _, _, h | .halt .. :: _, _, _, h => by simp [setsB] at h

mutual
/-- Calls one check allows another does. -/
theorem callsB_mono {ok ok' : Option Cell → FnId → Bool} (H : ∀ oc g, ok oc g = true → ok' oc g = true) :
    ∀ s : PStmt, s.callsB ok = true → s.callsB ok' = true
  | .op _ _, h => h
  | .ite _ _ _ _ z _ _ _ n, h => by
      simp only [PStmt.callsB, Bool.and_eq_true] at h ⊢
      exact ⟨callsL_mono H z h.1, callsL_mono H n h.2⟩
  | .chain _ _ _ _ _ _ _ st, h => callsSg_mono H st h
  | .call _ _, h => H _ _ h
  | .loopNext _ _ _ _ _ _ _ _, h => H _ _ h
  | .dispatch _ gs _ _ _ _ _ _ _ _, h => by
      simp only [PStmt.callsB, List.all_eq_true] at h ⊢
      exact fun g hg => H _ _ (h g hg)
  | .ret _ _, h => h
  | .halt _ _ _, h => h
theorem callsL_mono {ok ok' : Option Cell → FnId → Bool} (H : ∀ oc g, ok oc g = true → ok' oc g = true) :
    ∀ ss : List PStmt, callsL ok ss = true → callsL ok' ss = true
  | [], h => h
  | s :: ss, h => by
      simp only [callsL, Bool.and_eq_true] at h ⊢
      exact ⟨callsB_mono H s h.1, callsL_mono H ss h.2⟩
theorem callsA_mono {ok ok' : Option Cell → FnId → Bool} (H : ∀ oc g, ok oc g = true → ok' oc g = true) :
    ∀ as : List (List PStmt), callsA ok as = true → callsA ok' as = true
  | [], h => h
  | a :: as, h => by
      simp only [callsA, Bool.and_eq_true] at h ⊢
      exact ⟨callsL_mono H a h.1, callsA_mono H as h.2⟩
theorem callsSg_mono {ok ok' : Option Cell → FnId → Bool} (H : ∀ oc g, ok oc g = true → ok' oc g = true) :
    ∀ ss : List (List (List PStmt)), callsSg ok ss = true → callsSg ok' ss = true
  | [], h => h
  | s :: ss, h => by
      simp only [callsSg, Bool.and_eq_true] at h ⊢
      exact ⟨callsA_mono H s h.1, callsSg_mono H ss h.2⟩
end

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)} {kret khalt : Prop}

/-! ## The branches of `main` -/

/-- **A callee finds its slots written** at each call the check allows (`Keys.callB`), the slots of a group written
where `main`'s guard is not zero. -/
theorem callTab_of (hs : ∀ s, X.W.slots.sees (X.W.slots.keys.fn X.f) s = true → X.tab s)
    (hg : X.f = 1 → ∀ g ∈ X.W.slots.keys.groups, X.M (X.fp + g.1) ≠ 0 → ∀ s, g.2.1 ≤ s → s < g.2.2 → X.tab s)
    {oc : Option Cell} {g : FnId} (h : X.W.slots.keys.callB X.f oc g = true) : X.CallTab oc g := by
  intro hoc s hsee
  have h0 : s < X.W.slots.early → X.tab s := fun h => hs s (Slots.sees_iff.mpr (.inl h))
  simp only [Keys.callB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with hz | he | ⟨hm, hk⟩
  · rw [hz] at hsee
    exact h0 (Slots.sees_zero.mp hsee)
  · rw [he] at hsee
    exact hs s hsee
  · split at hk
    · next c c' a b hgr =>
      obtain rfl := Nat.eq_of_beq_eq_true hk
      rcases Slots.sees_iff.mp hsee with h | ⟨c'', a', b', hgr', h1, h2⟩
      · exact h0 h
      · rw [hgr] at hgr'
        cases hgr'
        refine hg hm (c, a, b) ?_ (hoc c rfl) s h1 h2
        cases hgk : X.W.slots.keys.fn g with
        | zero => rw [hgk] at hgr; cases hgr
        | succ k => rw [hgk] at hgr; exact List.mem_of_getElem? hgr
    · cases hk

theorem TLTo.mono {m m' : MSt → List Stmt → List Ev → ℕ → (ℕ → Prop) → Track → Prop} {ps : List PStmt}
    (h : X.TLTo m ck X.Fin kret khalt ps) (hm : ∀ st cs K n Q a, m st cs K n Q a → m' st cs K n Q a) :
    X.TLTo m' ck X.Fin kret khalt ps := by
  intro pos ex cs csk st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2 hsl hsk
  exact (h pos ex cs csk st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2 hsl hsk).mono
    (fun _ h => h.imp_right (hm _ _ _ _ _ _)) (fun _ _ _ h => h.imp_right (hm _ _ _ _ _ _)) (fun _ h => h) fun _ h => h

/-- **Past a block of `SET`s of slots, they are written.** -/
theorem tl_sets {nz : List PStmt} {vs : List KVal} {c : ℕ} {t : ℕ → Prop} (h : X.TL ck X.Fin kret khalt nz)
    (hb : setsB c nz vs = true) (ht : ∀ s < X.W.slots.size, t s → X.tab s ∨
      ∃ i < vs.length, X.W.layout.tablesBase + s = X.fp + (c + i)) :
    X.TLTo (X.withTab t).Mid ck X.Fin kret khalt nz := by
  intro pos ex cs csk st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2 hsl hsk
  have key : ∀ {n : ℕ} {Q : ℕ → Prop} {a' : Track}, X.Mid st' [] K n Q a' → (X.withTab t).Mid st' [] K n Q a' := by
    rintro n Q a' ⟨en', nc', ⟨hI, h2, h3, h4⟩, hp', hq⟩
    refine ⟨en', nc', ⟨⟨hI.minv, hI.names, hI.written, hI.next, hI.cur, hI.bufs, hI.hq, fun s hs h => ?_, hI.pfx,
      hI.last⟩, h2, h3, h4⟩, hp', hq⟩
    rcases ht s hs h with h | ⟨i, hi, e⟩
    · exact hI.tables s hs h
    · show a'.W (X.W.layout.tablesBase + s)
      rw [e]
      exact hI.minv.S _ ((sets_has hb hc).2 i hi)
  exact (h pos ex cs csk st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2 hsl hsk).mono
    (fun _ h => h.imp_right key) (fun _ _ _ h => h.imp_right key) (fun _ h => h) fun _ h => h

/-- **`main`'s body runs tracked**: from its start on, the slots `t` written and those of each group of `gs0` whose branch
is passed and whose guard is not zero. -/
theorem guards_tracked (hH : HeadTrackedStmt) (hEn : EnterStmt) {base : ℕ}
    (hbase : X.W.layout.tablesBase = X.fp + base) {t0 : ℕ → Prop} {gs0 : List (Cell × ℕ × ℕ)}
    (H : ∀ t : ℕ → Prop, (∀ s, t0 s → t s) → (X.withTab t).BodyHyps ck kret khalt)
    {ok : Option Cell → FnId → Bool}
    (hok : ∀ t : ℕ → Prop, (∀ s, t0 s → t s) →
      (∀ g ∈ gs0, X.M (X.fp + g.1) ≠ 0 → ∀ s, g.2.1 ≤ s → s < g.2.2 → t s) →
      ∀ oc g, ok oc g = true → (X.withTab t).okT oc g = true) :
    ∀ (ps : List PStmt) (one : Option Cell) (gs : List (Cell × ℕ × ℕ)) (t : ℕ → Prop), (∀ s, t0 s → t s) →
      (∀ g ∈ gs0, g ∈ gs ∨ (X.M (X.fp + g.1) ≠ 0 → ∀ s, g.2.1 ≤ s → s < g.2.2 → t s)) →
      guardsB X.W.slots base one gs ps = true → X.InB ps → callsL ok ps = true →
      (X.withTab t).TLTo (X.withTab t0).Mid ck X.Fin kret khalt ps
  | ps, _, [], t, h0, hg, _, hb, hc => by
      have := block_tracked (H t h0) ps hb (callsL_mono (hok t h0 fun g hm => (hg g hm).resolve_left (nomatch ·)) ps hc)
      exact TLTo.mono (X := X.withTab t) this fun _ _ _ _ _ _ h => Mid.weaken (X := X.withTab t) h0 h
  | [], _, _ :: _, _, _, _, h, _, _ => by simp [guardsB] at h
  | .op hh o :: ss, one, g :: gs, t, h0, hg, h, hb, hc => by
      obtain ⟨-, one', h, -⟩ := guardsB_op h
      simp only [callsL, Bool.and_eq_true] at hc
      have HB := H t h0
      exact tl_consTo (X.withTab t) HB.drain (t := t) HB.ok (fun _ h => h) h0
        (ts_op (X.withTab t) HB.ok HB.op ck X.Fin kret khalt hh o)
        (guards_tracked hH hEn hbase H hok ss one' (g :: gs) t h0 hg h hb.cons.2 hc.2)
  | .ite hh c' bd sfp z he ed oe nz :: ss, one, (c, a, b) :: gs, t, h0, hg, h, hb, hc => by
      unfold guardsB at h
      split at h
      · next h1 => cases h1
      · next h1 => cases h1
      · next h1 =>
        cases h1
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨rfl, -, hset, hrest⟩ := h
        simp only [callsL, Bool.and_eq_true] at hc
        have HB := H t h0
        set t' : ℕ → Prop := fun s => t s ∨ (X.M (X.fp + c') ≠ 0 ∧ a ≤ s ∧ s < b) with ht'
        have h0' : ∀ s, t0 s → t' s := fun s h => .inl (h0 s h)
        have HB' := H t' h0'
        refine tl_consTo (X.withTab t) HB.drain (t := t') HB'.ok (fun _ h => .inl h) h0' ?_
          (guards_tracked hH hEn hbase H hok ss one gs t' h0' (fun g hm => ?_) hrest hb.cons.2 hc.2)
        · refine ts_iteTo (X := X.withTab t) HB.ok hH hEn (t := t') (fun hM => ?_) (fun hM => ?_) (fun h => nomatch h)
          · exact TLTo.mono (X := X.withTab t) (tl_nil (X.withTab t) HB.ok HB.drain ck X.Fin kret khalt)
              fun _ _ _ _ _ _ h => Mid.weaken (X := X.withTab t)
                (fun s h => h.resolve_right fun h => h.1 hM) h
          · refine tl_sets (X := X.withTab t) (block_tracked HB nz hb.cons.1.ite.2 (setsB_calls hset)) hset ?_
            rintro s hs (h | ⟨-, h1, h2⟩)
            · exact .inl h
            · refine .inr ⟨s - a, ?_, ?_⟩
              · have : s < X.W.slots.vals.size := hs
                simp only [List.length_take, List.length_drop, Array.length_toList]
                omega
              · show X.W.layout.tablesBase + s = X.fp + (base + a + (s - a))
                rw [hbase]
                omega
        · rcases hg g hm with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inr fun hM s h1 h2 => .inr ⟨hM, h1, h2⟩
            · exact .inl h
          · exact .inr fun hM s h1 h2 => .inl (h hM s h1 h2)
      · cases h
  | .chain .. :: _, _, _ :: _, _, _, _, h, _, _ | .call .. :: _, _, _ :: _, _, _, _, h, _, _
  | .loopNext .. :: _, _, _ :: _, _, _, _, h, _, _ | .dispatch .. :: _, _, _ :: _, _, _, _, h, _, _
  | .ret .. :: _, _, _ :: _, _, _, _, h, _, _ | .halt .. :: _, _, _ :: _, _, _, _, h, _, _ => by
      simp [guardsB] at h

/-- **An instance's body runs tracked**, its function's calls and `main`'s branches checked. -/
theorem fn_body_tracked (hH : HeadTrackedStmt) (hEn : EnterStmt)
    (hs : ∀ s, X.tab s ↔ X.W.slots.sees (X.W.slots.keys.fn X.f) s = true)
    (H : ∀ t : ℕ → Prop, (∀ s, X.tab s → t s) → (X.withTab t).BodyHyps ck kret khalt)
    (hcalls : callsL (X.W.slots.keys.callB X.f) X.pf.fn.body = true)
    (hmain : X.f = 1 → X.W.layout.tablesBase = X.fp + X.pf.fn.frameSize ∧
      guardsB X.W.slots X.pf.fn.frameSize none X.W.slots.keys.groups X.pf.fn.body = true) :
    X.TL ck X.Fin kret khalt X.pf.fn.body := by
  have hok : ∀ t : ℕ → Prop, (∀ s, X.tab s → t s) →
      (X.f = 1 → ∀ g ∈ X.W.slots.keys.groups, X.M (X.fp + g.1) ≠ 0 → ∀ s, g.2.1 ≤ s → s < g.2.2 → t s) →
      ∀ oc g, X.W.slots.keys.callB X.f oc g = true → (X.withTab t).okT oc g = true := fun t h0 hg oc g h =>
    okT_iff.mpr (callTab_of (X := X.withTab t) (fun s hs' => h0 s ((hs s).mpr hs')) hg h)
  by_cases hm : X.f = 1
  · obtain ⟨hbase, hg⟩ := hmain hm
    exact guards_tracked hH hEn hbase (t0 := X.tab) H (fun t h0 hg => hok t h0 fun _ => hg) _ none _ X.tab
      (fun _ h => h) (fun g hm => .inl hm) hg .body hcalls
  · exact body_tracked (H X.tab fun _ h => h) (callsL_mono (hok X.tab (fun _ h => h) fun h => absurd h hm) _ hcalls)

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.fn_body_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.fn_body_tracked
