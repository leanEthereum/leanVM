module

public import X86.Cfg.TsoRed3Kit3
public import X86.Cfg.TsoRed3Lag

/-!
# The reduction's kit: disciplined replays and their transport across another thread's step

`DReplay`: a replay whose every step is disciplined (`DStep`): its entry is its thread's or an atomic store to its own
and shared bytes, and it is a plain `mov` store or its thread is dirty, so it reads no shared byte. Outside the goal
a coupling's replay is one (`Replay.disc`). `DReplay.transport` moves such a replay, of threads other than `j`, to a
state that differs only in thread `j`, in `j`'s and shared bytes, and in bytes newly mapped.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem OwnedEntry.congr {g g' : Ghost} (h : g'.own = g.own) {i : Nat} {e : Entry} :
    OwnedEntry g' i e ↔ OwnedEntry g i e := by
  unfold OwnedEntry
  rw [h]

/-- Each thread's first entry is not its own, or the thread is dirty. -/
def FirstOk (g : Ghost) (l : List (Nat × Entry)) : Prop :=
  ∀ k e l1 l2, l = l1 ++ (k, e) :: l2 → (∀ ie ∈ l1, ie.1 ≠ k) → ¬ OwnedEntry g k e ∨ g.dirty k = true

variable [Host]

/-- A disciplined replayed step. -/
def DStep (O : Oracle) (i : Nat) (e : Entry) (w w1 : CState × Ghost) : Prop :=
  RStep O i e w w1 ∧ OkEntry w.2 i e ∧
    ∀ t, w.1.threads i = some t → movStoreAt t.pc = true ∨ w.2.dirty i = true

/-- A replay of disciplined steps. -/
inductive DReplay (O : Oracle) : CState × Ghost → List (Nat × Entry) → CState × Ghost → Prop
  | nil (x : CState × Ghost) : DReplay O x [] x
  | cons (x x1 y : CState × Ghost) (i : Nat) (e : Entry) (l : List (Nat × Entry)) :
      DStep O i e x x1 → DReplay O x1 l y → DReplay O x ((i, e) :: l) y

theorem DReplay.replay {O : Oracle} {x y : CState × Ghost} {l : List (Nat × Entry)} (h : DReplay O x l y) :
    Replay O x l y := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ _ hs _ ih => exact .cons _ _ _ _ _ _ hs.1 ih

theorem RStep.unlocked {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x')
    {t : Thread} (ht : x.1.threads i = some t) : lockedAt t.pc = false ∧ ¬ O.isExt t.pc ∧ t.status = .run := by
  obtain ⟨t', _, ht', hs, hx, hl, _⟩ := h
  rw [ht] at ht'
  cases ht'
  exact ⟨hl, hx, hs⟩

theorem RStep.dirty_self_of {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x')
    (hd : x.2.dirty i = true ∨ ∃ p, p ∈ e.bytes ∧ x.2.own p = .shared) : x'.2.dirty i = true := by
  obtain ⟨t, s0, _, _, _, _, _, rfl, rfl⟩ := h
  show dexec.setDirty x.2 i t _ i = true
  simp only [dexec.setDirty, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
  exact hd

/-- A replayed step from a state taking a derivation's step is disciplined there. -/
theorem RStep.unlockedOk {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost} (h : RStep O i e x x')
    {mid : CState × Ghost → Prop} (ht : dstep3 O x mid) :
    ∃ t, x.1.threads i = some t ∧ UnlockedOk x.2 i t e ∧ mid x' := by
  obtain ⟨t, s0, ht0, hst, hx, hl, ho, rfl, rfl⟩ := h
  exact ⟨t, ht0, ho.2 _ (((ht.2 i ⟨t, ht0, hst⟩).1 t ht0 hst).2.2 hx hl)⟩

theorem UnlockedOk.okEntry {g : Ghost} {i : Nat} {t : Thread} {e : Entry} (h : UnlockedOk g i t e) :
    OkEntry g i e := by
  rcases h with h | ⟨_, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩

omit [Host] in
/-- An entry that is not its thread's, and disciplined, stores a shared byte. -/
theorem OkEntry.shared_of_not_owned {g : Ghost} {i : Nat} {e : Entry} (h : OkEntry g i e)
    (hn : ¬ OwnedEntry g i e) : ∃ p, p ∈ e.bytes ∧ g.own p = .shared := by
  refine Classical.byContradiction fun hc ↦ hn fun p hp ↦ ?_
  rcases h.bytes hp with h | h
  · exact h
  · exact absurd ⟨p, hp, h⟩ hc

/-- **Outside the goal a replay from a derivation's state is disciplined.** -/
theorem Replay.disc {O : Oracle} {Q : CState × Ghost → Prop} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (h : Replay O x l y) (hq : ∀ l1 l2 z, l = l1 ++ l2 → Replay O x l1 z → Replay O z l2 y → ¬ Q z)
    (he : Eventually (dstep3 O) Q x) (hf : FirstOk x.2 l) : DReplay O x l y := by
  induction h with
  | nil => exact .nil _
  | cons x x1 y i e l hs hr ih =>
    have hq0 := hq [] _ x rfl (.nil _) (.cons _ _ _ _ _ _ hs hr)
    obtain ⟨mid, ht, hm⟩ : ∃ mid, dstep3 O x mid ∧ ∀ m, mid m → Eventually (dstep3 O) Q m := by
      cases he with
      | done _ h => exact absurd h hq0
      | step _ mid ht hm => exact ⟨mid, ht, hm⟩
    obtain ⟨t, ht0, hok, hmid⟩ := hs.unlockedOk ht
    have hf0 := hf i e [] l rfl (by simp)
    have hds : DStep O i e x x1 := by
      refine ⟨hs, hok.okEntry, fun t' ht' ↦ ?_⟩
      rw [ht0] at ht'
      cases ht'
      rcases hf0 with hn | hd
      · rcases hok with ho | ⟨hmv, _⟩
        · exact absurd ho hn
        · exact .inl hmv
      · exact .inr hd
    refine .cons _ _ _ _ _ _ hds (ih (fun l1 l2 z he' h1 h2 ↦ hq ((i, e) :: l1) l2 z (by rw [he']; rfl)
      (.cons _ _ _ _ _ _ hs h1) h2) (hm x1 hmid) fun k e' l1 l2 hl hl1 ↦ ?_)
    by_cases hk : k = i
    · subst hk
      refine .inr (hs.dirty_self_of ?_)
      rcases hf0 with hn | hd
      · exact .inr (hok.okEntry.shared_of_not_owned hn)
      · exact .inl hd
    · have := hf k e' ((i, e) :: l1) l2 (by rw [hl]; rfl) fun ie hm ↦ by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Ne.symm hk
        · exact hl1 ie hm
      rw [OwnedEntry.congr hs.own, hs.dirty_ne hk]
      exact this

/-- A coupling's first entries are not their threads' own. -/
theorem Coupled3.firstOk {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) : FirstOk x.2 l :=
  fun k e l1 l2 hl hl1 ↦ .inl (hc.first k e l1 l2 hl hl1)

/-- **A disciplined replay transported** from `w` to `u`. The threads `R` holds of (every replayed one) agree, up to
their carried memory and in their dirty flags; memory differs as `u0` and `w0` do: in bytes of threads outside `R`,
in shared bytes still mapped, and in bytes `w0` does not map. -/
theorem DReplay.transport (hF : KrakenFrame) (hC : KrakenFrameConv) (hK : TsoReduction.KrakenKeeps)
    (hS : KrakenStores) {O : Oracle} {R : Nat → Prop} {u0 w0 : CState × Ghost}
    (hmem0 : ∀ p, p ∈ w0.1.mem → u0.1.mem[p]? = w0.1.mem[p]? ∨ (∃ k, ¬ R k ∧ w0.2.own p = .thread k) ∨
      (w0.2.own p = .shared ∧ p ∈ u0.1.mem)) :
    ∀ {w wN : CState × Ghost} {l : List (Nat × Entry)}, DReplay O w l wN → (∀ k e, (k, e) ∈ l → R k) →
    ∀ u : CState × Ghost, u.2.own = w.2.own → w.2.own = w0.2.own →
      (∀ k, R k → u.2.dirty k = w.2.dirty k) →
      (∀ k, R k → normThreads u.1.threads k = normThreads w.1.threads k) →
      (∀ p : BitVec 64, u.1.mem[p]? = w.1.mem[p]? ∨ (u.1.mem[p]? = u0.1.mem[p]? ∧ w.1.mem[p]? = w0.1.mem[p]?)) →
      ∃ uN, Replay O u l uN ∧ uN.2.own = u.2.own ∧ (∀ k, R k → uN.2.dirty k = wN.2.dirty k) ∧
        (∀ k, (∀ e, (k, e) ∉ l) → uN.2.dirty k = u.2.dirty k) ∧
        (∀ k, R k → normThreads uN.1.threads k = normThreads wN.1.threads k) ∧
        (∀ k, (∀ e, (k, e) ∉ l) → uN.1.threads k = u.1.threads k) ∧ uN.1.live = u.1.live ∧
        (∀ p : BitVec 64, uN.1.mem[p]? = wN.1.mem[p]? ∨
          (uN.1.mem[p]? = u0.1.mem[p]? ∧ wN.1.mem[p]? = w0.1.mem[p]?)) := by
  intro w wN l h
  induction h with
  | nil x => exact fun _ u _ _ hd hth hmm ↦ ⟨u, .nil u, rfl, hd, fun _ _ ↦ rfl, hth, fun _ _ ↦ rfl, rfl, hmm⟩
  | cons w w1 wN i e l hs hr ih =>
    intro hR u hu hw0 hd hth hmm
    have hRi : R i := hR i e List.mem_cons_self
    obtain ⟨hrs, _, hdisc⟩ := hs
    have hm : ∀ t p, w.1.threads i = some t → accOf w.2 i t p → p ∈ w.1.mem →
        u.1.mem[p]? = w.1.mem[p]? ∨ (movStoreAt t.pc = true ∧ p ∈ u.1.mem) := by
      intro t p ht ha hp
      rcases hmm p with he | ⟨hu0, hw0'⟩
      · exact .inl he
      · have hp0 : p ∈ w0.1.mem := by
          rw [ExtHashMap.mem_iff_isSome_getElem?, ← hw0']
          exact ExtHashMap.mem_iff_isSome_getElem?.mp hp
        rcases hmem0 p hp0 with he0 | ⟨k, hk, ho⟩ | ⟨ho, hpu⟩
        · exact .inl (by rw [hu0, he0, hw0'])
        · rw [← hw0] at ho
          exfalso
          rcases ha with h1 | h1 | ⟨h1, _⟩ <;> rw [h1] at ho
          · exact hk (Owner.thread.inj ho ▸ hRi)
          · cases ho
          · cases ho
        · have hpu' : p ∈ u.1.mem := by
            rw [ExtHashMap.mem_iff_isSome_getElem?, hu0]
            exact ExtHashMap.mem_iff_isSome_getElem?.mp hpu
          rw [← hw0] at ho
          rcases ha with h1 | h1 | ⟨_, hl | ⟨_, hd'⟩ | ⟨hmv, _⟩⟩
          · rw [h1] at ho; cases ho
          · rw [h1] at ho; cases ho
          · rw [(hrs.unlocked ht).1] at hl; cases hl
          · rcases hdisc t ht with hmv | hdi
            · exact .inr ⟨hmv, hpu'⟩
            · rw [hdi] at hd'; cases hd'
          · exact .inr ⟨hmv, hpu'⟩
    obtain ⟨u1, hru, hthr1, hoth, hlive, hown1, hdi, hdo⟩ :=
      hrs.transport2 hF hC hS (hth i hRi) hu (hd i hRi) hm
    obtain ⟨uN, hrN, hownN, hdN, hdjN, hthN, htjN, hliveN, hmemN⟩ :=
      ih (fun k e' h' ↦ hR k e' (List.mem_cons_of_mem _ h'))
      u1 (by rw [hown1, hu, hrs.own]) (by rw [hrs.own, hw0])
      (fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; exact hdi
        · rw [hdo k hki, hrs.dirty_ne hki]; exact hd k hk)
      (fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; exact hthr1
        · show Option.map Thread.norm (u1.1.threads k) = Option.map Thread.norm (w1.1.threads k)
          rw [hoth k hki, hrs.threads_ne hki]
          exact hth k hk)
      (fun p ↦ by
        rw [hru.mem hK hS, hrs.mem hK hS, ExtHashMap.getElem?_union, ExtHashMap.getElem?_union]
        cases hep : e.bytes[p]? with
        | some b => exact .inl rfl
        | none => simpa only [Option.none_or] using hmm p)
    have hni : ∀ k, (∀ e', (k, e') ∉ (i, e) :: l) → k ≠ i := fun k hk h ↦ hk e (h ▸ List.mem_cons_self)
    exact ⟨uN, .cons _ _ _ _ _ _ hru hrN, hownN.trans hown1, hdN,
      fun k hk ↦ (hdjN k fun e' h' ↦ hk e' (List.mem_cons_of_mem _ h')).trans (hdo k (hni k hk)), hthN,
      fun k hk ↦ (htjN k fun e' h' ↦ hk e' (List.mem_cons_of_mem _ h')).trans (hoth k (hni k hk)),
      hliveN.trans hlive, hmemN⟩

end

end X86.Conc
