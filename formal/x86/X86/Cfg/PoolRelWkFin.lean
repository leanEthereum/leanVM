module

public import X86.Cfg.PoolRelWkClaim2

/-!
# A worker's `fin`: `lock decl running`, its outputs given back

`words_run`: the words after a store of `running` past `publish`. `ghost_give`, `hold_give`: the ghost and the held
ranges after a worker gives every output of the ranges it holds back to `shared`. `site_wFin` (directive 94): `fin`
to `wakeR` when it was the last (`running` 1), else to `spin`; its run continuing from 95 to the futex call (101) or
to the spin's load (16).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

/-- **The held ranges after a worker gives its ranges back.** -/
theorem hold_give {c : Ctx} {ps ps' : PS} {a a' : Aux} (h : HoldOk c ps a) {k : Nat} {w w' : Wk} {d : WkD}
    (hw : ps.ws[k]? = some w) (hd : a.ws[k]? = some d)
    (huniq : ∀ k' d', a.ws[k']? = some d' → d'.tid = d.tid → k' = k) (hne : d.tid ≠ c.i0)
    (hpo : ps.d.post = true) (htk0 : w.ph.task? = none) (htk : w'.ph.task? = none) (hps : ps'.ws = ps.ws.set k w')
    (hpd : ps'.d = ps.d) (hdone : ps'.done = ps.done)
    (hhold : a'.hold = fun j ↦ if j = d.tid then [] else a.hold j) (hws : a'.ws = a.ws) :
    HoldOk c ps' a' := by
  have hpe : Pool.pend ps' = Pool.pend ps := by
    unfold Pool.pend
    rw [hps, hpd]
    exact congrArg _ (filterMap_set hw (by rw [htk0, htk]))
  have hsub : ∀ j r', r' ∈ a'.hold j → r' ∈ a.hold j := fun j r' hr' ↦ by
    rw [hhold] at hr'
    dsimp only at hr'
    split at hr'
    · cases hr'
    · exact hr'
  have hothers : ∀ j, j ≠ d.tid → a'.hold j = a.hold j := fun j hj ↦ by
    rw [hhold]
    simp [hj]
  refine
    { sub := fun j r' hr' ↦ by rw [hdone, hpe]; exact h.sub j r' (hsub j r' hr')
      pre := fun hp ↦ by rw [hpd, hpo] at hp; cases hp
      wk := fun k' d' w'' hd' hw'' hne' ↦ ?_
      task := fun k' d' w'' s e hd' hw'' hph ↦ ?_
      dtask := fun s e hs ↦ by rw [hothers _ (Ne.symm hne)]; exact h.dtask s e (hpd ▸ hs)
      other := fun j hj hn ↦ ?_ }
  · rw [hws] at hd'
    rw [hps] at hw''
    by_cases hk : k' = k
    · subst hk
      rw [hd] at hd'
      cases hd'
      rw [hhold] at hne'
      simp at hne'
    · rw [getElem?_set_ne' hk] at hw''
      have hdt : d'.tid ≠ d.tid := fun e ↦ hk (huniq k' d' hd' e)
      rw [hothers _ hdt] at hne'
      exact h.wk k' d' w'' hd' hw'' hne'
  · rw [hws] at hd'
    rw [hps] at hw''
    by_cases hk : k' = k
    · subst hk
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
      cases hw''
      rw [hph] at htk
      cases htk
    · rw [getElem?_set_ne' hk] at hw''
      have hdt : d'.tid ≠ d.tid := fun e ↦ hk (huniq k' d' hd' e)
      rw [hothers _ hdt]
      exact h.task k' d' w'' s e hd' hw'' hph
  · rw [hws] at hn
    have hj' : j ≠ d.tid := fun e ↦ hn d (List.mem_of_getElem? hd) e.symm
    rw [hothers _ hj']
    exact h.other j hj hn

variable [Host]

/-- **The words after a store of `running`** past `publish`, the rest kept. -/
theorem words_run {c : Ctx} {ps ps' : PS} {a a' : Aux} {m : DataMem} {g : Ghost} (h : Words c ps a m)
    (hpo : ps.d.post = true) (hd : ps'.d = ps.d) (hlock : ps'.lock = ps.lock) (hst : ps'.started = ps.started)
    (hjob : ps'.jobCur = ps.jobCur) (hsl : ps'.sleeping = ps.sleeping) (hctr : ps'.counter = ps.counter)
    (hpub : a'.pub = a.pub) (hpool : ∀ p, poolB p → g.own p = .shared)
    (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro) {y : BitVec 32} (hy : y.toNat = ps'.running) :
    Words c ps' a' (Mem.storeInt m (poolA 60) 4 y.toInt) := by
  have hnp : ps.d ≠ .publish := fun e ↦ by rw [e] at hpo; cases hpo
  have hnp' : ¬ (ps'.d = .publish ∧ 94 < a'.qd) := fun e ↦ hnp (hd ▸ e.1)
  have hnp2 : ¬ (ps'.d = .publish ∧ 96 < a'.qd) := fun e ↦ hnp (hd ▸ e.1)
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hj : ∀ q, ps'.jobCur = true ∨ (ps'.d = .publish ∧ q < a'.qd) →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl (hjob ▸ e); exact absurd (hd ▸ e.1) hnp
  have hc0 := h.counter
  simp only [hnq, ite_false] at hc0
  exact
    { lock := hlock ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.lock
      pub := hpub ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := hsl ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.sleeping
      started := hst ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.panic
      counter := by
        simp only [hnp', ite_false]
        rw [hctr]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hc0
      running := by simp only [hnp2, ite_false]; unfold wordIs; rw [loadInt_store32, hy]
      fn := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.fn (hj _ e))
      data := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.data (hj _ e))
      n := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.n (hj _ e))
      thr := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.thr (hj _ e))
      num := num_store (by decide) hpool hnum (by decide) h.num
      unpub := fun e ↦ by rw [hpub]; exact h.unpub (hst ▸ e) }

/-- **The ghost after a worker gives its held outputs `A` back to `shared`**, its held ranges cleared. -/
theorem ghost_give {c : Ctx} {ps ps' : PS} {a a' : Aux} {σ σ' : CState} {g : Ghost} {j : Nat}
    {A : BitVec 64 → Prop} (h : GhostOk c ps a σ g) (hpo : ps.d.post = true) (hpo' : ps'.d.post = true)
    (hj0 : j ≠ c.i0) (hdom : ∀ p, (σ'.mem.get? p).isSome = (σ.mem.get? p).isSome) (hws : a'.ws = a.ws)
    (hA : ∀ p, A p ↔ (∃ r ∈ a.hold j, c.F.out r.1 r.2 c.m0 p) ∧ (σ.mem.get? p).isSome)
    (hA0 : ∀ p, A p → c.F.out 0 c.F.n c.m0 p) (hWo : ∀ d ∈ a.ws, ∀ p, wRegion c.toEnv d p → ¬ c.F.out 0 c.F.n c.m0 p)
    (hhold : a'.hold = fun j' ↦ if j' = j then [] else a.hold j') :
    GhostOk c ps' a' σ' (moveG g j A .shared) := by
  have hAj : ∀ p, A p → g.own p = .thread j := fun p hp ↦ by
    obtain ⟨⟨r, hr, ho⟩, hm⟩ := (hA p).mp hp
    exact h.held j r p hr ho hm
  have hkeep : ∀ p, g.own p ≠ .thread j → (moveG g j A .shared).own p = g.own p := fun p hn ↦
    moveG_own_not fun hp ↦ hn (hAj p hp)
  have hho : ∀ j', j' ≠ j → a'.hold j' = a.hold j' := fun j' hj ↦ by rw [hhold]; simp [hj]
  refine
    { pool := fun p hp ↦ ?_
      num := fun p hp ↦ by rw [hkeep p (fun e ↦ by rw [h.num p hp] at e; cases e)]; exact h.num p hp
      ro := h.roL (DPh.locked_of_post hpo) (DPh.locked_of_post hpo') fun p e ↦ by
        rw [hkeep p (by rw [e]; exact fun e ↦ by cases e), e]
      out := fun p ho hs ↦ ⟨fun _ ↦ ?_, fun hn ↦ by rw [hpo'] at hn; cases hn⟩
      held := fun j' r p hr ho hs ↦ ?_
      wk := fun d hd p hp ↦ ?_
      disp := fun p hp ↦ by
        rw [hkeep p (fun e ↦ by rw [h.disp p hp] at e; cases e; exact hj0 rfl)]; exact h.disp p hp
      free := fun p hn ↦ ?_
      dirty := fun j' hj' ↦ ?_
      cls := h.clsL (DPh.locked_of_post hpo') (fun p hp ↦ (hdom p).symm ▸ hp) fun _ ↦ moveG_nfree fun e ↦ by cases e }
  · by_cases hA' : A p
    · exact absurd (h.pool p hp) (by rw [hAj p hA']; exact fun e ↦ by cases e)
    · rw [moveG_own_not hA']; exact h.pool p hp
  · have hs0 := (hdom p).symm ▸ hs
    by_cases hA' : A p
    · exact .inl (moveG_own_of hA')
    · rw [moveG_own_not hA']
      rcases (h.out p ho hs0).1 hpo with hs1 | ⟨j', r, hr, hor, he⟩
      · exact .inl hs1
      · by_cases hjj : j' = j
        · subst hjj
          exact absurd ((hA p).mpr ⟨⟨r, hr, hor⟩, hs0⟩) hA'
        · exact .inr ⟨j', r, by rw [hho j' hjj]; exact hr, hor, he⟩
  · have hs0 := (hdom p).symm ▸ hs
    by_cases hjj : j' = j
    · subst hjj
      rw [hhold] at hr
      simp at hr
    · rw [hho j' hjj] at hr
      have he := h.held j' r p hr ho hs0
      rw [hkeep p (by rw [he]; exact fun e ↦ by cases e; exact hjj rfl)]
      exact he
  · rw [hws] at hd
    have he := h.wk d hd p hp
    by_cases hA' : A p
    · exact absurd (hA0 p hA') (hWo d hd p hp)
    · rw [moveG_own_not hA']; exact he
  · have hn0 : σ.mem.get? p = none := by
      have := hdom p
      rw [hn] at this
      cases h' : σ.mem.get? p with
      | none => rfl
      | some v => rw [h'] at this; cases this
    have hA' : ¬ A p := fun hp ↦ by have := ((hA p).mp hp).2; rw [hn0] at this; cases this
    rw [moveG_own_not hA']
    exact h.free p hn0
  · by_cases e : j' = j
    · simp [moveG, e] at hj'
    · have : g.dirty j' = true := by simpa [moveG, e] using hj'
      have := (h.dirty j' this).2.1
      rw [this] at hpo
      cases hpo

end

end X86.Conc.Rel
