module

public import X86.Cfg.PoolRelClaim

/-!
# A worker's claim: `lock xadd` on `counter`

`words_ctr`: the words after the claim's store of `counter`. `locOf_get_keep`: a thread's own byte read through its
local state survives a step that keeps it its own with its value. `hold_wclaim`: the held ranges after a worker's
claim. `site_wClaim` (directive 76): `claim b` to `task` of `counter..min (counter + b) n` (its outputs taken from
`shared`), or to `fin` when `n <= counter`; its run continuing from 77 to the task's entry or to 94.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_worker_main_b52f9916
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

/-- **The held ranges after a worker's claim** of `r` (when `new`), its control point `w'` with that task or none. -/
theorem hold_wclaim {c : Ctx} {ps ps' : PS} {a a' : Aux} (h : HoldOk c ps a) {k : Nat} {w w' : Wk} {d : WkD}
    (hw : ps.ws[k]? = some w) (hd : a.ws[k]? = some d)
    (huniq : ∀ k' d', a.ws[k']? = some d' → d'.tid = d.tid → k' = k)
    (hpo : ps.d.post = true) (htk0 : w.ph.task? = none) (hwk' : w'.ph.work = true) {new : Bool} {r : Nat × Nat}
    (htk : w'.ph.task? = if new then some r else none) (hps : ps'.ws = ps.ws.set k w') (hpd : ps'.d = ps.d)
    (hdone : ps'.done = ps.done)
    (hhold : a'.hold = fun j ↦ if j = d.tid ∧ new = true then a.hold j ++ [r] else a.hold j) (hws : a'.ws = a.ws) :
    HoldOk c ps' a' := by
  have hpe : Pool.pend ps' = Pool.pend { ps with ws := ps.ws.set k w' } := by
    unfold Pool.pend
    rw [hps, hpd]
  have hpend : ∀ r', r' ∈ Pool.pend ps → r' ∈ Pool.pend ps' := fun r' hr' ↦ by
    rw [hpe]
    exact pend_set (w' := w') hw htk0 hr'
  have hsup : ∀ j r', r' ∈ a.hold j → r' ∈ a'.hold j := fun j r' hr' ↦ by
    rw [hhold]
    dsimp only
    split
    · exact List.mem_append_left _ hr'
    · exact hr'
  have hothers : ∀ j, j ≠ d.tid → a'.hold j = a.hold j := fun j hj ↦ by
    rw [hhold]
    simp [hj]
  refine
    { sub := fun j r' hr' ↦ ?_
      pre := fun hp j ↦ ?_
      wk := fun k' d' w'' hd' hw'' hne' ↦ ?_
      task := fun k' d' w'' s e hd' hw'' hph ↦ ?_
      dtask := fun s e hs ↦ hsup _ _ (h.dtask s e (hpd ▸ hs))
      other := fun j hj hn ↦ ?_ }
  · rw [hdone]
    by_cases ho : r' ∈ a.hold j
    · rcases List.mem_append.mp (h.sub j r' ho) with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (hpend r' h1)
    · rw [hhold] at hr'
      dsimp only at hr'
      split at hr'
      · rename_i hc
        rcases List.mem_append.mp hr' with h1 | h1
        · exact absurd h1 ho
        · rw [List.mem_singleton.mp h1]
          simp only [hc.2, ite_true] at htk
          exact List.mem_append_right _ (by rw [hpe]; exact pend_new hw htk)
      · exact absurd hr' ho
  · rw [hpd, hpo] at hp
    cases hp
  · rw [hws] at hd'
    rw [hps] at hw''
    by_cases hk : k' = k
    · subst hk
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hw).1] at hw''
      cases hw''
      exact hwk'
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
      rw [hd] at hd'
      cases hd'
      rw [hph] at htk
      cases new
      · cases htk
      · simp only [ite_true, Option.some.injEq, WPh.task?] at htk
        rw [hhold, ← htk]
        simp
    · rw [getElem?_set_ne' hk] at hw''
      exact hsup _ _ (h.task k' d' w'' s e hd' hw'' hph)
  · rw [hws] at hn
    have hj' : j ≠ d.tid := fun e ↦ hn d (List.mem_of_getElem? hd) e.symm
    rw [hothers _ hj']
    exact h.other j hj hn


variable [Host]

/-- **The words after the store of `counter`** past `publish`, the rest of the protocol's words kept. -/
theorem words_ctr {c : Ctx} {ps ps' : PS} {a a' : Aux} {m : DataMem} {g : Ghost} (h : Words c ps a m)
    (hpo : ps.d.post = true) (hd : ps'.d = ps.d) (hlock : ps'.lock = ps.lock) (hst : ps'.started = ps.started)
    (hjob : ps'.jobCur = ps.jobCur) (hsl : ps'.sleeping = ps.sleeping) (hrn : ps'.running = ps.running)
    (hpub : a'.pub = a.pub) (hpool : ∀ p, poolB p → g.own p = .shared)
    (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro) {x : BitVec 64} (hx : x.toNat = ps'.counter) :
    Words c ps' a' (Mem.storeInt m (poolA 32) 8 x.toInt) := by
  have hnp : ps.d ≠ .publish := fun e ↦ by rw [e] at hpo; cases hpo
  have hnp' : ¬ (ps'.d = .publish ∧ 94 < a'.qd) := fun e ↦ hnp (hd ▸ e.1)
  have hnp2 : ¬ (ps'.d = .publish ∧ 96 < a'.qd) := fun e ↦ hnp (hd ▸ e.1)
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hj : ∀ q, ps'.jobCur = true ∨ (ps'.d = .publish ∧ q < a'.qd) → ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl (hjob ▸ e); exact absurd (hd ▸ e.1) hnp
  have hc0 := h.counter
  have hr0 := h.running
  simp only [hnq, ite_false] at hc0 hr0
  exact
    { lock := hlock ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.lock
      pub := hpub ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := hsl ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.sleeping
      started := hst ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.panic
      counter := by simp only [hnp', ite_false]; unfold wordIs; rw [loadInt_store64, hx]
      running := by
        simp only [hnp2, ite_false]
        rw [hrn]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hr0
      fn := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.fn (hj _ e))
      data := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.data (hj _ e))
      n := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.n (hj _ e))
      thr := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.thr (hj _ e))
      num := num_store (by decide) hpool hnum (by decide) h.num
      unpub := fun e ↦ by rw [hpub]; exact h.unpub (hst ▸ e) }

omit [Host] in
/-- **A byte read through a thread's local state** survives a step keeping it the thread's, with its value. -/
theorem locOf_get_keep {σ σ' : CState} {g g' : Ghost} {j : Nat} {t t' : Thread} {p : BitVec 64} {v : UInt8}
    (hv : (locOf σ g j t).data.dmem.get? p = some v) (ho : g.own p = .thread j → g'.own p = .thread j)
    (hm : g.own p = .thread j → σ'.mem.get? p = σ.mem.get? p) :
    (locOf σ' g' j t').data.dmem.get? p = some v := by
  unfold locOf Thread.view at *
  by_cases h : ownOf g j p
  · rw [rget_of h] at hv
    rw [rget_of (ho h), hm h, hv]
  · rw [rget_not h] at hv
    cases hv

end

end X86.Conc.Rel
