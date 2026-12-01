module

public import X86.Cfg.PoolRelDRelease

/-!
# The dispatcher's claim

`hold_dclaim`: the held ranges after the dispatcher's claim. `words_ctr'`: `words_ctr` with the control point changed
(outside `publish`). `site_dClaim` (directive 142, `lock xadd %rsi, counter`): `claim b` to `task` of
`counter..min (counter + b) n` (its outputs taken from `shared`, held by the dispatcher), or to `spinR` when
`n <= counter`; its run continuing from 143 to the task's entry (the call at 120) or to the spin's load (162).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

/-- **The held ranges after the dispatcher's claim** of `r` (when `new`). -/
theorem hold_dclaim {c : Ctx} {ps ps' : PS} {a a' : Aux} (h : HoldOk c ps a)
    (hwne : ∀ (k : Nat) (d : WkD), a.ws[k]? = some d → d.tid ≠ c.i0) (hdtk : ps.d.task? = Option.none)
    (hpo' : ps'.d.post = true) {new : Bool} {r : Nat × Nat} (htk : ps'.d.task? = if new then some r else Option.none)
    (hpws : ps'.ws = ps.ws) (hdone : ps'.done = ps.done)
    (hhold : a'.hold = fun j ↦ if j = c.i0 ∧ new = true then a.hold j ++ [r] else a.hold j) (hws : a'.ws = a.ws) :
    HoldOk c ps' a' := by
  have hpend : ∀ r', r' ∈ Pool.pend ps → r' ∈ Pool.pend ps' := fun r' hr' ↦ by
    unfold Pool.pend at hr' ⊢
    rw [hdtk] at hr'
    rw [hpws]
    exact List.mem_append_right _ hr'
  have hsup : ∀ j r', r' ∈ a.hold j → r' ∈ a'.hold j := fun j r' hr' ↦ by
    rw [hhold]
    dsimp only
    split
    · exact List.mem_append_left _ hr'
    · exact hr'
  have hothers : ∀ j, j ≠ c.i0 → a'.hold j = a.hold j := fun j hj ↦ by rw [hhold]; simp [hj]
  refine
    { sub := fun j r' hr' ↦ ?_
      pre := fun hp ↦ by rw [hpo'] at hp; cases hp
      wk := fun k d w hd hw hne ↦ by
        rw [hws] at hd
        rw [hothers _ (hwne k d hd)] at hne
        exact h.wk k d w hd (hpws ▸ hw) hne
      task := fun k d w s e hd hw hph ↦ by
        rw [hws] at hd
        exact hsup _ _ (h.task k d w s e hd (hpws ▸ hw) hph)
      dtask := fun s e hs ↦ ?_
      other := fun j hj hn ↦ by rw [hothers j hj]; exact h.other j hj (hws ▸ hn) }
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
          refine List.mem_append_right _ ?_
          unfold Pool.pend
          rw [htk]
          exact List.mem_append_left _ (by simp)
      · exact absurd hr' ho
  · rw [hs] at htk
    cases new
    · cases htk
    · simp only [ite_true, Option.some.injEq, DPh.task?] at htk
      rw [hhold, ← htk]
      simp

variable [Host]

/-- **The words after the claim's store of `counter`**, the control point changed outside `publish`. -/
theorem words_ctr' {c : Ctx} {ps ps' : PS} {a a' : Aux} {m : DataMem} {g : Ghost} (h : Words c ps a m)
    (hnp : ps.d ≠ .publish) (hnp' : ps'.d ≠ .publish) (hlock : ps'.lock = ps.lock) (hst : ps'.started = ps.started)
    (hjob : ps'.jobCur = ps.jobCur) (hsl : ps'.sleeping = ps.sleeping) (hrn : ps'.running = ps.running)
    (hpub : a'.pub = a.pub) (hpool : ∀ p, poolB p → g.own p = .shared)
    (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro) {x : BitVec 64} (hx : x.toNat = ps'.counter) :
    Words c ps' a' (Mem.storeInt m (poolA 32) 8 x.toInt) := by
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hnq' : ∀ q, ¬ (ps'.d = .publish ∧ q < a'.qd) := fun q e ↦ hnp' e.1
  have hj : ∀ q, ps'.jobCur = true ∨ (ps'.d = .publish ∧ q < a'.qd) →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl (hjob ▸ e); exact absurd e (hnq' q)
  have hr0 := h.running
  simp only [hnq, ite_false] at hr0
  exact
    { lock := hlock ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.lock
      pub := hpub ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.pub
      sleeping := hsl ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.sleeping
      started := hst ▸ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.started
      panic := wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) h.panic
      counter := by simp only [hnq', ite_false]; unfold wordIs; rw [loadInt_store64, hx]
      running := by
        simp only [hnq', ite_false]
        rw [hrn]
        exact wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) hr0
      fn := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.fn (hj _ e))
      data := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.data (hj _ e))
      n := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.n (hj _ e))
      thr := fun e ↦ wordIs_store (by decide) (by decide) (by decide) (by decide) (by decide) (h.thr (hj _ e))
      num := num_store (by decide) hpool hnum (by decide) h.num
      unpub := fun e ↦ by rw [hpub]; exact h.unpub (hst ▸ e) }

end

end X86.Conc.Rel
