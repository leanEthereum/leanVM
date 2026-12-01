module

public import X86.Cfg.PoolRelDClaim2

/-!
# A task's end: the kit

`words_congr`: the words over a memory that agrees on the pool's bytes and `NUM_THREADS`. `pend_task_set`: the
pending ranges after a worker's task leaves the pending ones. `pend_not_done`: a pending range is not done.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- The pending ranges after a worker's task `r0` is replaced: every other pending range stays. -/
theorem pend_task_set {ps : PS} {k : Nat} {w w' : Wk} {r0 r : Nat × Nat} (hw : ps.ws[k]? = some w)
    (htk : w.ph.task? = some r0) (hr : r ∈ Pool.pend ps) (hne : r ≠ r0) :
    r ∈ Pool.pend { ps with ws := ps.ws.set k w' } := by
  unfold Pool.pend at *
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · refine List.mem_append_right _ ?_
    obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hr
    refine List.mem_filterMap.mpr ⟨a, mem_set_of_ne ha fun i hi he hik ↦ ?_, hfa⟩
    subst hik
    rw [List.getElem?_eq_getElem hi, he] at hw
    cases hw
    rw [htk] at hfa
    exact hne (Option.some.inj hfa).symm

/-- A pending range is no range done. -/
theorem pend_not_done {n T : Nat} {ps : PS} (hinv : Inv n T ps) (hpo : ps.d.post = true) {r0 : Nat × Nat}
    (hp : r0 ∈ Pool.pend ps) : r0 ∉ ps.done := fun hd ↦ by
  have h1 := (hinv.cover hpo).1 r0 (List.mem_append_right _ hp)
  rcases tiling_apart (hinv.cover hpo) hd hp with h | h <;> omega

variable [Host]

/-- **The words over a memory agreeing on the pool's bytes and `NUM_THREADS`.** -/
theorem words_congr {c : Ctx} {ps : PS} {a : Aux} {m m' : DataMem} (h : Words c ps a m)
    (hp : ∀ p, poolB p → m'[p]? = m[p]?) (hn : ∀ p, InRange numThreadsAddr 8 p → m'[p]? = m[p]?) :
    Words c ps a m' := by
  have hw : ∀ (off : Int64) (n v : Nat), n ≤ 8 → off.toBitVec.toNat + n ≤ 65 → wordIs m off n v →
      wordIs m' off n v := fun off n v hn' ho hw ↦ wordIs_congr hn' (fun q hq ↦ hp q (poolB_of hq ho)) hw
  exact
    { lock := hw _ _ _ (by decide) (by decide) h.lock
      pub := hw _ _ _ (by decide) (by decide) h.pub
      sleeping := hw _ _ _ (by decide) (by decide) h.sleeping
      started := hw _ _ _ (by decide) (by decide) h.started
      panic := hw _ _ _ (by decide) (by decide) h.panic
      counter := hw _ _ _ (by decide) (by decide) h.counter
      running := hw _ _ _ (by decide) (by decide) h.running
      fn := fun e ↦ hw _ _ _ (by decide) (by decide) (h.fn e)
      data := fun e ↦ hw _ _ _ (by decide) (by decide) (h.data e)
      n := fun e ↦ hw _ _ _ (by decide) (by decide) (h.n e)
      thr := fun e ↦ hw _ _ _ (by decide) (by decide) (h.thr e)
      num := by rw [loadInt_agree (by decide) hn]; exact h.num
      unpub := h.unpub }

end

end X86.Conc.Rel
