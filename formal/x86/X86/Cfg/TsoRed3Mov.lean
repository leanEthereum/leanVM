module

public import X86.Cfg.TsoRed3Kit

/-!
# The reduction's kit: a plain `mov` store on another memory, and a replayed step transported

A plain `mov` store reads no memory (`KrakenStores`, its second part), so an outcome on one memory has a twin on any
memory holding its destination (`mov_outcome`): the same registers and program counter, the same bytes at the
destination, the new memory elsewhere; and the two append the same entry (`entryOf_mov`). `RStep.transport` moves a
replayed step to another state where the thread, its ghost and the bytes of its view agree, the shared ones possibly
not for a `mov` store: what commuting replayed steps, and moving a replay across another thread's step, needs.
-/

namespace X86.Conc

open Std

@[expose] public section

variable [Host]

theorem written_of_storesAt {t : Thread} {V D : DataMem} {p : BitVec 64} (h : storesAt t p) :
    written t V D p = true := by
  unfold storesAt at h
  unfold written
  split at h
  · rename_i i n hi
    rw [hi]
    obtain ⟨r, hr, hin⟩ := h
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact .inl ⟨r, hr, hin⟩
  · exact h.elim

theorem written_of_not_storesAt {t : Thread} {V D : DataMem} {p : BitVec 64} (h : ¬ storesAt t p) :
    written t V D p = decide (D[p]? ≠ V[p]?) := by
  unfold storesAt at h
  unfold written
  split
  · rename_i i n hi
    rw [hi] at h
    have : (instrStores i t.cpu.regs t.cpu.df ⟨t.pc, t.pc + Int64.ofNat n⟩).any
        (fun r ↦ decide ((p - r.1).toNat < r.2)) = false := by
      simp only [List.any_eq_false, decide_eq_true_eq]
      exact fun r hr hin ↦ h ⟨r, hr, hin⟩
    rw [this, Bool.false_or]
  · rw [Bool.false_or]

/-- Outcomes agreeing at the destination and leaving the rest as their memories append the same entry. -/
theorem entryOf_mov {t : Thread} {V V' D D' : DataMem} (hd : ∀ p, storesAt t p → D[p]? = D'[p]?)
    (hn : ∀ p, ¬ storesAt t p → D[p]? = V[p]?) (hn' : ∀ p, ¬ storesAt t p → D'[p]? = V'[p]?) :
    entryOf t V D = entryOf t V' D' := by
  have hb : D.filter (fun p _ ↦ written t V D p) = D'.filter (fun p _ ↦ written t V' D' p) := by
    apply ExtHashMap.ext_getElem?
    intro p
    simp only [ExtHashMap.getElem?_filter']
    by_cases hs : storesAt t p
    · rw [written_of_storesAt hs, written_of_storesAt hs, hd p hs]
    · rw [written_of_not_storesAt hs, written_of_not_storesAt hs, hn p hs, hn' p hs]
      cases V[p]? <;> cases V'[p]? <;> simp
  unfold entryOf
  simp only
  rw [hb]

/-- A `mov` store's outcome leaves every byte outside its destination as it was. -/
theorem mov_nondest (hS : KrakenStores) {t : Thread} (hm : movStoreAt t.pc = true) {V : DataMem}
    {s0 : MachineState} (ho : Outcome (t.view V) s0) : ∀ p, ¬ storesAt t p → s0.data.dmem[p]? = V[p]? := by
  have hdV : ∀ p, storesAt t p → p ∈ V := fun p hp ↦
    (ho.2 _ (hS t V _ ho.1).1).2 p (written_of_storesAt hp)
  obtain ⟨_, _, _, _, _, h⟩ := ho.2 _ ((hS t V _ ho.1).2 hm V hdV)
  exact h

/-- **A `mov` store's outcome has a twin on any memory holding its destination.** -/
theorem mov_outcome (hS : KrakenStores) {t : Thread} (hm : movStoreAt t.pc = true) {V V' : DataMem}
    (hd : ∀ p, storesAt t p → p ∈ V') {s0 : MachineState} (ho : Outcome (t.view V) s0) :
    ∃ s1, Outcome (t.view V') s1 ∧ s1.pc = s0.pc ∧ { s0.data with dmem := s1.data.dmem } = s1.data ∧
      (∀ p, storesAt t p → s1.data.dmem[p]? = s0.data.dmem[p]?) ∧
      ∀ p, ¬ storesAt t p → s1.data.dmem[p]? = V'[p]? := by
  have hdV : ∀ p, storesAt t p → p ∈ V := fun p hp ↦
    (ho.2 _ (hS t V _ ho.1).1).2 p (written_of_storesAt hp)
  have hV' : step1 Host.exe (t.view V') fun _ ↦ True := step1_imp ((hS t V _ ho.1).2 hm V' hd) fun _ _ ↦ trivial
  obtain ⟨s1, hf, hpc, hdat, hdst, _⟩ := ho.2 _ ((hS t V' _ (step1_forced hV')).2 hm V hdV)
  have ho1 : Outcome (t.view V') s1 := outcome_of_forced hV' hf
  refine ⟨s1, ho1, hpc.symm, hdat, fun p hp ↦ (hdst p hp).symm, mov_nondest hS hm ho1⟩

end

end X86.Conc
