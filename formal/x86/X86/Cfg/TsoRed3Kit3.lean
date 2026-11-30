module

public import X86.Cfg.TsoRed3Kit2

/-!
# The reduction's kit: an outcome moved to another view

An outcome `s0` of a step on view `V` has a twin on a view `V'` that agrees with `V` where both are mapped: the same
registers and program counter, the same entry. On a larger view by the converse of the frame (`outcome_sub`), on a
smaller one by the frame, when the step there does not fault (`outcome_super`), and in general through their union
(`outcome_transfer`). `RStep.transport2` moves a replayed step to a state whose view of the step holds the old one,
equal on it but at a plain `mov` store's destination.
-/

namespace X86.Conc

open Std

@[expose] public section

theorem mem_restrictTo_of {M : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (ha : A p) (hp : p ∈ M) :
    p ∈ restrictTo M A := by
  rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_restrictTo_of ha]
  exact ExtHashMap.mem_iff_isSome_getElem?.mp hp

/-- A view inside a larger one it agrees with, and the rest of the larger one. -/
theorem combines_sub {V V' : DataMem} (hsub : ∀ p, p ∈ V → V'[p]? = V[p]?) :
    Combines V (restrictTo V' fun p ↦ p ∉ V) V' := by
  refine ⟨fun p hp ↦ ?_, fun p ↦ ?_⟩
  · change (restrictTo V' fun p ↦ p ∉ V)[p]? = none
    exact getElem?_restrictTo_of_not (A := fun p ↦ p ∉ V) fun h ↦ h (ExtHashMap.mem_iff_isSome_getElem?.mpr hp)
  · change V'[p]? = V[p]?.or (restrictTo V' fun p ↦ p ∉ V)[p]?
    by_cases hp : p ∈ V
    · rw [hsub p hp, getElem?_restrictTo_of_not (A := fun p ↦ p ∉ V) fun h ↦ h hp, Option.or_none]
    · rw [getElem?_restrictTo_of (A := fun p ↦ p ∉ V) hp, ExtHashMap.getElem?_eq_none hp, Option.none_or]

/-- Memories agreeing where both are mapped: each agrees with their union. -/
theorem union_left_agree {V V' : DataMem} (hag : ∀ p, p ∈ V → p ∈ V' → V[p]? = V'[p]?) :
    ∀ p, p ∈ V → (V ∪ V')[p]? = V[p]? := fun p hp ↦ by
  rw [ExtHashMap.getElem?_union]
  by_cases hp' : p ∈ V'
  · rw [← hag p hp hp']
    cases V[p]? <;> rfl
  · rw [ExtHashMap.getElem?_eq_none hp', Option.none_or]

theorem union_right_agree {V V' : DataMem} : ∀ p, p ∈ V' → (V ∪ V')[p]? = V'[p]? := fun p hp ↦ by
  rw [ExtHashMap.getElem?_union]
  rw [ExtHashMap.mem_iff_isSome_getElem?] at hp
  cases h : V'[p]? with
  | none => rw [h] at hp; cases hp
  | some v => rfl

variable [Host]

/-- An outcome's memory is inside its view's domain. -/
theorem Outcome.dom (hS : KrakenStores) {t : Thread} {V : DataMem} {s0 : MachineState}
    (ho : Outcome (t.view V) s0) {p : BitVec 64} (hp : p ∈ s0.data.dmem) : p ∈ V := by
  cases hw : written t V s0.data.dmem p
  · rw [ExtHashMap.mem_iff_isSome_getElem?, eq_of_written_false hw] at hp
    exact ExtHashMap.mem_iff_isSome_getElem?.mpr hp
  · exact (ho.2 _ (hS t _ _ ho.1).1).2 p hw

/-- **An outcome on a larger view** that agrees with the smaller one. -/
theorem outcome_sub (hF : KrakenFrame) (hC : KrakenFrameConv) (hS : KrakenStores) {t : Thread} {V V' : DataMem}
    {s0 : MachineState} (ho : Outcome (t.view V) s0) (hsub : ∀ p, p ∈ V → V'[p]? = V[p]?) :
    ∃ s1, Outcome (t.view V') s1 ∧ s1.pc = s0.pc ∧ { s0.data with dmem := s1.data.dmem } = s1.data ∧
      entryOf t V' s1.data.dmem = entryOf t V s0.data.dmem := by
  have hc := combines_sub hsub
  have hV' : step1 Host.exe (t.view V') fun _ ↦ True := step1_imp (hF (t.view V) _ _ _ hc ho.1) fun _ _ ↦ trivial
  have hall := ho.2 _ (hC (t.view V) _ _ _ hc ho.1 (step1_forced hV'))
  have hcomb : Combines s0.data.dmem (restrictTo V' fun p ↦ p ∉ V)
      (s0.data.dmem ∪ restrictTo V' fun p ↦ p ∉ V) := by
    refine ⟨fun p hp ↦ ?_, fun p ↦ ?_⟩
    · change (restrictTo V' fun p ↦ p ∉ V)[p]? = none
      exact getElem?_restrictTo_of_not (A := fun p ↦ p ∉ V) fun h ↦
        h (ho.dom hS (ExtHashMap.mem_iff_isSome_getElem?.mpr hp))
    · change (s0.data.dmem ∪ restrictTo V' fun p ↦ p ∉ V)[p]? =
        s0.data.dmem[p]?.or (restrictTo V' fun p ↦ p ∉ V)[p]?
      rw [ExtHashMap.getElem?_union]
      cases hd : s0.data.dmem[p]? with
      | none => rw [Option.or_none]; rfl
      | some v =>
        have hp : p ∈ V := ho.dom hS (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hd]; rfl))
        rw [getElem?_restrictTo_of_not (A := fun p ↦ p ∉ V) fun h ↦ h hp]
        rfl
  have hf1 := hall ⟨{ s0.data with dmem := s0.data.dmem ∪ restrictTo V' fun p ↦ p ∉ V }, s0.pc⟩ rfl rfl hcomb
  exact ⟨_, outcome_of_forced hV' hf1, rfl, rfl,
    entryOf_frame hc hcomb (ho.2 _ (hS t _ _ ho.1).1).2⟩

/-- **An outcome on a smaller view** that agrees with the larger one, where the step does not fault. -/
theorem outcome_super (hF : KrakenFrame) (hS : KrakenStores) {t : Thread} {V V' : DataMem} {s0 : MachineState}
    {P : MachineState → Prop} (ho : Outcome (t.view V) s0) (h' : step1 Host.exe (t.view V') P)
    (hsub : ∀ p, p ∈ V' → V[p]? = V'[p]?) :
    ∃ s1, Outcome (t.view V') s1 ∧ P s1 ∧ s1.pc = s0.pc ∧ { s0.data with dmem := s1.data.dmem } = s1.data ∧
      entryOf t V' s1.data.dmem = entryOf t V s0.data.dmem := by
  have hc := combines_sub hsub
  obtain ⟨s1, hf1, hpc, hdat, hcb⟩ := ho.2 _ (hF (t.view V') _ _ _ hc (step1_forced h'))
  have ho1 := outcome_of_forced h' hf1
  exact ⟨s1, ho1, hf1 P h', hpc, hdat, (entryOf_frame hc hcb (ho1.2 _ (hS t _ _ ho1.1).1).2).symm⟩

/-- **An outcome on another view** agreeing where both are mapped, where the step does not fault. -/
theorem outcome_transfer (hF : KrakenFrame) (hC : KrakenFrameConv) (hS : KrakenStores) {t : Thread}
    {V V' : DataMem} {s0 : MachineState} {P : MachineState → Prop} (ho : Outcome (t.view V) s0)
    (h' : step1 Host.exe (t.view V') P) (hag : ∀ p, p ∈ V → p ∈ V' → V[p]? = V'[p]?) :
    ∃ s1, Outcome (t.view V') s1 ∧ P s1 ∧ s1.pc = s0.pc ∧ { s0.data with dmem := s1.data.dmem } = s1.data ∧
      entryOf t V' s1.data.dmem = entryOf t V s0.data.dmem := by
  obtain ⟨sU, hoU, hpcU, hdatU, heU⟩ := outcome_sub hF hC hS ho (union_left_agree hag)
  obtain ⟨s1, ho1, hp1, hpc1, hdat1, he1⟩ := outcome_super hF hS hoU h' (V := V ∪ V') union_right_agree
  exact ⟨s1, ho1, hp1, hpc1.trans hpcU,
    (congrArg (fun d : MachineData ↦ { d with dmem := s1.data.dmem }) hdatU).trans hdat1, he1.trans heU⟩

/-- **A replayed step transported** to a state `v` whose memory holds the step's view of `w`, equal on it but at a
plain `mov` store's destination. -/
theorem RStep.transport2 (hF : KrakenFrame) (hC : KrakenFrameConv) (hS : KrakenStores) {O : Oracle} {i : Nat}
    {e : Entry} {w w1 v : CState × Ghost} (h : RStep O i e w w1)
    (hv : normThreads v.1.threads i = normThreads w.1.threads i) (hg : v.2.own = w.2.own)
    (hd : v.2.dirty i = w.2.dirty i)
    (hm : ∀ t p, w.1.threads i = some t → accOf w.2 i t p → p ∈ w.1.mem →
      v.1.mem[p]? = w.1.mem[p]? ∨ (movStoreAt t.pc = true ∧ p ∈ v.1.mem)) :
    ∃ v1, RStep O i e v v1 ∧ normThreads v1.1.threads i = normThreads w1.1.threads i ∧
      (∀ j, j ≠ i → v1.1.threads j = v.1.threads j) ∧ v1.1.live = v.1.live ∧ v1.2.own = v.2.own ∧
      v1.2.dirty i = w1.2.dirty i ∧ ∀ j, j ≠ i → v1.2.dirty j = v.2.dirty j := by
  obtain ⟨t, s0, ht, hs, hx, hl, ho, rfl, rfl⟩ := h
  obtain ⟨tv, htv, htv'⟩ := normThreads_some_at hv ht
  have hacc : accOf v.2 i tv = accOf w.2 i t := by
    rw [htv']
    show accOf v.2 i t = accOf w.2 i t
    unfold accOf
    rw [hg, hd]
  have hm' := fun p ↦ hm t p ht
  obtain ⟨s1, ho1, hpc, hdat, hent⟩ : ∃ s1, Outcome (t.view (restrictTo v.1.mem (accOf w.2 i t))) s1 ∧
      s1.pc = s0.pc ∧ { s0.data with dmem := s1.data.dmem } = s1.data ∧
      entryOf t (restrictTo v.1.mem (accOf w.2 i t)) s1.data.dmem =
        entryOf t (restrictTo w.1.mem (accOf w.2 i t)) s0.data.dmem := by
    by_cases hmov : movStoreAt t.pc = true
    · have hdst : ∀ p, storesAt t p → p ∈ restrictTo v.1.mem (accOf w.2 i t) := fun p hp ↦ by
        obtain ⟨ha, hw⟩ := mem_restrictTo ((ho.2 _ (hS t _ _ ho.1).1).2 p (written_of_storesAt hp))
        refine mem_restrictTo_of ha ?_
        rcases hm' p ha hw with he | ⟨_, hv'⟩
        · exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [he]; exact ExtHashMap.mem_iff_isSome_getElem?.mp hw)
        · exact hv'
      obtain ⟨s1, ho1, hpc, hdat, hd1, hn1⟩ := mov_outcome hS hmov hdst ho
      exact ⟨s1, ho1, hpc, hdat, entryOf_mov (fun p hp ↦ hd1 p hp) hn1 (mov_nondest hS hmov ho)⟩
    · refine outcome_sub hF hC hS ho fun p hp ↦ ?_
      obtain ⟨ha, hw⟩ := mem_restrictTo hp
      rw [getElem?_restrictTo_of ha, getElem?_restrictTo_of ha]
      exact (hm' p ha hw).resolve_right fun h ↦ hmov h.1
  refine ⟨(v.1.after i tv ⟨{ s1.data with dmem := liftView v.1.mem (accOf v.2 i tv) s1.data.dmem }, s1.pc⟩,
    { v.2 with dirty := dexec.setDirty v.2 i tv (entryOf t (restrictTo w.1.mem (accOf w.2 i t)) s0.data.dmem) }),
    ⟨tv, s1, htv, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, fun j hj ↦ ?_, rfl, rfl, ?_, fun j hj ↦ ?_⟩
  · rw [htv']; exact hs
  · rw [htv']; exact hx
  · rw [htv']; exact hl
  · rw [hacc, htv']; exact ho1
  · rw [hacc, htv']; exact hent.symm
  · show Option.map Thread.norm (setThread v.1.threads i _ i) = Option.map Thread.norm (setThread w.1.threads i _ i)
    simp only [setThread, ↓reduceIte, Option.map_some]
    rw [htv', ← hdat, hpc]
    rfl
  · show setThread v.1.threads i _ j = v.1.threads j
    simp [setThread, hj]
  · show dexec.setDirty v.2 i tv _ i = dexec.setDirty w.2 i t _ i
    simp only [dexec.setDirty, ↓reduceIte, hd, hg]
    exact congrArg (w.2.dirty i || ·) (decide_eq_decide.mpr Iff.rfl)
  · show dexec.setDirty v.2 i tv _ j = v.2.dirty j
    simp [dexec.setDirty, hj]

end

end X86.Conc
