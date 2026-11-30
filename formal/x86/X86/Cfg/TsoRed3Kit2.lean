module

public import X86.Cfg.TsoRed3Transport
public import X86.Cfg.TsoRed3Flush

/-!
# The reduction's kit: outcomes exist, a step moved to another memory, buffers and domains

* `step1_exists`: a step that does not fault has an outcome (every nondeterministic choice is inhabited).
* `step_transfer`: a step on `M` restricted to `A` moved to a memory `W` agreeing with `M` on `A`, but for the
  destination of a plain `mov` store, has only the first step's outcomes, appending the same entry.
* Buffers (`lagOf`, `ownedPrefix`, `pushEntry`) and memory domains along a replay and a coupling.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- **An effect that does not fault has an outcome.** -/
theorem Effects.All_exists {e : Effects} {P : MachineState → Prop} (h : e.All P) : ∃ s, P s := by
  induction e with
  | done a => exact ⟨a, h⟩
  | @undefined α inst ret ih => exact ih (@NondetSupportingType.from_hash α inst 0) (h _)
  | require_read_access _ ok ih => exact ih () h
  | require_write_access _ ok ih => exact ih () h
  | require_exec_access _ ok ih => exact ih () h
  | _ => exact h.elim

theorem step1_exists [Layout] [Labels] {e : Executable} {s : MachineState} {P : MachineState → Prop}
    (h : step1 e s P) : ∃ s', P s' :=
  Effects.All_exists h

theorem mem_restrictTo {M : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : p ∈ restrictTo M A) :
    A p ∧ p ∈ M := by
  have h' := ExtHashMap.mem_iff_isSome_getElem?.mp h
  by_cases ha : A p
  · rw [getElem?_restrictTo_of ha] at h'
    exact ⟨ha, ExtHashMap.mem_iff_isSome_getElem?.mpr h'⟩
  · rw [getElem?_restrictTo_of_not ha] at h'
    cases h'

/-! ## Buffers -/

theorem mem_of_bufGet {b : List Entry} {p : BitVec 64} {v : UInt8} (h : bufGet b p = some v) :
    ∃ e ∈ b, p ∈ e.bytes := by
  induction b generalizing v with
  | nil => cases h
  | cons e es ih =>
    simp only [bufGet] at h
    cases hg : bufGet es p with
    | some w =>
      obtain ⟨e', he', hp⟩ := ih hg
      exact ⟨e', List.mem_cons_of_mem _ he', hp⟩
    | none =>
      rw [hg, Option.none_or] at h
      exact ⟨e, List.mem_cons_self, ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)⟩

theorem mem_bufMem_of_mem {b : List Entry} {m : DataMem} {p : BitVec 64} (h : p ∈ m) : p ∈ bufMem b m := by
  rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_bufMem]
  rw [ExtHashMap.mem_iff_isSome_getElem?] at h
  cases bufGet b p <;> simp [h]

theorem mem_of_mem_bufMem {b : List Entry} {m : DataMem} (hb : ∀ e ∈ b, ∀ p, p ∈ e.bytes → p ∈ m)
    {p : BitVec 64}
    (h : p ∈ bufMem b m) : p ∈ m := by
  rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_bufMem] at h
  cases hg : bufGet b p with
  | some v =>
    obtain ⟨e, he, hp⟩ := mem_of_bufGet hg
    exact hb e he p hp
  | none =>
    rw [hg, Option.none_or] at h
    exact ExtHashMap.mem_iff_isSome_getElem?.mpr h

theorem pushEntry_append (a b : List Entry) (e : Entry) : pushEntry (a ++ b) e = a ++ pushEntry b e := by
  unfold pushEntry
  split <;> simp

theorem mem_pushEntry {b : List Entry} {e e' : Entry} (h : e' ∈ pushEntry b e) : e' ∈ b ∨ e' = e := by
  unfold pushEntry at h
  split at h
  · exact .inl h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.mp h)

theorem mem_ownedPrefix {g : Ghost} {i : Nat} {b : List Entry} {e : Entry} (h : e ∈ ownedPrefix g i b) : e ∈ b :=
  (List.takeWhile_sublist _).subset h

theorem ownedPrefix_append_of_ne {g : Ghost} {i : Nat} {b : List Entry} (h : ownedPrefix g i b ≠ b)
    (c : List Entry) : ownedPrefix g i (b ++ c) = ownedPrefix g i b := by
  induction b with
  | nil => exact absurd rfl h
  | cons e es ih =>
    by_cases he : OwnedEntry g i e
    · rw [List.cons_append, ownedPrefix_cons _ he, ownedPrefix_cons _ he]
      rw [ownedPrefix_cons _ he] at h
      rw [ih fun h' ↦ h (by rw [h'])]
    · have hn : ∀ l : List Entry, ownedPrefix g i (e :: l) = [] := fun l ↦
        List.takeWhile_cons_of_neg (fun hd ↦ he (@of_decide_eq_true _ (Classical.propDecidable _) hd))
      rw [List.cons_append, hn, hn]

theorem ownedPrefix_push_of_ne {g : Ghost} {i : Nat} {b : List Entry} (h : ownedPrefix g i b ≠ b) (e : Entry) :
    ownedPrefix g i (pushEntry b e) = ownedPrefix g i b := by
  unfold pushEntry
  split
  · rfl
  · exact ownedPrefix_append_of_ne h _

theorem lagOf_append_ne {k j : Nat} (h : k ≠ j) (l : List (Nat × Entry)) (e : Entry) :
    lagOf k (l ++ [(j, e)]) = lagOf k l := by
  unfold lagOf
  rw [List.filter_append]
  have : [(j, e)].filter (fun ie ↦ ie.1 == k) = [] := by simp [Ne.symm h]
  rw [this, List.append_nil]

theorem lagOf_append_self (j : Nat) (l : List (Nat × Entry)) (e : Entry) :
    lagOf j (l ++ [(j, e)]) = pushEntry (lagOf j l) e := by
  unfold lagOf
  rw [List.filter_append]
  have : [(j, e)].filter (fun ie ↦ ie.1 == j) = [(j, e)] := by simp
  rw [this, List.foldl_append]
  rfl

theorem mem_foldl_pushEntry {xs : List (Nat × Entry)} {b : List Entry} {e : Entry}
    (h : e ∈ xs.foldl (fun b ie ↦ pushEntry b ie.2) b) : e ∈ b ∨ ∃ ie ∈ xs, ie.2 = e := by
  induction xs generalizing b with
  | nil => exact .inl h
  | cons ie xs ih =>
    rcases ih h with h | ⟨ie', hm, he⟩
    · rcases mem_pushEntry h with h | h
      · exact .inl h
      · exact .inr ⟨ie, List.mem_cons_self, h.symm⟩
    · exact .inr ⟨ie', List.mem_cons_of_mem _ hm, he⟩

/-- An entry of a thread's lag is one of its replayed entries. -/
theorem mem_lagOf {i : Nat} {l : List (Nat × Entry)} {e : Entry} (h : e ∈ lagOf i l) : (i, e) ∈ l := by
  rcases mem_foldl_pushEntry h with h | ⟨ie, hm, he⟩
  · cases h
  · obtain ⟨hl, hi⟩ := List.mem_filter.mp hm
    have hi : ie.1 = i := by simpa using hi
    rw [← he, ← hi]
    exact hl

theorem exists_mem_of_lagOf_ne {i : Nat} {l : List (Nat × Entry)} (h : lagOf i l ≠ []) : ∃ e, (i, e) ∈ l := by
  cases hf : l.filter (fun ie ↦ ie.1 == i) with
  | nil =>
    unfold lagOf at h
    rw [hf] at h
    exact absurd rfl h
  | cons ie xs =>
    have hm : ie ∈ l.filter (fun ie ↦ ie.1 == i) := by rw [hf]; exact List.mem_cons_self
    obtain ⟨hl, hi⟩ := List.mem_filter.mp hm
    have hi : ie.1 = i := by simpa using hi
    exact ⟨ie.2, by rw [← hi]; exact hl⟩

/-- A split of a list with one more element at its end. -/
theorem append_singleton_split {α : Type} {l l1 l2 : List α} {a b : α} (h : l ++ [a] = l1 ++ b :: l2) :
    (∃ l2', l = l1 ++ b :: l2') ∨ (l1 = l ∧ b = a ∧ l2 = []) := by
  induction l1 generalizing l with
  | nil =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
    | cons c l' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact .inl ⟨l', by rw [h.1]; rfl⟩
  | cons c l1 ih =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.2.symm (by simp)
    | cons d l' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨l2', hl⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨l2', by rw [h.1, hl]; rfl⟩
      · exact .inr ⟨by rw [h.1, h1], h2, h3⟩

theorem mem_union_iff_of {m e : DataMem} {p : BitVec 64} (he : p ∈ e → p ∈ m) : p ∈ m ∪ e ↔ p ∈ m := by
  refine ⟨fun h ↦ ?_, ExtHashMap.mem_union_of_left⟩
  by_cases hp : p ∈ e
  · exact he hp
  · rw [ExtHashMap.mem_iff_isSome_getElem?, getElem?_union_of_not_mem hp] at h
    exact ExtHashMap.mem_iff_isSome_getElem?.mpr h

variable [Host]

theorem written_of_mem_entryOf {t : Thread} {V D : DataMem} {p : BitVec 64} (h : p ∈ (entryOf t V D).bytes) :
    written t V D p = true := by
  have h' := ExtHashMap.mem_iff_isSome_getElem?.mp h
  simp only [entryOf, ExtHashMap.getElem?_filter'] at h'
  cases hw : written t V D p
  · simp [hw] at h'
  · rfl

/-- **A step moved to another memory**: on `W`, agreeing with `M` on `A` but at a plain `mov` store's destination
(mapped in `W`), the step has only the outcomes of the step on `M` restricted to `A`, appending the same entry. -/
theorem step_transfer (hF : KrakenFrame) (hS : KrakenStores) {t : Thread} {M W : DataMem} {A : BitVec 64 → Prop}
    (hag : ∀ p, A p → M[p]? = W[p]? ∨ (movStoreAt t.pc = true ∧ (p ∈ M → p ∈ W)))
    {P : MachineState → Prop} (h : step1 Host.exe (t.view (restrictTo M A)) P) :
    step1 Host.exe (t.view W) fun s' ↦ ∃ s0, Outcome (t.view (restrictTo M A)) s0 ∧ P s0 ∧ s0.pc = s'.pc ∧
      { s'.data with dmem := s0.data.dmem } = s0.data ∧
      entryOf t W s'.data.dmem = entryOf t (restrictTo M A) s0.data.dmem := by
  by_cases hm : movStoreAt t.pc = true
  · obtain ⟨s, -, hs⟩ := step1_exists (hS t _ _ h).1
    have hdW : ∀ p, storesAt t p → p ∈ W := fun p hp ↦ by
      obtain ⟨ha, hM⟩ := mem_restrictTo (hs p (written_of_storesAt hp))
      rcases hag p ha with he | ⟨_, hw⟩
      · exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [← he]; exact ExtHashMap.mem_iff_isSome_getElem?.mp hM)
      · exact hw hM
    have hf := step1_forced h
    refine step1_imp ((hS t _ _ hf).2 hm W hdW) fun s' ⟨s0, hf0, hpc, hdat, hdst, hnd⟩ ↦ ?_
    have ho : Outcome (t.view (restrictTo M A)) s0 := outcome_of_forced h hf0
    exact ⟨s0, ho, hf0 P h, hpc.symm, hdat, entryOf_mov hdst hnd (mov_nondest hS hm ho)⟩
  · have hag' : ∀ p, A p → M[p]? = W[p]? := fun p hp ↦ (hag p hp).resolve_right fun h ↦ hm h.1
    refine step1_imp (frame_outcome hF (combines_restrict hag') h) fun s' ⟨s0, ho, hp, hpc, hdat, hcb⟩ ↦
      ⟨s0, ho, hp, hpc, hdat, ?_⟩
    exact entryOf_frame (combines_restrict hag') hcb (ho.2 _ (hS t _ _ ho.1).1).2

/-! ## Domains along a replay and a coupling -/

/-- A replayed step stores only bytes of memory. -/
theorem RStep.bytes_mem (hS : KrakenStores) {O : Oracle} {i : Nat} {e : Entry} {x x' : CState × Ghost}
    (h : RStep O i e x x') {p : BitVec 64} (hp : p ∈ e.bytes) : p ∈ x.1.mem := by
  obtain ⟨t, s0, _, _, _, _, ho, rfl, rfl⟩ := h
  exact (mem_restrictTo ((ho.2 _ (hS t _ _ ho.1).1).2 p (written_of_mem_entryOf hp))).2

/-- A replayed step keeps the domain of memory. -/
theorem RStep.mem_iff (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {i : Nat} {e : Entry}
    {x x' : CState × Ghost} (h : RStep O i e x x') (p : BitVec 64) : p ∈ x'.1.mem ↔ p ∈ x.1.mem := by
  rw [h.mem hK hS]
  exact mem_union_iff_of (h.bytes_mem hS)

theorem Replay.mem_iff (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {x y : CState × Ghost}
    {l : List (Nat × Entry)} (h : Replay O x l y) (p : BitVec 64) : p ∈ y.1.mem ↔ p ∈ x.1.mem := by
  induction h with
  | nil => exact Iff.rfl
  | cons _ _ _ _ _ _ hs _ ih => exact ih.trans (hs.mem_iff hK hS p)

/-- A byte no replayed entry stores keeps its value. -/
theorem Replay.getElem?_of_not_mem (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle}
    {x y : CState × Ghost} {l : List (Nat × Entry)} (h : Replay O x l y) {p : BitVec 64}
    (hp : ∀ ie ∈ l, p ∉ ie.2.bytes) : y.1.mem[p]? = x.1.mem[p]? := by
  induction h with
  | nil => rfl
  | cons _ _ _ i e _ hs _ ih =>
    rw [ih fun ie hm ↦ hp ie (List.mem_cons_of_mem _ hm), hs.mem hK hS]
    exact getElem?_union_of_not_mem (hp (i, e) List.mem_cons_self)

/-- The SC state's memory has the TSO memory's domain. -/
theorem Coupled3.mem_iff {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) (p : BitVec 64) : p ∈ x.1.mem ↔ p ∈ τ.c.mem := by
  rw [ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?, hc.mem p]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases ho : x.2.own p with
    | thread k =>
      simp only [ho] at h
      cases hg : bufGet (ownedPrefix x.2 k (τ.buf k)) p with
      | some v =>
        obtain ⟨e, he, hp⟩ := mem_of_bufGet hg
        exact ExtHashMap.mem_iff_isSome_getElem?.mp (hc.mapped k e (mem_ownedPrefix he) p hp)
      | none => rw [hg, Option.none_or] at h; exact h
    | shared => simpa [ho] using h
    | ro => simpa [ho] using h
    | free => simpa [ho] using h
  · cases ho : x.2.own p with
    | thread k => cases bufGet (ownedPrefix x.2 k (τ.buf k)) p <;> simp [h]
    | shared => simp [h]
    | ro => simp [h]
    | free => simp [h]

end

end X86.Conc
