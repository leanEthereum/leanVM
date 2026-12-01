module

public import X86.Cfg.TsoRed3Flush

/-!
# The reduction, the simulation's step split into its cases

The cases each a `Prop` stating what one kind of move must reach (`FlushLagCase`, `ExecLagCase`), and what all cases
share: some move is enabled (`Coupled3.enabled_exists`: with every buffer empty nothing lags, so the SC state's
enabled thread is enabled on TSO).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- A buffer built by pushes from a nonempty one is nonempty. -/
theorem foldl_pushEntry_ne_nil {b : List Entry} (hb : b ≠ []) (xs : List (Nat × Entry)) :
    xs.foldl (fun b ie ↦ pushEntry b ie.2) b ≠ [] := by
  induction xs generalizing b with
  | nil => exact hb
  | cons ie xs ih =>
    refine ih ?_
    show pushEntry b ie.2 ≠ []
    unfold pushEntry
    split
    · exact hb
    · simp

/-- The first entry of thread `i` in a replay that holds one. -/
theorem exists_first {i : Nat} {e : Entry} {l : List (Nat × Entry)} (h : (i, e) ∈ l) :
    ∃ l1 e' l2, l = l1 ++ (i, e') :: l2 ∧ ∀ ie ∈ l1, ie.1 ≠ i := by
  induction l with
  | nil => cases h
  | cons ie l ih =>
    by_cases hi : ie.1 = i
    · exact ⟨[], ie.2, l, by rw [← hi]; rfl, by simp⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hi
      · obtain ⟨l1, e', l2, rfl, h1⟩ := ih h
        refine ⟨ie :: l1, e', l2, rfl, fun ie' hm ↦ ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hi
        · exact h1 ie' hm

/-- An entry that is not owned stores something. -/
theorem not_isEmpty_of_not_owned {g : Ghost} {i : Nat} {e : Entry} (h : ¬ OwnedEntry g i e) :
    e.bytes.isEmpty = false := by
  cases he : e.bytes.isEmpty
  · rfl
  · exact absurd (fun p hp ↦ absurd hp (by rw [ExtHashMap.isEmpty_iff.mp he]; exact ExtHashMap.not_mem_empty)) h

theorem tflush_imp {τ : TState} {i : Nat} {P P' : TState → Prop} (h : tflush τ i P) (k : ∀ τ', P τ' → P' τ') :
    tflush τ i P' := by
  unfold tflush at h ⊢
  split
  · trivial
  · rename_i e es hb
    rw [hb] at h
    exact ⟨fun ha ↦ ⟨(h.1 ha).1, k _ (h.1 ha).2⟩, fun ha ↦ ⟨fun he ↦ k _ ((h.2 ha).1 he),
      fun p b hp ↦ ⟨((h.2 ha).2 p b hp).1, k _ ((h.2 ha).2 p b hp).2⟩⟩⟩

variable [Host]

/-- **A thread with a replayed entry lags**: its buffer holds a replayed entry. -/
theorem Coupled3.lagOf_ne_nil {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {i : Nat} {e : Entry} (h : (i, e) ∈ l) : lagOf i l ≠ [] := by
  obtain ⟨l1, e', l2, rfl, h1⟩ := exists_first h
  have hn := hc.first i e' l1 l2 rfl h1
  have hf : l1.filter (fun ie ↦ ie.1 == i) = [] :=
    List.filter_eq_nil_iff.mpr fun ie hm ↦ by simpa using h1 ie hm
  unfold lagOf
  rw [List.filter_append, hf, List.nil_append, List.filter_cons_of_pos (by simp), List.foldl_cons]
  refine foldl_pushEntry_ne_nil ?_ _
  simp [pushEntry, not_isEmpty_of_not_owned hn]

/-- A thread with no buffered replayed entry has no replayed step. -/
theorem Coupled3.not_mem_of_lagOf {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) {i : Nat} (h : lagOf i l = []) (e : Entry) : (i, e) ∉ l :=
  fun hm ↦ hc.lagOf_ne_nil hm h

/-- **Some move is enabled**: a nonempty buffer's flush, or else (nothing lags) the SC state's enabled thread. -/
theorem Coupled3.enabled_exists {O : Oracle} {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) (hx : ∃ i, Enabled x.1 i) : ∃ m, enabled O τ m := by
  by_cases hb : ∃ i, τ.buf i ≠ []
  · obtain ⟨i, hi⟩ := hb
    exact ⟨.flush i, hi⟩
  · have hb : ∀ i, τ.buf i = [] := fun i ↦ Classical.byContradiction fun h ↦ hb ⟨i, h⟩
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons ie l =>
        have h := hc.buf ie.1
        rw [hb] at h
        exact absurd (List.append_eq_nil_iff.mp h.symm).2 (hc.lagOf_ne_nil (e := ie.2) (by simp))
    subst hl
    have hy := hc.replay.nil_eq
    subst hy
    obtain ⟨i, t, ht, hs⟩ := hx
    have h := congrFun hc.threads i
    simp only [normThreads, ht, Option.map_some] at h
    cases ht' : τ.c.threads i with
    | none => rw [ht'] at h; cases h
    | some t' =>
      rw [ht', Option.map_some, Option.some.injEq] at h
      have hs' : t'.status = .run := by rw [← hs]; exact (congrArg Thread.status h).symm
      exact ⟨.exec i, t', ht', hs', .inl (hb i)⟩

/-- **Case 5**: a flush of thread `i`'s first replayed entry. -/
def FlushLagCase (O : Oracle) (Q : CState × Ghost → Prop) (Qd : CState → Prop) (G : CState × Ghost → Prop) : Prop :=
  ∀ x mid, dstep3 O x mid → (∀ m, mid m → G m) →
    ∀ τ l y N, Coupled3 O τ x l y → BufBelow τ N → NoQX O Q τ x →
      ∀ i e es, τ.buf i = e :: es → ownedPrefix x.2 i (τ.buf i) = [] → tflush τ i (Next O Q Qd x y τ N mid)

/-- **Case 3**: a step of a lagging thread, which is an unlocked instruction. -/
def ExecLagCase (O : Oracle) (Q : CState × Ghost → Prop) (Qd : CState → Prop) (G : CState × Ghost → Prop) : Prop :=
  ∀ x mid, dstep3 O x mid → (∀ m, mid m → G m) →
    ∀ τ l y N, Coupled3 O τ x l y → BufBelow τ N → NoQX O Q τ x →
      ∀ j, lagOf j l ≠ [] → ∀ t, τ.c.threads j = some t → t.status = .run → ¬ O.isExt t.pc →
        lockedAt t.pc = false → step1 Host.exe (t.view (τ.view j)) fun s' ↦ Kept (τ.view j) s'.data.dmem ∧
          Next O Q Qd x y τ N mid (τ.exec j t s' (entryOf t (τ.view j) s'.data.dmem))

end

end X86.Conc
