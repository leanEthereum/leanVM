module

public import X86Bridge.PlanSort

/-!
# `sorted_firsts`: the x86 model's is `formal/`'s, and its members

`Vec::dedup_by_key` (the x86 model's `CovModel.dedup`, each index compared with the last kept) keeps what `formal/`'s
`sortedFirsts` keeps (each index compared with its predecessor, `dedupF`): `dedup_eq`. With the sort `orderByKey_eq`,
the x86 model's `PBModel.firsts` of the claims' bytes is `formal/`'s `sortedFirsts` (`firsts_eq`). Its members are the
first occurrences: an index is kept exactly when no earlier claim has its bytes (`mem_firsts`), each once
(`firsts_nodup`).
-/

@[expose] public section

namespace X86Bridge.Plan

open X86.Pilot.CovModel (dedup dedupFrom lexLe)
open X86.Pilot.PBModel (firsts cl)
open LeanVM.FvEntry (compareBytes)

section
variable (k : ℕ → List UInt8)

/-- Whether `formal/`'s dedup keeps `b` after `prev`: no predecessor, or one with other bytes. -/
def keepB (b : ℕ) : Option ℕ → Bool
  | some p => !(k p == k b)
  | none => true

/-- `formal/`'s dedup after `prev`: an index is kept unless its predecessor has its bytes. -/
def dedupF (prev : Option ℕ) (l : List ℕ) : List ℕ :=
  (l.zip (prev :: l.map some)).filterMap fun (i, prev) =>
    match prev with
    | some p => if k p == k i then none else some i
    | none => some i

theorem dedupF_nil (prev : Option ℕ) : dedupF k prev [] = [] := rfl

theorem dedupF_cons (prev : Option ℕ) (b : ℕ) (t : List ℕ) :
    dedupF k prev (b :: t) = (if keepB k b prev then [b] else []) ++ dedupF k (some b) t := by
  unfold dedupF
  rw [List.map_cons, List.zip_cons_cons, List.filterMap_cons]
  cases prev with
  | none => rfl
  | some p =>
    simp only [keepB]
    by_cases h : (k p == k b) = true
    · rw [ite_eq_left h]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]

theorem dedupFrom_eq : ∀ (t : List ℕ) (last p : ℕ), k last = k p →
    dedupFrom (fun a b => k a == k b) last t = dedupF k (some p) t
  | [], _, _, _ => rfl
  | b :: t, last, p, h => by
    rw [dedupF_cons, dedupFrom]
    simp only [keepB, h]
    by_cases hb : (k p == k b) = true
    · rw [ite_eq_left hb]
      simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, List.nil_append]
      exact dedupFrom_eq t last b (by rw [h]; exact beq_iff_eq.mp hb)
    · rw [ite_eq_right hb]
      simp only [hb, Bool.not_false, ite_true, List.singleton_append]
      rw [dedupFrom_eq t b b rfl]

/-- **The dedups agree.** -/
theorem dedup_eq (l : List ℕ) : dedup (fun a b => k a == k b) l = dedupF k none l := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [dedupF_cons, dedup, dedupFrom_eq k t a a rfl]
    rfl

theorem dedupF_sub : ∀ (prev : Option ℕ) (l : List ℕ), (dedupF k prev l).Sublist l
  | _, [] => List.Sublist.slnil
  | prev, b :: t => by
    rw [dedupF_cons]
    split
    · exact (dedupF_sub (some b) t).cons_cons b
    · exact (dedupF_sub (some b) t).cons b

/-! ## Members -/

theorem cmpI_ngt {a b : ℕ} (h : cmpI k a b = true) : compareBytes (k a) (k b) ≠ .gt := by
  unfold cmpI at h
  intro e
  rw [e] at h
  cases h

theorem cmpI_le {a b : ℕ} (h : cmpI k a b = true) (he : k a = k b) : a ≤ b := by
  unfold cmpI at h
  rw [he, (cmp_eq _ _).mpr rfl] at h
  simpa using h

/-- Between two indices of the same bytes in the order, the bytes are theirs. -/
theorem sandwich {p b x : ℕ} (h1 : cmpI k p b = true) (h2 : cmpI k b x = true) (he : k p = k x) : k b = k x := by
  have g1 := cmpI_ngt k h1
  have g2 := cmpI_ngt k h2
  rw [he, cmp_swap] at g1
  apply (cmp_eq _ _).mp
  cases e : compareBytes (k b) (k x) <;> rw [e] at g1 g2 <;> simp [Ordering.swap] at g1 g2 ⊢

/-- **An index is kept** exactly when it is the least of its bytes among the predecessor and the list. -/
theorem mem_dedupF : ∀ (l : List ℕ) (prev : Option ℕ), l.Pairwise (fun a b => cmpI k a b = true) → l.Nodup →
    (∀ p ∈ prev, p ∉ l ∧ ∀ y ∈ l, cmpI k p y = true) →
    ∀ x, x ∈ dedupF k prev l ↔ x ∈ l ∧ ∀ y ∈ prev.toList ++ l, k y = k x → x ≤ y
  | [], _, _, _, _, x => by simp [dedupF_nil]
  | b :: t, prev, hp, hn, hpr, x => by
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hn
    have ih := mem_dedupF t (some b) hp.2 hn.2 (fun p hp' => by
      cases hp'
      exact ⟨hn.1, hp.1⟩) x
    rw [dedupF_cons, List.mem_append, ih]
    -- `b`'s own condition is `keepB`.
    have hb : keepB k b prev = true ↔ ∀ y ∈ prev.toList ++ b :: t, k y = k b → b ≤ y := by
      cases prev with
      | none =>
        simp only [keepB, Option.toList_none, List.nil_append, true_iff, List.mem_cons]
        rintro y (rfl | hy) he
        · exact Nat.le_refl _
        · exact cmpI_le k (hp.1 y hy) he.symm
      | some p =>
        obtain ⟨hpl, hpy⟩ := hpr p rfl
        have hpb := hpy b List.mem_cons_self
        simp only [keepB, Option.toList_some, List.singleton_append, List.mem_cons, Bool.not_eq_true',
          beq_eq_false_iff_ne]
        constructor
        · rintro hne y (rfl | rfl | hy) he
          · exact absurd he hne
          · exact Nat.le_refl _
          · exact cmpI_le k (hp.1 y hy) he.symm
        · intro h e
          have h1 := h p (.inl rfl) e
          have h2 := cmpI_le k hpb e
          exact hpl (List.mem_cons.mpr (.inl (by omega)))
    constructor
    · rintro (hx | ⟨hxt, hx⟩)
      · split at hx
        · rename_i hk
          rw [List.mem_singleton] at hx
          subst hx
          exact ⟨List.mem_cons_self, hb.mp hk⟩
        · cases hx
      · refine ⟨List.mem_cons_of_mem _ hxt, fun y hy he => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exfalso
          cases prev with
          | none => cases hy
          | some p =>
            rw [Option.toList_some, List.mem_singleton] at hy
            subst hy
            have hbx := sandwich k ((hpr y rfl).2 b List.mem_cons_self) (hp.1 x hxt) he
            have h1 := hx b List.mem_cons_self hbx
            have h2 := cmpI_le k (hp.1 x hxt) hbx
            exact hn.1 (by rw [show b = x by omega]; exact hxt)
        · exact hx y hy he
    · rintro ⟨hx, hall⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · left
        rw [ite_eq_left (hb.mpr hall)]
        exact List.mem_singleton_self _
      · right
        exact ⟨hxt, fun y hy he => hall y (List.mem_append_right _ hy) he⟩

end

/-! ## `sorted_firsts` -/

theorem cl_eq {α : Type} (key : α → List UInt8) (claims : List α) :
    (fun i => (claims.map key).toArray.getD i []) = cl (claims.map key) := by
  funext i
  simp [cl, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **The x86 model's `firsts` of the claims' bytes is `formal/`'s `sortedFirsts`.** -/
theorem firsts_eq {α : Type} (key : α → List UInt8) (claims : List α) :
    firsts (claims.map key) = LeanVM.FvEntry.sortedFirsts key claims := by
  have e : LeanVM.FvEntry.sortedFirsts key claims =
      dedupF (fun i => (claims.map key).toArray.getD i []) none
        ((List.range claims.length).mergeSort (cmpI fun i => (claims.map key).toArray.getD i [])) := rfl
  rw [e, cl_eq]
  show dedup _ (X86.Pilot.CovModel.orderByKey (le86 (cl (claims.map key))) (claims.map key).length) = _
  rw [orderByKey_eq, dedup_eq, List.length_map]

theorem firsts_eq_dedupF (cs : List (List UInt8)) :
    firsts cs = dedupF (cl cs) none ((List.range cs.length).mergeSort (cmpI (cl cs))) := by
  show dedup _ (X86.Pilot.CovModel.orderByKey (le86 (cl cs)) cs.length) = _
  rw [orderByKey_eq, dedup_eq]

/-- **`firsts`' members**: the indices no earlier claim's bytes equal. -/
theorem mem_firsts (cs : List (List UInt8)) (x : ℕ) :
    x ∈ firsts cs ↔ x < cs.length ∧ ∀ y < cs.length, cl cs y = cl cs x → x ≤ y := by
  have hperm := List.mergeSort_perm (List.range cs.length) (cmpI (cl cs))
  rw [firsts_eq_dedupF, mem_dedupF _ _ none (List.pairwise_mergeSort (cmpI_trans _) (cmpI_total _) _)
    (hperm.nodup_iff.mpr List.nodup_range) (fun p hp => by cases hp)]
  simp only [Option.toList_none, List.nil_append, hperm.mem_iff, List.mem_range]

theorem firsts_nodup (cs : List (List UInt8)) : (firsts cs).Nodup := by
  rw [firsts_eq_dedupF]
  exact (dedupF_sub _ _ _).nodup ((List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range)

end X86Bridge.Plan

end
