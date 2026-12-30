/-
  LeanVM.Facts.SortDedup

  The statement's `sortDedup` is strictly sorted and keeps one element per key; the claims' keys
  are injective, so `Request.held` and the kept signatures hold exactly the inputs' claims.
-/

module

public import Spec.Aggregate.Prover

public section

namespace LeanVM.Aggregate

open LeanVM.Node

section Dedup

variable {α : Type} (key : α → List UInt8)

/-- `dedup` drops the second of two equal keys. -/
private theorem dedup_cons_cons_eq {a b : α} {rest : List α} (h : key a = key b) :
    sortDedup.dedup key (a :: b :: rest) = sortDedup.dedup key (a :: rest) := by
  simp [sortDedup.dedup, h]

/-- `dedup` keeps both of two different keys. -/
private theorem dedup_cons_cons_ne {a b : α} {rest : List α} (h : ¬ key a = key b) :
    sortDedup.dedup key (a :: b :: rest) = a :: sortDedup.dedup key (b :: rest) := by
  simp [sortDedup.dedup, h]

/-- `dedup` keeps the head of a nonempty list. -/
private theorem dedup_cons_head (a : α) (l : List α) : ∃ t, sortDedup.dedup key (a :: l) = a :: t := by
  induction l generalizing a with
  | nil => exact ⟨[], by simp [sortDedup.dedup]⟩
  | cons b rest ih =>
    by_cases h : key a = key b
    · rw [dedup_cons_cons_eq key h]
      exact ih a
    · exact ⟨sortDedup.dedup key (b :: rest), dedup_cons_cons_ne key h⟩

/-- `dedup` only drops elements. -/
private theorem mem_dedup {x : α} (l : List α) : x ∈ sortDedup.dedup key l → x ∈ l := by
  cases l with
  | nil => simp [sortDedup.dedup]
  | cons a l =>
    induction l generalizing a with
    | nil => simp [sortDedup.dedup]
    | cons b rest ih =>
      intro hx
      by_cases h : key a = key b
      · rw [dedup_cons_cons_eq key h] at hx
        rcases List.mem_cons.mp (ih a hx) with h1 | h1
        · simp [h1]
        · simp [h1]
      · rw [dedup_cons_cons_ne key h, List.mem_cons] at hx
        rcases hx with h1 | hx
        · simp [h1]
        · rcases List.mem_cons.mp (ih b hx) with h1 | h1
          · simp [h1]
          · simp [h1]

/-- `dedup` keeps a member of each key. -/
private theorem exists_mem_dedup (l : List α) :
    ∀ x ∈ l, ∃ y ∈ sortDedup.dedup key l, key y = key x := by
  cases l with
  | nil => simp
  | cons a l =>
    induction l generalizing a with
    | nil =>
      intro x hx
      obtain rfl : x = a := by simpa using hx
      exact ⟨x, by simp [sortDedup.dedup], rfl⟩
    | cons b rest ih =>
      intro x hx
      by_cases h : key a = key b
      · rw [dedup_cons_cons_eq key h]
        rcases List.mem_cons.mp hx with h1 | h1
        · exact ih a x (by simp [h1])
        · rcases List.mem_cons.mp h1 with h2 | h2
          · obtain ⟨y, hy, hk⟩ := ih a a (by simp)
            exact ⟨y, hy, by rw [hk, h2, h]⟩
          · exact ih a x (by simp [h2])
      · rw [dedup_cons_cons_ne key h]
        rcases List.mem_cons.mp hx with h1 | h1
        · exact ⟨a, by simp, by rw [h1]⟩
        · obtain ⟨y, hy, hk⟩ := ih b x h1
          exact ⟨y, List.mem_cons_of_mem _ hy, hk⟩

/-- `dedup` of a list sorted by `≤` on the keys is strictly sorted. -/
private theorem strictlySorted_dedup (l : List α) (hl : l.Pairwise fun a b ↦ key a ≤ key b) :
    StrictlySorted key (sortDedup.dedup key l) = true := by
  cases l with
  | nil => simp [sortDedup.dedup, StrictlySorted]
  | cons a l =>
    induction l generalizing a with
    | nil => simp [sortDedup.dedup, StrictlySorted]
    | cons b rest ih =>
      have hl' := List.pairwise_cons.mp hl
      have h_a_rest : (a :: rest).Pairwise fun a b ↦ key a ≤ key b :=
        List.pairwise_cons.mpr ⟨fun x hx ↦ hl'.1 x (List.mem_cons_of_mem _ hx),
          (List.pairwise_cons.mp hl'.2).2⟩
      have h_b_rest : (b :: rest).Pairwise fun a b ↦ key a ≤ key b := hl'.2
      by_cases h : key a = key b
      · rw [dedup_cons_cons_eq key h]
        exact ih a h_a_rest
      · have h_le : key a ≤ key b := hl'.1 b (by simp)
        have h_lt : key a < key b := by
          rcases List.le_iff_lt_or_eq.mp h_le with h_lt | h_eq
          · exact h_lt
          · exact absurd h_eq h
        obtain ⟨t, ht⟩ := dedup_cons_head key b rest
        have h_tail := ih b h_b_rest
        rw [dedup_cons_cons_ne key h]
        rw [ht] at h_tail ⊢
        simp [StrictlySorted, h_lt, h_tail]

end Dedup

variable {α : Type} {key : α → List UInt8} {l : List α}

/-- `sortDedup` is strictly sorted by its key. -/
theorem strictlySorted_sortDedup (key : α → List UInt8) (l : List α) :
    StrictlySorted key (sortDedup key l) = true := by
  have h_pairwise : (l.mergeSort fun a b ↦ decide (key a ≤ key b)).Pairwise fun a b ↦ key a ≤ key b := by
    have := List.pairwise_mergeSort (le := fun a b ↦ decide (key a ≤ key b))
      (fun a b c hab hbc ↦ by simpa using List.le_trans (by simpa using hab) (by simpa using hbc))
      (fun a b ↦ by simpa using List.le_total (key a) (key b)) l
    simpa using this
  exact strictlySorted_dedup key _ h_pairwise

/-- The members of `sortDedup` are members of the list. -/
theorem mem_of_mem_sortDedup {a : α} (h : a ∈ sortDedup key l) : a ∈ l :=
  List.mem_mergeSort.mp (mem_dedup key _ h)

/-- Each member of a list has a member of `sortDedup` with its key. -/
theorem exists_mem_sortDedup {a : α} (h : a ∈ l) : ∃ b ∈ sortDedup key l, key b = key a :=
  exists_mem_dedup key _ a (List.mem_mergeSort.mpr h)

/-- With a key injective on the list, `sortDedup` has the list's members. -/
theorem mem_sortDedup_iff (h_inj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) {a : α} :
    a ∈ sortDedup key l ↔ a ∈ l := by
  refine ⟨mem_of_mem_sortDedup, fun ha ↦ ?_⟩
  obtain ⟨b, hb, hk⟩ := exists_mem_sortDedup (key := key) ha
  obtain rfl := h_inj b (mem_of_mem_sortDedup hb) a ha hk
  exact hb

/-- A strictly sorted list is strictly increasing in the key at every pair. -/
theorem pairwise_of_strictlySorted {l : List α} (h : StrictlySorted key l = true) :
    l.Pairwise fun a b ↦ key a < key b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b rest =>
      simp only [StrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have h_tail := ih h.2
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, h_tail⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact List.lt_trans h.1 (List.rel_of_pairwise_cons h_tail hx)

/-- A strictly sorted list has no repeats. -/
theorem nodup_of_strictlySorted {l : List α} (h : StrictlySorted key l = true) : l.Nodup := by
  refine List.Pairwise.imp ?_ (pairwise_of_strictlySorted h)
  intro a b hab hEq
  subst hEq
  exact List.lt_irrefl _ hab

/-! ## Claim keys -/

/-- Two 40-byte vectors' lists, appended, determine both. -/
private theorem vector_eq_of_append_eq {a b c d : Vector UInt8 40} (h : a.toList ++ b.toList = c.toList ++ d.toList) :
    a = c ∧ b = d := by
  have h_len : a.toList.length = c.toList.length := by simp
  obtain ⟨h_ac, h_bd⟩ := List.append_inj h h_len
  exact ⟨Vector.toList_inj.mp h_ac, Vector.toList_inj.mp h_bd⟩

/-- A leanXMSS claim is determined by its key. -/
theorem LeanXmssClaim.key_injective : Function.Injective LeanXmssClaim.key := by
  rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨d⟩⟩ h
  obtain ⟨rfl, rfl⟩ := vector_eq_of_append_eq h
  rfl

/-- A leanSPHINCS claim is determined by its key. -/
theorem LeanSphincsClaim.key_injective : Function.Injective LeanSphincsClaim.key := by
  rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨d⟩⟩ h
  obtain ⟨rfl, rfl⟩ := vector_eq_of_append_eq h
  rfl

/-! ## The claims a request holds -/

/-- The claims a request holds are sorted. -/
theorem sorted_held (request : Request) : request.held.Sorted = true := by
  simp only [AggregateClaims.Sorted, Bool.and_eq_true]
  exact ⟨⟨strictlySorted_sortDedup _ _, strictlySorted_sortDedup _ _⟩, strictlySorted_sortDedup _ _⟩

/-- A leanXMSS claim is held exactly when a raw signature or a child's claims has it. -/
theorem mem_held_xmss (request : Request) (claim : LeanXmssClaim) :
    claim ∈ request.held.xmss ↔
      claim ∈ request.rawXmss.map Prod.fst ∨ ∃ p ∈ request.children, claim ∈ p.1.xmss := by
  unfold Request.held
  rw [mem_sortDedup_iff (fun a _ b _ h ↦ LeanXmssClaim.key_injective h)]
  simp only [List.mem_append, List.mem_flatMap]

/-- A leanSPHINCS claim is held exactly when a raw signature or a child's claims has it. -/
theorem mem_held_sphincs (request : Request) (claim : LeanSphincsClaim) :
    claim ∈ request.held.sphincs ↔
      claim ∈ request.rawSphincs.map Prod.fst ∨ ∃ p ∈ request.children, claim ∈ p.1.sphincs := by
  unfold Request.held
  rw [mem_sortDedup_iff (fun a _ b _ h ↦ LeanSphincsClaim.key_injective h)]
  simp only [List.mem_append, List.mem_flatMap]

/-- A leanPCS statement is held exactly when it is the raw statement or a child's claims have it. -/
theorem mem_held_leanPcs (request : Request) (statement : LeanPcs.Statement) :
    statement ∈ request.held.leanPcs ↔
      statement ∈ LeanPcs.statement (request.rawLeanPcs.map (·.claim)) ∨
        ∃ p ∈ request.children, statement ∈ p.1.leanPcs := by
  unfold Request.held
  rw [mem_sortDedup_iff (fun a _ b _ h ↦ Vector.toList_inj.mp h)]
  simp only [List.mem_append, List.mem_flatMap, Option.mem_toList, Option.mem_def]

/-! ## The raw signatures a request keeps -/

/-- Each raw leanXMSS claim is a kept signature's. -/
theorem mem_xmssSignatures_of_mem_rawXmss {request : Request} {claim : LeanXmssClaim}
    (h : claim ∈ request.rawXmss.map Prod.fst) : claim ∈ request.xmssSignatures.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hk⟩ := exists_mem_sortDedup
    (key := fun p : LeanXmssClaim × LeanXmss.Signature ↦ LeanXmssClaim.key p.1) hp
  exact List.mem_map.mpr ⟨q, hq, LeanXmssClaim.key_injective hk⟩

/-- Each raw leanSPHINCS claim is a kept signature's. -/
theorem mem_sphincsSignatures_of_mem_rawSphincs {request : Request} {claim : LeanSphincsClaim}
    (h : claim ∈ request.rawSphincs.map Prod.fst) :
    claim ∈ request.sphincsSignatures.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hk⟩ := exists_mem_sortDedup
    (key := fun p : LeanSphincsClaim × Sphincs.Signature ↦ LeanSphincsClaim.key p.1) hp
  exact List.mem_map.mpr ⟨q, hq, LeanSphincsClaim.key_injective hk⟩

end LeanVM.Aggregate
