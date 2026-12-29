module

public import Bridge.Elf.ElfWitness

/-!
# Lists joined from checked parts

What the generated checks of the inventory (`Parsed/`) use: `drop_step` joins the parts of a function's code, and
`eraseDups_at` gives `eraseDups` of a list of tables from their places in another one, whose labels are distinct by
`nodup_of_places`.
-/

namespace ProverAsm.Inventory

open NativeRustc.ElfWitness (labelKey)

public section

/-- A list from `a` on, from its next `n` elements and the list after them. -/
theorem drop_step {α : Type} {l p q : List α} {a n : Nat} (h : (l.drop a).take n = p) (h' : l.drop (a + n) = q) :
    l.drop a = p ++ q := by
  rw [← h, ← h', ← List.drop_drop, List.take_append_drop]

private theorem filter_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} {a : α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = f a → x = a) →
      (xs.map f).filter (fun b => !b == f a) = (xs.filter fun b => !b == a).map f
  | [], _ => rfl
  | x :: xs, h => by
    have ih := filter_map_inj (f := f) (a := a) (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases e : x = a
    · subst e; simp [ih]
    · have : f x ≠ f a := fun e' => e (h x List.mem_cons_self e')
      simp [ih, e, this]

private theorem eraseDups_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} (n : Nat) :
    ∀ xs : List α, xs.length ≤ n → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      (xs.map f).eraseDups = xs.eraseDups.map f := by
  induction n with
  | zero => intro xs h _; obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp h); rfl
  | succ n ih =>
    intro xs hl hinj
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons,
        filter_map_inj fun x hx => hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self]
      rw [ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hl)) fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1) y
          (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1)]

/-- The labels of `T` are distinct if `g` finds the place of each from its key. The kernel decides the hypothesis in
one pass over `T`, and compares numbers, not strings. -/
theorem nodup_of_places {β : Type} {T : List (String × β)} {g : Nat → Nat} {n : Nat}
    (h : (T.map fun t => g (labelKey t.1)) = List.range n) : (T.map fun t => t.1).Nodup := by
  have h2 : ((T.map fun t => t.1).map fun s => g (labelKey s)).Nodup := by
    rw [List.map_map]
    exact h ▸ List.nodup_range
  exact List.Pairwise.of_map _ (fun _ _ hn e => hn (congrArg (fun s => g (labelKey s)) e)) h2

/-- The elements of `T` at its first `n` places. -/
theorem map_getD_range {α : Type} {T : List α} {d : α} {n : Nat} (h : n ≤ T.length) :
    ((List.range n).map fun i => T.getD i d) = T.take n := by
  refine List.ext_getElem (by simp [Nat.min_eq_left h]) fun i h1 _ => ?_
  have : i < n := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le this h)]

/-- `eraseDups` of the elements of `T` at some places, from `eraseDups` of the places, if the labels of `T` are
distinct. -/
theorem eraseDups_at {T : List (String × List UInt8)} (hT : (T.map fun t => t.1).Nodup) {idx : List Nat}
    (hi : ∀ i ∈ idx, i < T.length) :
    (idx.map fun i => T.getD i ("", [])).eraseDups = idx.eraseDups.map fun i => T.getD i ("", []) := by
  refine eraseDups_map _ idx (Nat.le_refl _) fun x hx y hy h => ?_
  have hx := hi x hx
  have hy := hi y hy
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
    Option.getD_some] at h
  exact (hT.getElem_inj (hi := by simpa using hx) (hj := by simpa using hy)).mp (by simp [h])

end

end ProverAsm.Inventory
