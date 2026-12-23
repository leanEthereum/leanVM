module

public import ProverAsm.Model.Witness.Columns.Model

/-!
# `split_stack`'s order, from any sort

`split_stack` sorts the placed columns by `p.index` with `sort_unstable_by_key`, so the order it walks is some
permutation of the placed columns sorted by index, not necessarily `placedOrder`'s (a stable merge sort). When
`carve` then succeeds along it, the indices are distinct (each is the slots placed so far, which grow), so that
permutation is `placedOrder`'s (`eq_placedOrder_of_carve`). A run that does not carve fails, and the model with it.

- `carve_lt`: `carve` succeeds only along strictly increasing indices, from `placed` on;
- `eq_placedOrder_of_carve`: a sorted permutation of the placed columns along which `carve` succeeds is
  `placedOrder`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM.Protocol.Verifier (Placement)

/-- A placed column's key, `p.index`. -/
abbrev key (x : Nat × Placement) : Nat := x.2.index

/-- **`carve` succeeds only along strictly increasing indices**, each from `placed` on. -/
theorem carve_lt (qLen : Nat) : ∀ (l : List (Nat × Placement)) (wins : Array Win) (placed : Nat)
    {r : Array Win × Nat}, carve qLen l wins placed = some r →
    (∀ x ∈ l, placed ≤ key x) ∧ l.Pairwise (fun a b => key a < key b)
  | [], _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | (i, p) :: rest, wins, placed, r, h => by
    simp only [carve] at h
    split at h
    · rename_i hc
      obtain ⟨hge, hlt⟩ := carve_lt qLen rest _ _ h
      have hpos : 0 < 2 ^ p.variableCount := Nat.two_pow_pos _
      refine ⟨fun x hx => ?_, List.Pairwise.cons (fun x hx => ?_) hlt⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_of_eq hc.1.symm
        · have := hge x hx
          omega
      · have := hge x hx
        show p.index < key x
        omega
    · cases h

/-- Two permutations strictly sorted by a key are equal. -/
theorem eq_of_perm_of_lt {f : Nat × Placement → Nat} : ∀ {l1 l2 : List (Nat × Placement)}, l1.Perm l2 →
    l1.Pairwise (fun a b => f a < f b) → l2.Pairwise (fun a b => f a < f b) → l1 = l2
  | [], _, hp, _, _ => hp.nil_eq
  | a :: t1, [], hp, _, _ => absurd hp.eq_nil (List.cons_ne_nil _ _)
  | a :: t1, b :: t2, hp, h1, h2 => by
    have hab : a = b := by
      refine Classical.byContradiction fun hne => ?_
      have ha : a ∈ t2 := (List.mem_cons.mp (hp.subset List.mem_cons_self)).resolve_left hne
      have hb : b ∈ t1 := (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).resolve_left (Ne.symm hne)
      have := (List.pairwise_cons.mp h1).1 b hb
      have := (List.pairwise_cons.mp h2).1 a ha
      omega
    subst hab
    rw [eq_of_perm_of_lt (List.perm_cons a |>.mp hp) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2]

/-- **A sorted permutation of the placed columns along which `carve` succeeds is `placedOrder`**: its indices are
distinct, so it is the one permutation sorted by them. -/
theorem eq_placedOrder_of_carve {pl : List (Option Placement)} {ys : List (Nat × Placement)}
    (hp : ys.Perm (placedOrder pl)) (qLen : Nat) {wins : Array Win} {r : Array Win × Nat}
    (hc : carve qLen ys wins 0 = some r) : ys = placedOrder pl := by
  have hlt := (carve_lt qLen ys wins 0 hc).2
  have hle : (placedOrder pl).Pairwise (fun a b => key a ≤ key b) :=
    (List.pairwise_mergeSort (le := fun a b : Nat × Placement => decide (a.2.index ≤ b.2.index))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp fun h => by simpa using h
  have hnd : ((placedOrder pl).map key).Nodup :=
    (hp.map key).nodup_iff.mp (List.pairwise_map.mpr (hlt.imp Nat.ne_of_lt))
  exact eq_of_perm_of_lt hp hlt ((List.pairwise_and_iff.mpr ⟨hle, List.pairwise_map.mp hnd⟩).imp
    fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne h1 h2)

end ProverAsm.Model.Witness.Columns

end
