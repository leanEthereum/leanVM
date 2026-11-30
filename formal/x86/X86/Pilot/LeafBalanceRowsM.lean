module

public import X86.Pilot.LeafBalanceCuts

/-!
# `prove_balance`: the levels and the rows, multiples of `BLOCK` values

`pad` and `products` leave a multiple of 128 values (`lev_mod`), so every level the layers pop does (`rm_stacks`), and
the rows a layer pops (`rowsM_pop`).
-/

namespace X86.Pilot.LeafBalanceCuts

open X86.Model X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel

@[expose] public section

theorem nextMul_mod (n : Nat) : nextMul n 128 % 128 = 0 := by
  unfold nextMul; split <;> omega

theorem nextMul_ge (n : Nat) : n ≤ nextMul n 128 := by
  unfold nextMul; split <;> omega

theorem len_flatMap8 {f : Nat → List V} (hf : ∀ k, (f k).length = 8) :
    ∀ N, ((List.range N).flatMap f).length = 8 * N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, len_flatMap8 hf N]
    simp [hf]
    omega

theorem products_len (vals : List V) (ones : Ones) :
    (products vals ones).length = nextMul (vals.length / 4) 128 := by
  unfold products
  rw [len_flatMap8 (fun k => by split <;> simp)]
  have := nextMul_mod (vals.length / 4)
  omega

theorem lev_mod (leaves : List V) (ones : Ones) : ∀ l, (lev leaves ones l).length % 128 = 0
  | 0 => by
    rw [lev]
    unfold padL
    rw [List.length_append, List.length_replicate]
    have := nextMul_ge leaves.length
    have := nextMul_mod leaves.length
    omega
  | l + 1 => by
    rw [lev, products_len]
    exact nextMul_mod _

theorem rm_stackOf {mu : Nat} {ls : List (List V × Ones)} (h : ∀ lv ∈ ls, lv.1.length % 128 = 0) :
    ∀ lv ∈ stackOf mu ls, lv.1.length % 128 = 0 := by
  have hd : ∀ lv ∈ ls.dropLast, lv.1.length % 128 = 0 := fun lv hl => h lv (List.dropLast_subset _ hl)
  have ht : ((ls.getLast?.map (·.1)).getD []).length % 128 = 0 := by
    cases hg : ls.getLast? with
    | none => rfl
    | some x => exact h x (List.mem_of_getLast? hg)
  intro lv hl
  unfold stackOf at hl
  split at hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact hd lv hl
    · rw [List.mem_singleton] at hl
      subst hl
      exact ht
  · exact hd lv hl

/-- **Every level the layers pop**, a multiple of 128 values. -/
theorem rm_stacks (I : In) (al : List V) (be : V) : RM (stacksT I al be) := fun t ht lv hl => by
  have e : (stacksT I al be).getD t [] = stackOf (muP I al be) (levelsT I al be t) := by
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> rfl
  rw [e] at hl
  refine rm_stackOf (fun lv hl => ?_) lv hl
  unfold levelsT levelsOf at hl
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
  exact lev_mod _ _ l

/-- **The rows a layer pops**, multiples of 128 values. -/
theorem rowsM_pop {ls : List (List (List V × Ones))} (h : RM ls) : RowsM (popL ls) := fun t ht => by
  have hm := h t ht
  simp only [popL, List.getD_eq_getElem?_getD, List.getElem?_map] at hm ⊢
  cases hl : ls[t]? with
  | none => rfl
  | some l =>
    rw [hl, Option.getD_some] at hm
    rw [Option.map_some, Option.getD_some]
    cases hg : l.getLast? with
    | none => rfl
    | some x => exact hm x (List.mem_of_getLast? hg)

end

end X86.Pilot.LeafBalanceCuts
