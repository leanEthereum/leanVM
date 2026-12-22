module

public import ProverAsm.Model.Witness.Columns.Model
import Mathlib.Tactic.SplitIfs

/-!
# Blocks laid end to end

`stackOffsets` lays its blocks end to end from `0` in the order of its sort
(`stackOffsets_prefix`): block `order[k]` starts at the sum of the sizes before it
(`prefixSum`). Blocks laid end to end are disjoint (`eq_of_mem_block`) and cover the words up to
their total (`exists_mem_block`). `split_stack`'s loop (`carve`), walking them in the order of their
starts, hands each its block (`carve_prefix`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The sum of `f` over the first `k` entries of `order`. -/
def prefixSum (f : Nat → Nat) (order : List Nat) (k : Nat) : Nat := ((order.take k).map f).sum

theorem prefixSum_succ (f : Nat → Nat) (order : List Nat) (k : Nat) (hk : k < order.length) :
    prefixSum f order (k + 1) = prefixSum f order k + f order[k] := by
  simp only [prefixSum, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem prefixSum_mono (f : Nat → Nat) (order : List Nat) {k k' : Nat} (h : k ≤ k') :
    prefixSum f order k ≤ prefixSum f order k' := by
  unfold prefixSum
  rw [show k' = k + (k' - k) by omega, List.take_add, List.map_append, List.sum_append]
  omega

theorem prefixSum_length (f : Nat → Nat) (order : List Nat) :
    prefixSum f order order.length = (order.map f).sum := by
  simp [prefixSum]

/-! ## `stackOffsets` -/

private theorem stackFold (f : Nat → Nat) : ∀ (order offs : List Nat) (t : Nat), order.Nodup →
    (∀ i ∈ order, i < offs.length) →
    let r := order.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + f i)) (offs, t)
    r.1.length = offs.length ∧ r.2 = t + (order.map f).sum ∧
      ∀ k (hk : k < order.length), r.1.getD order[k] 0 = t + prefixSum f order k
  | [], offs, t, _, _ => by simp
  | i :: rest, offs, t, hnd, hlt => by
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨h1, h2, h3⟩ := stackFold f rest (offs.set i t) (t + f i) hnd'.2
      (fun j hj ↦ by simpa using hlt j (by simp [hj]))
    simp only [List.foldl_cons, List.length_set] at h1 h2 h3 ⊢
    refine ⟨h1, by simp [h2]; omega, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, prefixSum, List.take_zero, List.map_nil, List.sum_nil,
        Nat.add_zero]
      -- `i` is not in `rest`, so the later steps keep its offset
      have keep : ∀ (o : List Nat) (offs' : List Nat) (t' : Nat), i ∉ o →
          (o.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + f i)) (offs', t')).1.getD i 0 =
            offs'.getD i 0 := by
        intro o
        induction o with
        | nil => simp
        | cons a o ih =>
          intro offs' t' hi
          simp only [List.foldl_cons]
          rw [ih _ _ (fun h ↦ hi (by simp [h]))]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
          have : a ≠ i := fun h ↦ hi (by simp [h])
          simp [this]
      rw [keep rest _ _ hnd'.1]
      simp [List.getD_eq_getElem?_getD, hlt i (by simp)]
    · simp only [List.getElem_cons_succ]
      rw [h3 k (by simpa using hk)]
      simp [prefixSum, List.take_succ_cons]
      omega

private theorem prefix_of_perm (sizes order : List Nat) (hp : order.Perm (List.range sizes.length)) :
    let r := order.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
      (List.replicate sizes.length 0, 0)
    r.1.length = sizes.length ∧ log2Ceil r.2 = log2Ceil (order.map (2 ^ sizes.getD · 0)).sum ∧
      ∀ k (hk : k < order.length), r.1.getD order[k] 0 = prefixSum (2 ^ sizes.getD · 0) order k := by
  obtain ⟨h1, h2, h3⟩ := stackFold (2 ^ sizes.getD · 0) order (List.replicate sizes.length 0) 0
    (hp.nodup_iff.mpr List.nodup_range) (fun i hi ↦ by simpa using hp.subset hi)
  refine ⟨by simpa using h1, by rw [h2, Nat.zero_add], fun k hk ↦ ?_⟩
  simpa using h3 k hk

/-- **`stackOffsets` lays its blocks end to end**: in the order of its sort, a permutation of the
blocks, block `order[k]` starts at the sum of the sizes `2^sizes[i]` before it; the total's log is
the second component. -/
theorem stackOffsets_prefix (sizes : List Nat) :
    ∃ order : List Nat, order.Perm (List.range sizes.length) ∧
      (stackOffsets sizes).1.length = sizes.length ∧
      (stackOffsets sizes).2 = log2Ceil (order.map (2 ^ sizes.getD · 0)).sum ∧
      ∀ k (hk : k < order.length),
        (stackOffsets sizes).1.getD order[k] 0 = prefixSum (2 ^ sizes.getD · 0) order k := by
  unfold stackOffsets
  exact ⟨_, List.mergeSort_perm _ _, prefix_of_perm sizes _ (List.mergeSort_perm _ _)⟩

/-! ## Blocks laid end to end -/

section Blocks

variable (f : Nat → Nat) (order : List Nat)

/-- **Blocks laid end to end cover their total**: a word below it is in some block. -/
theorem exists_mem_block {p : Nat} (hp : p < (order.map f).sum) :
    ∃ k, ∃ hk : k < order.length, prefixSum f order k ≤ p ∧ p < prefixSum f order k + f order[k] := by
  rw [← prefixSum_length] at hp
  have : ∀ n ≤ order.length, p < prefixSum f order n →
      ∃ k, ∃ hk : k < order.length, prefixSum f order k ≤ p ∧ p < prefixSum f order k + f order[k] := by
    intro n
    induction n with
    | zero => intro _ h; simp [prefixSum] at h
    | succ n ih =>
      intro hn h
      by_cases h' : p < prefixSum f order n
      · exact ih (by omega) h'
      · refine ⟨n, by omega, by omega, ?_⟩
        rwa [← prefixSum_succ f order n (by omega)]
  exact this _ (Nat.le_refl _) hp

/-- **Blocks laid end to end are disjoint**: a word is in one block at most. -/
theorem eq_of_mem_block {p k k' : Nat} (hk : k < order.length) (hk' : k' < order.length)
    (h : prefixSum f order k ≤ p ∧ p < prefixSum f order k + f order[k])
    (h' : prefixSum f order k' ≤ p ∧ p < prefixSum f order k' + f order[k']) : k = k' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hlt
  · have := prefixSum_mono f order (show k + 1 ≤ k' by omega)
    rw [prefixSum_succ f order k hk] at this; omega
  · exact heq
  · have := prefixSum_mono f order (show k' + 1 ≤ k by omega)
    rw [prefixSum_succ f order k' hk'] at this; omega

/-- A block ends by the total. -/
theorem block_end_le {k : Nat} (hk : k < order.length) :
    prefixSum f order k + f order[k] ≤ (order.map f).sum := by
  rw [← prefixSum_succ f order k hk, ← prefixSum_length]
  exact prefixSum_mono f order (by omega)

end Blocks

/-! ## `split_stack`'s loop -/

/-- **`carve` along blocks laid end to end** from `t`, each entry `(i, p)` the column `i` at the
placement `p`: it succeeds when they fit in `qLen`, and hands column `i` its block. -/
theorem carve_prefix (qLen : Nat) : ∀ (l : List (Nat × Placement)) (wins : Array Win) (t : Nat),
    (∀ k (hk : k < l.length), l[k].2.index = t + prefixSum (2 ^ ·) (l.map (·.2.variableCount)) k) →
    t + ((l.map (·.2.variableCount)).map (2 ^ ·)).sum ≤ qLen →
    carve qLen l wins t = some (l.foldl (fun wins (i, p) ↦
      wins.set! i ⟨.stack, p.index, 2 ^ p.variableCount⟩) wins,
      t + ((l.map (·.2.variableCount)).map (2 ^ ·)).sum)
  | [], wins, t, _, _ => by simp [carve]
  | (i, p) :: rest, wins, t, hix, hfit => by
    have h0 := hix 0 (by simp)
    simp only [List.getElem_cons_zero, prefixSum, List.take_zero, List.map_nil, List.sum_nil,
      Nat.add_zero] at h0
    simp only [List.map_cons, List.sum_cons] at hfit
    have hc : p.index = t ∧ t + 2 ^ p.variableCount ≤ qLen := ⟨h0, by omega⟩
    simp only [carve, hc, and_self, ↓reduceIte]
    rw [carve_prefix qLen rest _ _ (fun k hk ↦ ?_) (by omega)]
    · simp [h0, Nat.add_assoc]
    · have := hix (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, prefixSum, List.map_cons, List.take_succ_cons,
        List.sum_cons] at this
      simp only [prefixSum]
      omega

end ProverAsm.Model.Witness.Columns

end
