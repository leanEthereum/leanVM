module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Keys
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SearchKit

/-!
# `Form::add_scaled`: `other`'s entry `k` in memory

`kv_entry`: the entry `k` of a tree (counted from `0`) is the key at its index in the node `kvAt`
names: its buffer and monomial a `Vec<usize>` there, the buffer a block of the tree, its coefficient the
value. As DropForms'
`key_at`, on `Node.entries` in place of the keys' buffers.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf.DyingNext
open ProverAsm.Bus.X64.LayoutOf.DropForms (weave_getElem?)

@[expose] public section

/-- **The entry `k`** (counted from `0`) is the key at its index in the node `kvAt` names, a node of
at most eleven keys: its buffer (a block of the tree) and monomial, its coefficient. -/
theorem kv_entry {d : DataMem} : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)) (k : Nat),
    NodeAt d h par n → k < count n →
    ∃ kv : KV, n.entries[k]? = some kv.2 ∧ (kvAt n h k).2.2 < 11 ∧
      UsizesAt d (off (kvAt n h k).1 (8 + 24 * (kvAt n h k).2.2)) kv.1 kv.2.1 ∧
      (kv.1.cap ≠ 0 → (kv.1.ptr, 8 * kv.1.cap) ∈ n.blocks) ∧
      Statement.Bus.EsAt d (off (kvAt n h k).1 (272 + 24 * (kvAt n h k).2.2)) [kv.2.2]
  | .mk a keys edges, h, par, k, hn, hk => by
    rw [NodeAt.eq_def] at hn
    obtain ⟨h11, -, -, hkeys, h0, hint⟩ := hn
    rw [kvAt_mk, entries_mk]
    by_cases he : edges = []
    · subst he
      rw [count_mk (.inl rfl)] at hk
      simp only [↓reduceIte] at hk
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, List.map_nil, Node.weave]
      exact ⟨keys[k], by simp [hk], by omega, (hkeys k hk).1, node_blocks.2 k hk, (hkeys k hk).2⟩
    · have hh : 0 < h := by
        rcases Nat.eq_zero_or_pos h with h0' | h0'
        · exact absurd (h0 h0') he
        · exact h0'
      obtain ⟨hlen, hj⟩ := hint hh
      have hne : edges.map count ≠ [] := by simpa using he
      have hcnt := hk
      rw [count_mk (.inr hlen)] at hcnt
      simp only [he, ↓reduceIte] at hcnt
      have ht0 := (lt_total_iff hne k).mp (by rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      have hcs : (edges.map Node.entries).map List.length = edges.map count := by
        simp only [List.map_map]; rfl
      rw [weave_getElem? _ _ k (by simp [hlen]), hcs]
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < count edges[i] ∨ i + 1 < edges.length := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      have hgd : (edges.map Node.entries).getD i [] = edges[i].entries := by simp [hp]
      simp only [hp, ↓reduceDIte, hgd]
      by_cases hr : r < count edges[i]
      · have hr' : r < edges[i].entries.length := hr
        simp only [hr, hr', ↓reduceIte]
        obtain ⟨kv, h1, h2, h3, h4, h5⟩ := kv_entry edges[i] (h - 1) (some (a, i)) r (hj i hp).2 hr
        exact ⟨kv, h1, h2, h3, fun hc => child_blocks hp (h4 hc), h5⟩
      · have hr' : ¬r < edges[i].entries.length := hr
        simp only [hr, hr', ↓reduceIte]
        have hi : i < keys.length := by omega
        exact ⟨keys[i], by simp [hi], by omega, (hkeys i hi).1, node_blocks.2 i hi, (hkeys i hi).2⟩
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
