module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Descent

/-!
# `drop_glue::<[Form]>`'s model: the keys' buffers

Dropping a `Form` hands each key's buffer to `free` after its entry, so the model needs the keys in
entry order (`keyBufs`, woven as `Node.entries` is): the entry `k`'s key is in the node `kvAt`
names, at its index (`key_at`). A tree's blocks are its nodes' and its keys' buffers' (`blocks_perm`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf.DyingNext

/-! ## Weaving -/

/-- **The woven list's `k`th element**: in the child `pick` names, or the key after it. -/
theorem weave_getElem? {α : Type} : ∀ (cs : List (List α)) (ks : List α) (k : Nat),
    cs.length = ks.length + 1 →
    (Node.weave cs ks)[k]? =
      if (pick (cs.map List.length) k).2 < (cs.getD (pick (cs.map List.length) k).1 []).length then
        (cs.getD (pick (cs.map List.length) k).1 [])[(pick (cs.map List.length) k).2]?
      else ks[(pick (cs.map List.length) k).1]?
  | [c], [], k, _ => by
    simp only [Node.weave, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
      List.map_nil, pick_one, List.getD_cons_zero, List.getElem?_nil]
    split
    · rfl
    · exact List.getElem?_eq_none (by omega)
  | c :: c' :: cs, x :: ks, k, h => by
    have ih := weave_getElem? (c' :: cs) ks (k - c.length - 1) (by simpa using h)
    simp only [Node.weave, List.map_cons, pick_cons_cons]
    by_cases hk : k ≤ c.length
    · simp only [hk, ↓reduceIte, List.getD_cons_zero]
      split
      · rw [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega), show k - c.length = 0 by omega]
        rfl
    · simp only [hk, ↓reduceIte, List.getD_cons_succ, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega), show k - c.length = k - c.length - 1 + 1 by omega,
        List.getElem?_cons_succ, show k - c.length - 1 + 1 - 1 = k - c.length - 1 by omega]
      simpa only [List.map_cons] using ih
  | [], _, _, h => by simp at h
  | [_], _ :: _, _, h => by simp at h
  | _ :: _ :: _, [], _, h => by simp at h

/-- Woven lists of the same shape have the same length. -/
theorem weave_length_congr {α β : Type} : ∀ (cs : List (List α)) (ks : List α) (cs' : List (List β))
    (ks' : List β), cs.map List.length = cs'.map List.length → ks.length = ks'.length →
    (Node.weave cs ks).length = (Node.weave cs' ks').length
  | [], ks, [], ks', _, hk => by simpa [Node.weave] using hk
  | c :: cs, [], c' :: cs', [], hc, _ => by
    simp only [Node.weave, List.length_flatten]
    rw [hc]
  | c :: cs, k :: ks, c' :: cs', k' :: ks', hc, hk => by
    simp only [List.map_cons, List.cons.injEq] at hc
    simp only [Node.weave, List.length_append, List.length_cons]
    rw [hc.1, weave_length_congr cs ks cs' ks' hc.2 (by simpa using hk)]
  | [], _, _ :: _, _, hc, _ => by simp at hc
  | _ :: _, _, [], _, hc, _ => by simp at hc
  | _ :: _, [], _ :: _, _ :: _, _, hk => by simp at hk
  | _ :: _, _ :: _, _ :: _, [], _, hk => by simp at hk

/-- The woven list is the children's and the keys', up to order. -/
theorem weave_perm {α : Type} : ∀ (cs : List (List α)) (ks : List α),
    (Node.weave cs ks).Perm (cs.flatten ++ ks)
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave]
  | c :: cs, k :: ks => by
    simp only [Node.weave, List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left c ?_
    exact ((weave_perm cs ks).cons k).trans List.perm_middle.symm

/-! ## The keys in entry order -/

/-- **The keys' buffers in entry order.** -/
def keyBufs : Node → List Buf
  | .mk _ keys edges => Node.weave (edges.attach.map fun ⟨c, _⟩ ↦ keyBufs c) (keys.map (·.1))

theorem keyBufs_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) :
    keyBufs (.mk a keys edges) = Node.weave (edges.map keyBufs) (keys.map (·.1)) := by
  rw [keyBufs]
  congr 1
  simp

/-- One key per entry. -/
theorem keyBufs_length : ∀ n : Node, (keyBufs n).length = count n
  | .mk a keys edges => by
    rw [keyBufs_mk]
    unfold count
    rw [entries_mk]
    refine weave_length_congr _ _ _ _ ?_ (by simp)
    simp only [List.map_map]
    exact List.map_congr_left fun c hc => keyBufs_length c
termination_by n => n
decreasing_by
  simp only [Node.mk.sizeOf_spec]
  have := List.sizeOf_lt_of_mem hc
  omega

/-- **A tree's blocks**: its nodes' and its keys' buffers', up to order. -/
theorem blocks_perm : ∀ n : Node,
    n.blocks.Perm (nodeBlocks n ++ (keyBufs n).flatMap (·.block 8))
  | .mk a keys edges => by
    have hb : (Node.mk a keys edges).blocks =
        (a, Node.size edges) :: (keys.flatMap (·.1.block 8) ++ edges.flatMap Node.blocks) := by
      rw [Node.blocks]
      simp [List.flatMap_def]
    have ih : (edges.flatMap Node.blocks).Perm
        (edges.flatMap fun c ↦ nodeBlocks c ++ (keyBufs c).flatMap (·.block 8)) :=
      List.Perm.flatMap_left _ fun c hc => blocks_perm c
    have hw := (weave_perm (edges.map keyBufs) (keys.map (·.1))).flatMap_right fun u : Buf ↦ u.block 8
    rw [hb, nodeBlocks_mk, keyBufs_mk, List.cons_append]
    refine List.Perm.cons _ ((List.Perm.append_left _ ih).trans ?_)
    refine List.Perm.trans ?_ (List.Perm.append_left _ hw.symm)
    rw [List.perm_iff_count]
    intro x
    simp [List.count_append, List.count_flatMap, List.sum_map_add, Function.comp_def]
    omega
termination_by n => n
decreasing_by
  simp only [Node.mk.sizeOf_spec]
  have := List.sizeOf_lt_of_mem hc
  omega

/-- A tree's blocks are not empty. -/
theorem blocks_pos (n : Node) : ∀ b ∈ n.blocks, 0 < b.2 := fun b hb => by
  rcases List.mem_append.mp ((blocks_perm n).mem_iff.mp hb) with h | h
  · exact nodeBlocks_pos n b h
  · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp h
    unfold Buf.block at hu
    split at hu
    · cases hu
    · rw [List.mem_singleton] at hu
      subst hu
      dsimp only
      omega

/-- A form's blocks are not empty. -/
theorem formBlocks_pos : ∀ (t : Option Node), ∀ b ∈ formBlocks t, 0 < b.2
  | none, _, hb => by simp [formBlocks] at hb
  | some n, b, hb => blocks_pos n b hb

/-- The buffers of the keys of the entries from `j` on, which the drop has not yet freed. -/
def keysFrom (n : Node) (j : Nat) : List (BitVec 64 × Nat) := ((keyBufs n).drop j).flatMap (·.block 8)

/-- The entry `j`'s key's buffer, then the rest. -/
theorem keysFrom_succ {n : Node} {j : Nat} (hj : j < count n) :
    keysFrom n j = ((keyBufs n)[j]'(by rw [keyBufs_length]; exact hj)).block 8 ++ keysFrom n (j + 1) := by
  unfold keysFrom
  rw [List.drop_eq_getElem_cons (by rw [keyBufs_length]; exact hj), List.flatMap_cons]

/-- None past the last entry. -/
theorem keysFrom_count (n : Node) : keysFrom n (count n) = [] := by
  unfold keysFrom
  rw [List.drop_eq_nil_of_le (by rw [keyBufs_length])]
  rfl

/-- **Before the drop**, a tree's blocks are its nodes and all its keys' buffers. -/
theorem blocks_start (n : Node) : n.blocks.Perm (restBlocks n 0 ++ keysFrom n 0) := by
  rw [restBlocks_zero]
  unfold keysFrom
  rw [List.drop_zero]
  exact blocks_perm n

/-! ## The entry's key in memory -/

/-- **The key of the entry `k`** (counted from `0`) is a `Vec<usize>` at its index in the node
`kvAt` names, a node of at most eleven keys. -/
theorem key_at {d : DataMem} : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)) (k : Nat),
    NodeAt d h par n → k < count n →
    ∃ b xs, (keyBufs n)[k]? = some b ∧ (kvAt n h k).2.2 < 11 ∧
      UsizesAt d (off (kvAt n h k).1 (8 + 24 * (kvAt n h k).2.2)) b xs
  | .mk a keys edges, h, par, k, hn, hk => by
    rw [NodeAt.eq_def] at hn
    obtain ⟨h11, -, -, hkeys, h0, hint⟩ := hn
    rw [kvAt_mk, keyBufs_mk]
    by_cases he : edges = []
    · subst he
      rw [count_mk (.inl rfl)] at hk
      simp only [↓reduceIte] at hk
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, List.map_nil, Node.weave]
      exact ⟨keys[k].1, keys[k].2.1, by simp [hk], by omega, (hkeys k hk).1⟩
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
      have hcs : (edges.map keyBufs).map List.length = edges.map count := by
        simp only [List.map_map]
        exact List.map_congr_left fun c _ => keyBufs_length c
      rw [weave_getElem? _ _ k (by simp [hlen]), hcs]
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < count edges[i] ∨ i + 1 < edges.length := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      have hgd : (edges.map keyBufs).getD i [] = keyBufs edges[i] := by simp [hp]
      simp only [hp, ↓reduceDIte, hgd, keyBufs_length]
      by_cases hr : r < count edges[i]
      · simp only [hr, ↓reduceIte]
        exact key_at edges[i] (h - 1) (some (a, i)) r (hj i hp).2 hr
      · simp only [hr, ↓reduceIte]
        have hi : i < keys.length := by omega
        exact ⟨keys[i].1, keys[i].2.1, by simp [hi], by omega, (hkeys i hi).1⟩
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **A tree in memory has its shape.** -/
theorem shapeAt_of_nodeAt {d : DataMem} : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)),
    NodeAt d h par n → ShapeAt d h par n
  | .mk a keys edges, h, par, hn => by
    rw [NodeAt.eq_def] at hn
    obtain ⟨h11, hlen, hpar, -, h0, hint⟩ := hn
    rw [shapeAt_mk]
    refine ⟨⟨h11, hlen, hpar⟩, h0, fun hh => ⟨(hint hh).1, fun j hj => ⟨((hint hh).2 j hj).1, ?_⟩⟩⟩
    exact shapeAt_of_nodeAt edges[j] (h - 1) (some (a, j)) ((hint hh).2 j hj).2
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

end ProverAsm.Bus.X64.LayoutOf.DropForms

end
