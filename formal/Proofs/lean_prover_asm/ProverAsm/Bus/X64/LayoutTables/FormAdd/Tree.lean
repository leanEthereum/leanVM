module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Tree

/-!
# `add`'s drop of `other`: the tree

`other`'s tree `n`, consumed by `dying_next` (DyingNext's model `Front`), its keys freed after their entries
(DropForms' `keysFrom`). The front `fr` with `j` keys freed (`Sit`): the live blocks are `fr.blocks` and the keys
from `j` on. A step's freed blocks and the rest (`step_perm`), the entry's node still live (`kv_node`), the
iterator's length word (`left`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf.DyingNext
open ProverAsm.Bus.X64.LayoutOf.DropForms (keysFrom keyBufs blocks_perm blocks_pos rest_subperm
  shapeAt_of_nodeAt)

/-- The buffers of the keys of `other`'s tree not yet freed, after `j` entries. -/
def keysOf : Option Node → Nat → List (BitVec 64 × Nat)
  | none, _ => []
  | some n, j => keysFrom n j

/-- **The iterator's front `fr` on `other`'s tree** `tg` (in the entry's memory `d0`), `j` keys freed: taken for
an empty form; else the lazy root, or the edge after the `j`th entry. -/
def Sit (d0 : DataMem) (tg : Option Node) (fr : Front) (j : Nat) : Prop :=
  (tg = none ∧ fr = .taken ∧ j = 0) ∨ ∃ n h, tg = some n ∧ NodeAt d0 h none n ∧
    ((fr = .root n h ∧ j = 0) ∨ (fr = .edge n h j ∧ FrontAt d0 h none n j ∧ j ≤ count n))

/-- The iterator's length word: the entries left. -/
def flen : Front → Nat
  | .taken => 0
  | .root n _ => count n
  | .edge n _ k => count n - k

/-- The length word, from the iterator. -/
theorem len_at {d : DataMem} {it : BitVec 64} {fr : Front} (h : IterAt d it fr) :
    UsizeAt d (off it 64) (flen fr) := by
  cases fr with
  | taken => exact h.2
  | root n h' => exact h.2.2.2.2.1
  | edge n h' k => exact h.2.2.2.2.2.1

/-- A sub-permutation of a list without duplicates has none. -/
theorem subperm_nodup {l l' : List (BitVec 64 × Nat)} (h : l.Subperm l') (hnd : l'.Nodup) : l.Nodup := by
  obtain ⟨l'', hp, hs⟩ := h
  exact hp.nodup_iff.mp (hs.nodup hnd)

/-- A tree's live nodes, each once, its blocks pairwise apart. -/
theorem rest_nodup {n : Node} (hpw : PwApart n.blocks) (k : Nat) : (restBlocks n k).Nodup :=
  subperm_nodup ((rest_subperm n k).trans ((List.sublist_append_left _ _).subperm.trans
    (blocks_perm n).symm.subperm)) (nodup_of_apart hpw (blocks_pos n))

/-- The live nodes are the tree's blocks. -/
theorem rest_sub {n : Node} {k : Nat} {b : BitVec 64 × Nat} (hb : b ∈ restBlocks n k) : b ∈ n.blocks :=
  (blocks_perm n).symm.subset (List.mem_append_left _ ((rest_subperm n k).subset hb))

/-- The keys not yet freed are the tree's blocks. -/
theorem keys_sub {n : Node} {j : Nat} {b : BitVec 64 × Nat} (hb : b ∈ keysFrom n j) : b ∈ n.blocks := by
  refine (blocks_perm n).symm.subset (List.mem_append_right _ ?_)
  obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
  exact List.mem_flatMap.mpr ⟨u, (List.drop_sublist _ _).subset hu, hb⟩

/-- The step from the edge after `k` entries, an entry left. -/
theorem step_lt {n : Node} {h k : Nat} (hk : k < count n) :
    Front.step (.edge n h k) = (.edge n h (k + 1), some (kvAt n h k), climbed n k) := by
  simp [Front.step, hk]

/-- The step from the edge after `k` entries, none left. -/
theorem step_end {n : Node} {h k : Nat} (hk : count n ≤ k) :
    Front.step (.edge n h k) = (.taken, none, pathBlocks n k) := by
  simp [Front.step, Nat.not_lt.mpr hk]

/-- **The step's freed blocks and the next state's live nodes**, from the front's live shape after `k`. -/
theorem step_perm {d : DataMem} {n : Node} {h k : Nat} (hF : FrontAt d h none n k) :
    (restBlocks n k).Perm
      ((Front.step (.edge n h k)).2.2 ++ Front.blocks (Front.step (.edge n h k)).1) := by
  by_cases hk : k < count n
  · rw [step_lt hk]
    exact rest_perm n h k none hF hk
  · rw [step_end (Nat.not_lt.mp hk)]
    show (restBlocks n k).Perm (pathBlocks n k ++ [])
    rw [List.append_nil]
    exact rest_end n h k none hF (by omega)

/-- The lazy root steps as the edge before the first entry. -/
theorem root_step (n : Node) (h : Nat) : Front.step (.root n h) = Front.step (.edge n h 0) := by
  simp only [Front.step, Nat.zero_add]

/-- **The entry's node stays live** after it is handed out, a node of at least 544 bytes. -/
theorem kv_node {d : DataMem} {n : Node} {h k : Nat} (hF : FrontAt d h none n k) (hk : k < count n)
    (hnd : (restBlocks n k).Nodup) : ∃ sz, 544 ≤ sz ∧ ((kvAt n h k).1, sz) ∈ restBlocks n (k + 1) := by
  obtain ⟨pre, s, post, hp, -, -, hkv, hcl, -⟩ := path_split n h k none hF hk
  have hs : s ∈ path n k := by rw [hp]; exact List.mem_append_right _ List.mem_cons_self
  have hsub := pathBlocks_subperm n k
  rw [pathBlocks_eq] at hsub
  have hsr : s.blk ∈ restBlocks n k := hsub.subset (List.mem_map_of_mem hs)
  have hpnd : ((path n k).map Step.blk).Nodup := subperm_nodup hsub hnd
  rw [hp, List.map_append, List.map_cons] at hpnd
  have hnc : s.blk ∉ climbed n k := by
    rw [hcl]
    exact fun hc => (List.nodup_append.mp hpnd).2.2 _ hc _ List.mem_cons_self rfl
  rcases List.mem_append.mp ((rest_perm n h k none hF hk).mem_iff.mp hsr) with hc | hr
  · exact absurd hc hnc
  · exact ⟨s.size, path_size n k s hs, by rw [hkv]; exact hr⟩

/-- At the start, the tree's blocks are its live nodes and every key. -/
theorem start_perm (n : Node) : n.blocks.Perm (restBlocks n 0 ++ keysFrom n 0) :=
  ProverAsm.Bus.X64.LayoutOf.DropForms.blocks_start n

/-- The lazy root's live shape: the whole tree's. -/
theorem front_root {d : DataMem} {n : Node} {h : Nat} (hn : NodeAt d h none n) : FrontAt d h none n 0 :=
  (frontAt_zero n h none).mpr (shapeAt_of_nodeAt n h none hn)

/-! ## A step from a front -/

/-- **A step's freed blocks and the next state's live nodes.** -/
theorem sit_step {d0 : DataMem} {tg : Option Node} {fr : Front} {j : Nat} (hs : Sit d0 tg fr j) :
    fr.blocks.Perm (fr.step.2.2 ++ fr.step.1.blocks) := by
  rcases hs with ⟨-, rfl, -⟩ | ⟨n, h, -, hn, ⟨rfl, -⟩ | ⟨rfl, hF, -⟩⟩
  · exact .refl []
  · rw [root_step]
    exact step_perm (front_root hn)
  · exact step_perm hF

/-- **At the end**: no entry handed out, the front taken, no key left. -/
theorem sit_none {d0 : DataMem} {tg : Option Node} {fr : Front} {j : Nat} (hs : Sit d0 tg fr j)
    (h : fr.step.2.1 = none) : fr.step.1 = .taken ∧ keysOf tg j = [] := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨n, hh, rfl, hn, ⟨rfl, rfl⟩ | ⟨rfl, hF, hj⟩⟩
  · exact ⟨rfl, rfl⟩
  · rw [root_step] at h ⊢
    by_cases hc : 0 < count n
    · rw [step_lt hc] at h
      simp at h
    · refine ⟨by rw [step_end (Nat.not_lt.mp hc)], ?_⟩
      show keysFrom n 0 = []
      rw [show 0 = count n by omega]
      exact ProverAsm.Bus.X64.LayoutOf.DropForms.keysFrom_count n
  · by_cases hc : j < count n
    · rw [step_lt hc] at h
      simp at h
    · refine ⟨by rw [step_end (Nat.not_lt.mp hc)], ?_⟩
      show keysFrom n j = []
      rw [show j = count n by omega]
      exact ProverAsm.Bus.X64.LayoutOf.DropForms.keysFrom_count n

/-- **An entry handed out**: the entry `j` of `other`'s tree `n`, the front past it. -/
theorem sit_some {d0 : DataMem} {tg : Option Node} {fr : Front} {j : Nat} (hs : Sit d0 tg fr j)
    {r : BitVec 64 × Nat × Nat} (h : fr.step.2.1 = some r) :
    ∃ n hh, tg = some n ∧ NodeAt d0 hh none n ∧ j < count n ∧ FrontAt d0 hh none n j ∧
      fr.step.1 = .edge n hh (j + 1) ∧ r = kvAt n hh j ∧ flen fr.step.1 < flen fr := by
  rcases hs with ⟨-, rfl, -⟩ | ⟨n, hh, rfl, hn, ⟨rfl, rfl⟩ | ⟨rfl, hF, hj⟩⟩
  · simp [Front.step] at h
  · rw [root_step] at h ⊢
    by_cases hc : 0 < count n
    · rw [step_lt hc] at h ⊢
      refine ⟨n, hh, rfl, hn, hc, front_root hn, rfl, (Option.some.inj h).symm, ?_⟩
      show count n - (0 + 1) < count n
      omega
    · rw [step_end (Nat.not_lt.mp hc)] at h
      simp at h
  · by_cases hc : j < count n
    · rw [step_lt hc] at h ⊢
      refine ⟨n, hh, rfl, hn, hc, hF, rfl, (Option.some.inj h).symm, ?_⟩
      show count n - (j + 1) < count n - j
      omega
    · rw [step_end (Nat.not_lt.mp hc)] at h
      simp at h

/-- The front's live nodes are among the tree's blocks. -/
theorem sit_blocks {d0 : DataMem} {tg : Option Node} {fr : Front} {j : Nat} (hs : Sit d0 tg fr j) :
    ∀ b ∈ fr.blocks ++ keysOf tg j, b ∈ formBlocks tg := by
  intro b hb
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨n, hh, rfl, -, ⟨rfl, rfl⟩ | ⟨rfl, -, -⟩⟩
  · simp [Front.blocks, keysOf] at hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact rest_sub hb
    · exact keys_sub hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact rest_sub hb
    · exact keys_sub hb

end ProverAsm.Bus.X64.LayoutTables.FormAdd

end
