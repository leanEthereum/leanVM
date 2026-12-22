module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Path

/-!
# `drop_glue::<[Form]>`: the front's advance, in the tree's model

With an entry left the path splits at the entry's node (`split_of`; at the front edge's leaf,
DyingNext's `leaf_facts`), the leaf live (`leaf_live`). Handing the entry out
moves the front past it, the nodes it climbed out of gone (`TreeAt.next`); the entry's node stays
live (`kv_live`). The entry's key is freed after it: its buffer's block, or nothing for a capacity
of `0` (`TreeAt.key_free`, `TreeAt.key_zero`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs} {ns : List (Option Node)}
  {m0 : MachineData} {i : Nat} {n : Node} {h k j : Nat} {C : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {d : MachineData}

/-- **A tree's entries are fewer than `2^64`**: their count is its form's `usize` length. -/
theorem count_lt (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) :
    count n < 2 ^ 64 := by
  rcases root_word hpre hT.2.1 with ⟨hn, -⟩ | ⟨n', -, hn, -, -, -, h16, -⟩
  · rw [hT.2.2.1] at hn; cases hn
  · rw [hT.2.2.1, Option.some.injEq, Option.some.injEq] at hn
    subst hn
    exact h16.1

/-- **The entry's node stays live** after it is handed out, a node of at least 544 bytes. -/
theorem kv_live (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    (hk : k < count n) {pre : List Step} {s : Step} {post : List Step}
    (hsp : Split m0.dmem n h k pre s post) : s.blk ∈ restBlocks n (k + 1) ∧ 544 ≤ s.size := by
  obtain ⟨hin, -, hnd, -⟩ := path_facts hpre hT
  have hs : s ∈ path n k := by rw [hsp.1]; exact List.mem_append_right _ List.mem_cons_self
  have hsr := hin s hs
  have hnc : s.blk ∉ climbed n k := by
    rw [hsp.2.2.2.2.1]
    rw [hsp.1, List.map_append, List.map_cons] at hnd
    exact fun hc => (List.nodup_append.mp hnd).2.2 _ hc _ List.mem_cons_self rfl
  rcases List.mem_append.mp ((rest_perm n h k none hT.2.2.2.2.1 hk).mem_iff.mp hsr) with hc | hr
  · exact absurd hc hnc
  · exact ⟨hr, path_size n k s hs⟩

/-- **The live nodes after the entry `k`** are live now and not climbed. -/
theorem next_live (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    (hk : k < count n) : ∀ b ∈ restBlocks n (k + 1), b ∈ restBlocks n k ∧ b ∉ climbed n k := by
  have hp := rest_perm n h k none hT.2.2.2.2.1 hk
  have hnd : (restBlocks n k).Nodup := by
    obtain ⟨l, hl, hs⟩ := rest_tree hT.2.2.1 k
    exact hl.nodup_iff.mp (hs.nodup (nodup_of_apart (tree_apart hpre).1 (tree_apart hpre).2))
  have hnd' := hp.nodup_iff.mp hnd
  intro b hb
  refine ⟨hp.symm.subset (List.mem_append_right _ hb), fun hc => ?_⟩
  exact (List.nodup_append.mp hnd').2.2 _ hc _ hb rfl

/-- **The edge after the entry**, in the entry's node `s` above the climbed nodes: the descent to the
next leaf edge starts at its word, which holds the subtree right of the entry. -/
theorem slot_start (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    (hk : k < count n) {pre : List Step} {s : Step} {post : List Step}
    (hsp : Split m0.dmem n h k pre s post) (hne : pre ≠ []) :
    s.blk ∈ restBlocks n k ∧ s.blk ∉ pre.map Step.blk ∧ s.size = 640 ∧ s.idx < s.len ∧ s.len ≤ 11 ∧
      SlotD m0.dmem (restBlocks n k) (pre.map Step.blk) (frontEdge n (k + 1)) pre.length
        (s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1))) := by
  have hl := split_len hsp
  have hpl : pre.length < (path n k).length := by omega
  have hpos : 0 < pre.length := List.length_pos_of_ne_nil hne
  have hsa := stepAt_pre hsp.1
  obtain ⟨hsb, hsF, -⟩ := freed_split hpre hT hpl
  rw [hsa] at hsb
  rw [hsa, freedTo_pre hsp.1] at hsF
  obtain ⟨-, -, -, -, hch, -⟩ := path_facts hpre hT
  have hp1 : pre.length - 1 < (path n k).length := by omega
  obtain ⟨-, -, h640⟩ := chain_get hch (pre.length - 1) hp1
  have hsz : s.size = 640 := by
    have := h640 (by omega)
    rw [← stepAt_eq (show pre.length - 1 + 1 < (path n k).length by omega),
      show pre.length - 1 + 1 = pre.length by omega, hsa] at this
    exact this
  obtain ⟨hhs, -, -⟩ := chain_get hch pre.length hpl
  rw [← stepAt_eq hpl, hsa] at hhs
  obtain ⟨-, -, hlt, -, hcl, -, hc⟩ := hsp
  obtain ⟨c, hcu, hcs, hcf, hcb⟩ := hc hne
  refine ⟨hsb, hsF, hsz, hlt, hhs.1, hpos, ⟨s.blk, ⟨hsb, hsF⟩, 544 + 8 * (s.idx + 1),
    by simp only [Step.blk, hsz]; have := hhs.1; omega, rfl⟩, c, _, hcu, hcs, hcf.symm, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := next_live hpre hT hk b (hcb b hb)
  exact ⟨h1, by rwa [hcl] at h2⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {fs : List FormRs} {ns : List (Option Node)}
  {m0 : MachineData} {i : Nat} {n : Node} {h k j : Nat} {C : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {d : MachineData}

/-- **With an entry left, the path splits** at the entry's node. -/
theorem split_of (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) (hk : k < count n) :
    ∃ pre s post, Split m0.dmem n h k pre s post :=
  path_split n h k none hT.2.2.2.2.1 hk

/-- **The front edge's leaf is live.** -/
theorem leaf_live (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) :
    ((frontEdge n k).1, 544) ∈ restBlocks n k := by
  obtain ⟨-, hl, hh, -⟩ := path_chain n h k none hT.2.2.2.2.1
  have h0 : 0 < (path n k).length := by omega
  have hhd : (path n k).head? = some (path n k)[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  rw [hhd] at hh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
  have hm : ((path n k)[0]).blk ∈ (path n k).map Step.blk := List.mem_map_of_mem (List.getElem_mem h0)
  rw [← pathBlocks_eq] at hm
  have := path_sub n k _ hm
  simpa [Step.blk, hh.1, hh.2.2] using this

/-- **The front edge's leaf's links**: the edge at most its key count, at most eleven, a word at 538. -/
theorem leaf_head (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) :
    (frontEdge n k).2 ≤ (stepAt n k 0).len ∧ (stepAt n k 0).len ≤ 11 ∧
      WordAt m0.dmem (off (frontEdge n k).1 538) 2 (stepAt n k 0).len := by
  obtain ⟨hc, hl, hh, -⟩ := path_chain n h k none hT.2.2.2.2.1
  have h0 : 0 < (path n k).length := by omega
  obtain ⟨hhead, hidx, -⟩ := chain_get hc 0 h0
  have hhd : (path n k).head? = some (path n k)[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  rw [hhd] at hh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
  rw [stepAt_eq h0, ← hh.1, ← hh.2.1]
  exact ⟨hidx, hhead.1, hhead.2.1⟩

/-- **The entry handed out**: the front past it, the nodes it climbed out of gone. -/
theorem TreeAt.next (hT : TreeAt rt σ0 m0 fs ns i n h k j (climbed n k) g d) (hk : k < count n) :
    TreeAt rt σ0 m0 fs ns i n h (k + 1) j [] g d := by
  obtain ⟨hi, hil, hn, hnd, hF, -, Lt, hp, hL⟩ := hT
  have hr := rest_perm n h k none hF hk
  refine ⟨hi, hil, hn, hnd, frontAt_succ n h k none hF hk, hk, Lt, ?_, hL⟩
  rw [List.append_nil]
  exact (List.perm_append_left_iff (climbed n k)).mp (List.perm_append_comm.trans (hp.trans hr))

/-- **A key buffer of capacity `0`**: nothing to free. -/
theorem TreeAt.key_zero (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) (hj : j < (keyBufs n).length)
    (hc : ((keyBufs n)[j]).cap = 0) : TreeAt rt σ0 m0 fs ns i n h k (j + 1) C g d := by
  obtain ⟨hi, hil, hn, hnd, hF, hk, Lt, hp, hL⟩ := hT
  refine ⟨hi, hil, hn, hnd, hF, hk, Lt, hp, ?_⟩
  rw [keysFrom_succ (by rwa [← keyBufs_length])] at hL
  simpa [Buf.block, hc] using hL

/-- **A key buffer freed**: the memory's live blocks are its block and `L'`, the tree's live nodes in
`L'`; with `L'` live, the tree with the key freed. -/
theorem TreeAt.key_free (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) (hj : j < (keyBufs n).length)
    (hc : ((keyBufs n)[j]).cap ≠ 0) :
    ∃ L L', MemL rt σ0 m0 ns L d ∧ L.Perm ((((keyBufs n)[j]).ptr, 8 * ((keyBufs n)[j]).cap) :: L') ∧
      (∀ b, Live (restBlocks n k) C b → b ∈ L') ∧
      ∀ (g' : Nat → BitVec 64) (d' : MachineData), g' 20 = g 20 → MemL rt σ0 m0 ns L' d' →
        TreeAt rt σ0 m0 fs ns i n h k (j + 1) C g' d' := by
  obtain ⟨hi, hil, hn, hnd, hF, hk, Lt, hp, hL⟩ := hT
  rw [keysFrom_succ (by rwa [← keyBufs_length])] at hL
  simp only [Buf.block, hc, ↓reduceIte, List.singleton_append] at hL
  refine ⟨_, Lt ++ keysFrom n (j + 1) ++ treeBlocks (ns.drop (i + 1)), hL, ?_, fun b hb => ?_,
    fun g' d' h20 hM => ⟨by rw [h20]; exact hi, hil, hn, hnd, hF, hk, Lt, hp, hM⟩⟩
  · simp only [List.append_assoc, List.cons_append]
    exact List.perm_middle
  · rcases List.mem_append.mp (hp.mem_iff.mpr hb.1) with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact absurd h hb.2

/-! ## At the front edge's leaf, the entry's key handled -/

variable {g' : Nat → BitVec 64} {d' : MachineData}

/-- **No entry left**: the climb that frees the path, from its leaf. -/
theorem pz_of (hT : TreeAt rt σ0 m0 fs ns i n h k k [] g d) (hk : count n ≤ k) (h20 : g' 20 = g 20)
    (hM : ∀ L, MemL rt σ0 m0 ns L d → MemL rt σ0 m0 ns L d') (h19 : g' 19 = (frontEdge n k).1) :
    PZ rt σ0 m0 fs ns g' d' := by
  obtain ⟨ha, h0⟩ := step0_addr hT.2.2.2.2.1
  exact ⟨i, n, h, k, 0, hT.step h20 hM, hk, h0, by rw [h19, ha]⟩

/-- **No entry after the leaf's edge**: the climb to the next entry, from the leaf. -/
theorem pcl_of (hT : TreeAt rt σ0 m0 fs ns i n h k k [] g d) (hk : k < count n)
    (h23 : g' 23 = BitVec.ofNat 64 (count n - k)) (h20 : g' 20 = g 20)
    (hM : ∀ L, MemL rt σ0 m0 ns L d → MemL rt σ0 m0 ns L d') (h19 : g' 19 = (frontEdge n k).1)
    (hle : (stepAt n k 0).len ≤ (frontEdge n k).2) (h22 : g' 22 = BitVec.ofNat 64 0) :
    PCl rt σ0 m0 fs ns g' d' := by
  obtain ⟨pre, s, post, hsp⟩ := split_of hT hk
  obtain ⟨ha, hi, -, -, -, -, hout⟩ := leaf_facts hT.2.2.2.2.1 hsp
  exact ⟨i, n, h, k, pre, s, post, 0, hT.step h20 hM, ⟨hk, h23⟩, hsp,
    List.length_pos_of_ne_nil (hout (by rw [hi]; exact hle)), by rw [h19, ha], h22⟩

/-- **The entry after the leaf's edge**: it is handed out, its key in the leaf. -/
theorem pkey_of (hT : TreeAt rt σ0 m0 fs ns i n h k k [] g d) (hk : k < count n)
    (h23 : g' 23 = BitVec.ofNat 64 (count n - k)) (h20 : g' 20 = g 20)
    (hM : ∀ L, MemL rt σ0 m0 ns L d → MemL rt σ0 m0 ns L d') (h19 : g' 19 = (frontEdge n k).1)
    (h24 : (g' 24).toNat = (frontEdge n k).2) (hlt : (frontEdge n k).2 < (stepAt n k 0).len)
    (h28 : (g' 28).toNat = (frontEdge n k).2 + 1) (h31 : (g' 31).toNat = 3 * (g' 24).toNat)
    (h30 : g' 30 = off (g' 19) (8 + 24 * (g' 24).toNat)) : PKey rt σ0 m0 fs ns true g' d' := by
  obtain ⟨pre, s, post, hsp⟩ := split_of hT hk
  obtain ⟨ha, hi, -, -, -, hin, -⟩ := leaf_facts hT.2.2.2.2.1 hsp
  obtain ⟨rfl, rfl⟩ := hin (by rw [hi]; exact hlt)
  obtain ⟨-, -, -, hkv, hcl, hfe, -⟩ := hsp
  have hT' : TreeAt rt σ0 m0 fs ns i n h (k + 1) k [] g' d' :=
    (TreeAt.next (by rw [hcl, List.map_nil]; exact hT) hk).step h20 hM
  have hfe' := hfe rfl
  have hll := leaf_live hT'
  rw [hfe'] at hll
  refine ⟨i, n, h, k, hT', ⟨hk, h23⟩, by rw [hkv]; simp [h19, ha], by rw [hkv, h24, hi],
    by rw [hkv]; simp, h31, by simpa using h30, ⟨544, le_rfl, by simpa [h19, ← ha] using hll⟩,
    by rw [hfe']; simp [h19, ha, h28, hi]⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
