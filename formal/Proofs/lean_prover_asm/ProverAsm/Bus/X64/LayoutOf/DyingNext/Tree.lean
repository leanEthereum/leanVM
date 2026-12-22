module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Pick

/-!
# `dying_next`'s model: the front's path

The code walks the tree by its links, so its proof needs the contract's recursive definitions as
the path from the front's leaf up to the root (`path`, leaf first): each node's address, the edge
the path takes from it (at the leaf, the front's index), its key count and its bytes. In memory
each node's `parent` and `parent_idx` are the next one's address and edge (`Chain`).

- `path_split`: with an entry left, the path is the nodes the front climbs out of (none with an
  entry after the edge), then the entry's node: `kvAt` and `climbed` read off it; the next leaf
  edge is after the entry in a leaf, or the first of the subtree right of it (`next_edge`).
- `path_bad`: with none left, no node has one: `pathBlocks` is the whole path.
- `frontAt_succ`, `rest_perm`: after the step, the live shape holds at `k + 1` and its blocks are
  the climbed nodes' fewer.
- `frontAt_zero`: at `0` the live shape is the whole shape; `descend`: a step down the first edge.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables

/-! ## Counts -/

theorem weave_length {α : Type} : ∀ (cs : List (List α)) (ks : List α),
    cs.length = ks.length + 1 → (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | [c], [], _ => by simp [Node.weave]
  | c :: cs, k :: ks, h => by
    simp only [Node.weave, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [weave_length cs ks (by simp at h; omega)]
    omega
  | [], _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

theorem entries_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) :
    (Node.mk a keys edges).entries = Node.weave (edges.map Node.entries) (keys.map (·.2)) := by
  rw [Node.entries]
  congr 1
  simp

/-- A node's count: a leaf's keys; an internal node's children's and its keys. -/
theorem count_mk {a : BitVec 64} {keys : List (Buf × List Nat × LeanVM.Parameters.E)}
    {edges : List Node} (h : edges = [] ∨ edges.length = keys.length + 1) :
    count (.mk a keys edges) =
      if edges = [] then keys.length else (edges.map count).sum + keys.length := by
  unfold count
  rw [entries_mk]
  rcases h with rfl | h
  · simp [Node.weave]
  · have hne : edges ≠ [] := by rintro rfl; simp at h
    simp only [hne, ↓reduceIte]
    rw [weave_length _ _ (by simpa using h)]
    simp [List.map_map, Function.comp_def]

/-! ## The path -/

/-- A node on the front's path: its address, the edge the path takes from it (at the leaf, the
front's index), its key count and its bytes. -/
structure Step where
  addr : BitVec 64
  idx : Nat
  len : Nat
  size : Nat

/-- The node's block. -/
def Step.blk (s : Step) : BitVec 64 × Nat := (s.addr, s.size)

/-- **The front's path** after `k` of the subtree's entries, leaf first. -/
def path : Node → Nat → List Step
  | .mk a keys edges, k =>
    let p := pick (edges.map count) k
    if hp : p.1 < edges.length then path edges[p.1] p.2 ++ [⟨a, p.1, keys.length, Node.size edges⟩]
    else [⟨a, k, keys.length, Node.size edges⟩]
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The path in memory** below the parent `par`: each node's links, its parent the next node
(at the edge the path takes from it); the edge at most the key count; every node above the first
an internal node. -/
def Chain (d : DataMem) (par : Option (BitVec 64 × Nat)) : List Step → Prop
  | [] => True
  | [s] => HeadAt d par s.addr s.len ∧ s.idx ≤ s.len
  | s :: s' :: t => HeadAt d (some (s'.addr, s'.idx)) s.addr s.len ∧ s.idx ≤ s.len ∧
      s'.size = 640 ∧ Chain d par (s' :: t)

theorem chain_append {d : DataMem} {par : Option (BitVec 64 × Nat)} {s : Step}
    (hs : HeadAt d par s.addr s.len) (hi : s.idx ≤ s.len) (hz : s.size = 640) :
    ∀ {L : List Step}, L ≠ [] → Chain d (some (s.addr, s.idx)) L → Chain d par (L ++ [s])
  | [], h, _ => absurd rfl h
  | [x], _, hL => ⟨hL.1, hL.2, hz, hs, hi⟩
  | x :: y :: t, _, hL => ⟨hL.1, hL.2.1, hL.2.2.1, chain_append hs hi hz (L := y :: t) (by simp) hL.2.2.2⟩

variable {d : DataMem}

theorem frontAt_mk {h k : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × LeanVM.Parameters.E)} {edges : List Node} :
    FrontAt d h par (.mk a keys edges) k ↔
      HeadAt d par a keys.length ∧ (h = 0 → edges = [] ∧ k ≤ keys.length) ∧
      (0 < h → edges.length = keys.length + 1 ∧
        ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
          (j = (pick (edges.map count) k).1 →
            FrontAt d (h - 1) (some (a, j)) edges[j] (pick (edges.map count) k).2) ∧
          ((pick (edges.map count) k).1 < j → ShapeAt d (h - 1) (some (a, j)) edges[j])) := by
  rw [FrontAt]

theorem shapeAt_mk {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × LeanVM.Parameters.E)} {edges : List Node} :
    ShapeAt d h par (.mk a keys edges) ↔
      HeadAt d par a keys.length ∧ (h = 0 → edges = []) ∧
      (0 < h → edges.length = keys.length + 1 ∧
        ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
          ShapeAt d (h - 1) (some (a, j)) edges[j]) := by
  rw [ShapeAt]

theorem path_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    path (.mk a keys edges) k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        path edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2 ++
          [⟨a, (pick (edges.map count) k).1, keys.length, Node.size edges⟩]
      else [⟨a, k, keys.length, Node.size edges⟩] := by
  rw [path]

theorem frontEdge_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    frontEdge (.mk a keys edges) k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        frontEdge edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2
      else (a, k) := by
  rw [frontEdge]

theorem pathBlocks_eq : ∀ (n : Node) (k : Nat), pathBlocks n k = (path n k).map Step.blk
  | .mk a keys edges, k => by
    rw [pathBlocks, path_mk]
    split
    · rename_i hp
      rw [pathBlocks_eq edges[_] _]
      simp [Step.blk]
    · simp [Step.blk]
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- A node's facts from its live shape: a leaf at height `0`, an internal node above. -/
theorem frontAt_leaf {h k : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × LeanVM.Parameters.E)} {edges : List Node}
    (hF : FrontAt d h par (.mk a keys edges) k) : edges = [] ↔ h = 0 := by
  rw [frontAt_mk] at hF
  constructor
  · intro he
    by_contra h0
    have := (hF.2.2 (by omega)).1
    rw [he] at this
    simp at this
  · intro h0
    exact (hF.2.1 h0).1

/-- **The path in memory**: its links (`Chain`), `h + 1` nodes, the leaf the front edge's, the
root last. -/
theorem path_chain : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k →
    Chain d par (path n k) ∧ (path n k).length = h + 1 ∧
      (path n k).head?.map (fun s ↦ (s.addr, s.idx, s.size)) =
        some ((frontEdge n k).1, (frontEdge n k).2, 544) ∧
      (path n k).getLast?.map Step.addr = some n.addr
  | .mk a keys edges, h, k, par, hF => by
    have hl := frontAt_leaf hF
    rw [frontAt_mk] at hF
    rw [path_mk, frontEdge_mk]
    by_cases he : edges = []
    · subst he
      obtain ⟨hk0, hk⟩ := hF.2.1 (hl.mp rfl)
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
      exact ⟨⟨hF.1, hk⟩, by simp [hl.mp rfl], by simp [Node.size], by simp [Node.addr]⟩
    · have hh : 0 < h := by have := hl.not.mp he; omega
      obtain ⟨hlen, hj⟩ := hF.2.2 hh
      have hp := pick_lt (cs := edges.map count) (by simpa using he) k
      rw [List.length_map] at hp
      obtain ⟨-, hc, -⟩ := hj _ hp
      obtain ⟨ih1, ih2, ih3, ih4⟩ := path_chain _ _ _ _ (hc rfl)
      simp only [hp, ↓reduceDIte]
      have hne : path edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2 ≠ [] := by
        intro h0; rw [h0] at ih2; simp at ih2
      have hi : (pick (edges.map count) k).1 ≤ keys.length := by omega
      have hz : Node.size edges = 640 := by simp [Node.size, he]
      refine ⟨chain_append (s := ⟨a, (pick (edges.map count) k).1, keys.length, Node.size edges⟩)
        hF.1 hi hz hne ih1, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil hne
        rw [hxt] at ih3 ⊢
        simpa using ih3
      · simp [Node.addr]
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

theorem kvAt_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (h k : Nat) :
    kvAt (.mk a keys edges) h k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        if (pick (edges.map count) k).2 < count edges[(pick (edges.map count) k).1] then
          kvAt edges[(pick (edges.map count) k).1] (h - 1) (pick (edges.map count) k).2
        else (a, h, (pick (edges.map count) k).1)
      else (a, h, k) := by
  rw [kvAt]

theorem climbed_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    climbed (.mk a keys edges) k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        if (pick (edges.map count) k).2 < count edges[(pick (edges.map count) k).1] then
          climbed edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2
        else pathBlocks edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2
      else [] := by
  rw [climbed]

theorem restBlocks_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    restBlocks (.mk a keys edges) k =
      (a, Node.size edges) :: if hp : (pick (edges.map count) k).1 < edges.length then
        restBlocks edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2 ++
          (edges.drop ((pick (edges.map count) k).1 + 1)).flatMap nodeBlocks
      else [] := by
  rw [restBlocks]

theorem nodeBlocks_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) :
    nodeBlocks (.mk a keys edges) = (a, Node.size edges) :: edges.flatMap nodeBlocks := by
  rw [nodeBlocks]
  simp [List.flatMap]

theorem getD_count {edges : List Node} {i : Nat} (hi : i < edges.length) :
    (edges.map count).getD i 0 = count edges[i] := by
  simp [hi]

/-- At `0` the live shape is the whole shape. -/
theorem frontAt_zero : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n 0 ↔ ShapeAt d h par n
  | .mk a keys edges, h, par => by
    rw [frontAt_mk, shapeAt_mk, pick_zero]
    simp only [Nat.zero_le, and_true]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun hh => ⟨(h3 hh).1, fun j hj => ⟨((h3 hh).2 j hj).1, ?_⟩⟩⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact (frontAt_zero _ _ _).mp (((h3 hh).2 0 hj).2.1 rfl)
      · exact ((h3 hh).2 j hj).2.2 hj0
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun hh => ⟨(h3 hh).1, fun j hj => ⟨((h3 hh).2 j hj).1, fun hj0 => ?_,
        fun _ => ((h3 hh).2 j hj).2⟩⟩⟩
      subst hj0
      exact (frontAt_zero _ _ _).mpr ((h3 hh).2 0 hj).2
termination_by n => n
decreasing_by
  all_goals
    refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
    simp only [Node.mk.sizeOf_spec]
    omega

/-- At `0` every node is live. -/
theorem restBlocks_zero : ∀ n : Node, restBlocks n 0 = nodeBlocks n
  | .mk a keys edges => by
    rw [restBlocks_mk, nodeBlocks_mk, pick_zero]
    by_cases he : edges = []
    · subst he; simp
    · have h0 : 0 < edges.length := List.length_pos_iff.mpr he
      simp only [h0, ↓reduceDIte]
      rw [restBlocks_zero edges[0]]
      obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil he
      simp
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **No entry left**: no node of the path has an entry after its edge. -/
theorem path_bad : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → count n ≤ k → ∀ x ∈ path n k, x.len ≤ x.idx
  | .mk a keys edges, h, k, par, hF, hk => by
    have hl := frontAt_leaf hF
    rw [frontAt_mk] at hF
    rw [path_mk]
    by_cases he : edges = []
    · subst he
      rw [count_mk (.inl rfl)] at hk
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, List.mem_singleton]
      rintro x rfl
      simpa using hk
    · have hh : 0 < h := by have := hl.not.mp he; omega
      obtain ⟨hlen, hj⟩ := hF.2.2 hh
      have hne : edges.map count ≠ [] := by simpa using he
      have hp := pick_lt hne k
      rw [List.length_map] at hp
      rw [count_mk (.inr hlen)] at hk
      simp only [he, ↓reduceIte] at hk
      have ht := (lt_total_iff hne k).not.mp (by rw [List.length_map]; omega)
      simp only [List.length_map, not_or, not_lt] at ht
      rw [getD_count hp] at ht
      simp only [hp, ↓reduceDIte, List.mem_append, List.mem_singleton]
      rintro x (hx | rfl)
      · exact path_bad _ _ _ _ ((hj _ hp).2.1 rfl) ht.1 x hx
      · show keys.length ≤ (pick (edges.map count) k).1
        omega
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **An entry left: the path's split.** The nodes the front climbs out of (`pre`, none with an
entry after its edge), then the entry's node `s`: the entry's handle, the nodes climbed and the
next leaf edge: after the entry in a leaf, otherwise the first of the subtree `c` at the edge after
it, whose nodes are live after the step. -/
theorem path_split : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → k < count n →
    ∃ pre s post, path n k = pre ++ s :: post ∧ (∀ x ∈ pre, x.len ≤ x.idx) ∧ s.idx < s.len ∧
      kvAt n h k = (s.addr, pre.length, s.idx) ∧ climbed n k = pre.map Step.blk ∧
      (pre = [] → frontEdge n (k + 1) = (s.addr, s.idx + 1)) ∧
      (pre ≠ [] → ∃ c : Node, UsizeAt d (off s.addr (544 + 8 * (s.idx + 1))) c.addr.toNat ∧
        ShapeAt d (pre.length - 1) (some (s.addr, s.idx + 1)) c ∧
        frontEdge n (k + 1) = frontEdge c 0 ∧ ∀ b ∈ nodeBlocks c, b ∈ restBlocks n (k + 1))
  | .mk a keys edges, h, k, par, hF, hk => by
    have hl := frontAt_leaf hF
    rw [frontAt_mk] at hF
    by_cases he : edges = []
    · subst he
      have h0 := hl.mp rfl
      rw [count_mk (.inl rfl)] at hk
      simp only [↓reduceIte] at hk
      refine ⟨[], ⟨a, k, keys.length, Node.size []⟩, [], ?_, by simp, hk, ?_, ?_, fun _ => ?_,
        fun h => absurd rfl h⟩
      · rw [path_mk]; simp
      · rw [kvAt_mk]; simp [h0]
      · rw [climbed_mk]; simp
      · rw [frontEdge_mk]; simp
    · have hh : 0 < h := by have := hl.not.mp he; omega
      obtain ⟨hlen, hj⟩ := hF.2.2 hh
      have hne : edges.map count ≠ [] := by simpa using he
      have ht0 := (lt_total_iff hne k).mp (by
        rw [count_mk (.inr hlen)] at hk
        simp only [he, ↓reduceIte] at hk
        rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < count edges[i] ∨ i + 1 < edges.length := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      simp only [hpk] at hj
      by_cases hr : r < count edges[i]
      · obtain ⟨pre, s, post, h1, h2, h3, h4, h5, h6, h7⟩ :=
          path_split _ _ _ _ ((hj i hp).2.1 rfl) hr
        have hsucc : pick (edges.map count) (k + 1) = (i, r + 1) := by
          rw [pick_succ_in k hne (by rw [hpk, getD_count hp]; exact .inl hr), hpk]
        refine ⟨pre, s, post ++ [⟨a, i, keys.length, Node.size edges⟩], ?_, h2, h3, ?_, ?_,
          fun h0 => ?_, fun h0 => ?_⟩
        · rw [path_mk]; simp only [hpk, hp, ↓reduceDIte, h1]; simp
        · rw [kvAt_mk]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, h4]
        · rw [climbed_mk]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, h5]
        · rw [frontEdge_mk]; simp only [hsucc, hp, ↓reduceDIte]; exact h6 h0
        · obtain ⟨c, c1, c2, c3, c4⟩ := h7 h0
          refine ⟨c, c1, c2, ?_, fun b hb => ?_⟩
          · rw [frontEdge_mk]; simp only [hsucc, hp, ↓reduceDIte]; exact c3
          · rw [restBlocks_mk]; simp only [hsucc, hp, ↓reduceDIte]; simp [c4 b hb]
      · have hi1 : i + 1 < edges.length := by omega
        have hrle := pick_le (cs := edges.map count) k (by rw [List.length_map, hpk]; exact hi1)
        simp only [hpk, List.getElem_map] at hrle
        have hreq : r = count edges[i] := by omega
        have hFc := (hj i hp).2.1 rfl
        have hbad := path_bad _ _ _ _ hFc (by omega)
        obtain ⟨-, hlenc, -, -⟩ := path_chain _ _ _ _ hFc
        have hsucc : pick (edges.map count) (k + 1) = (i + 1, 0) := by
          rw [pick_succ_next k (by rw [hpk, List.length_map]; exact hi1)
            (by rw [hpk, getD_count hp]; exact hreq), hpk]
        refine ⟨path edges[i] r, ⟨a, i, keys.length, Node.size edges⟩, [], ?_, hbad,
          by show i < keys.length; omega, ?_, ?_, fun h0 => ?_, fun _ => ?_⟩
        · rw [path_mk]; simp only [hpk, hp, ↓reduceDIte]
        · rw [kvAt_mk]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, hlenc]
          congr 2; omega
        · rw [climbed_mk]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, pathBlocks_eq]
        · rw [h0] at hlenc; simp at hlenc
        · refine ⟨edges[i + 1], (hj (i + 1) hi1).1, ?_, ?_, fun b hb => ?_⟩
          · rw [hlenc, show h - 1 + 1 - 1 = h - 1 by omega]
            exact (hj (i + 1) hi1).2.2 (by omega)
          · rw [frontEdge_mk]; simp only [hsucc, hi1, ↓reduceDIte]
          · rw [restBlocks_mk]; simp only [hsucc, hi1, ↓reduceDIte, restBlocks_zero]; simp [hb]
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The live shape after the step.** -/
theorem frontAt_succ : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → k < count n → FrontAt d h par n (k + 1)
  | .mk a keys edges, h, k, par, hF, hk => by
    have hl := frontAt_leaf hF
    rw [frontAt_mk] at hF ⊢
    by_cases he : edges = []
    · subst he
      have h0 := hl.mp rfl
      rw [count_mk (.inl rfl)] at hk
      simp only [↓reduceIte] at hk
      exact ⟨hF.1, fun _ => ⟨rfl, hk⟩, fun hh => absurd h0 (by omega)⟩
    · have hh : 0 < h := by have := hl.not.mp he; omega
      obtain ⟨hlen, hj⟩ := hF.2.2 hh
      have hne : edges.map count ≠ [] := by simpa using he
      have ht0 := (lt_total_iff hne k).mp (by
        rw [count_mk (.inr hlen)] at hk
        simp only [he, ↓reduceIte] at hk
        rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < count edges[i] ∨ i + 1 < edges.length := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      simp only [hpk] at hj
      refine ⟨hF.1, fun h0 => absurd h0 (by omega), fun _ => ⟨hlen, ?_⟩⟩
      by_cases hr : r < count edges[i]
      · have hsucc : pick (edges.map count) (k + 1) = (i, r + 1) := by
          rw [pick_succ_in k hne (by rw [hpk, getD_count hp]; exact .inl hr), hpk]
        simp only [hsucc]
        intro j hj'
        refine ⟨(hj j hj').1, fun hji => ?_, fun hlt => (hj j hj').2.2 hlt⟩
        subst hji
        exact frontAt_succ _ _ _ _ ((hj j hp).2.1 rfl) hr
      · have hi1 : i + 1 < edges.length := by omega
        have hrle := pick_le (cs := edges.map count) k (by rw [List.length_map, hpk]; exact hi1)
        simp only [hpk, List.getElem_map] at hrle
        have hsucc : pick (edges.map count) (k + 1) = (i + 1, 0) := by
          rw [pick_succ_next k (by rw [hpk, List.length_map]; exact hi1)
            (by rw [hpk, getD_count hp]; omega), hpk]
        simp only [hsucc]
        intro j hj'
        refine ⟨(hj j hj').1, fun hji => ?_, fun hlt => (hj j hj').2.2 (by omega)⟩
        subst hji
        exact (frontAt_zero _ _ _).mpr ((hj (i + 1) hj').2.2 (by omega))
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **No entry left**: the live blocks are the path's. -/
theorem rest_end : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → count n ≤ k → (restBlocks n k).Perm (pathBlocks n k)
  | .mk a keys edges, h, k, par, hF, hk => by
    have hl := frontAt_leaf hF
    rw [frontAt_mk] at hF
    rw [restBlocks_mk, pathBlocks]
    by_cases he : edges = []
    · subst he; simp
    · have hh : 0 < h := by have := hl.not.mp he; omega
      obtain ⟨hlen, hj⟩ := hF.2.2 hh
      have hne : edges.map count ≠ [] := by simpa using he
      have ht0 := (lt_total_iff hne k).not.mp (by
        rw [count_mk (.inr hlen)] at hk
        simp only [he, ↓reduceIte] at hk
        rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : ¬(r < count edges[i] ∨ i + 1 < edges.length) := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      dsimp only
      simp only [hpk] at hj
      simp only [not_or, not_lt] at ht
      simp only [hp, ↓reduceDIte, List.drop_eq_nil_of_le (show edges.length ≤ i + 1 by omega),
        List.flatMap_nil, List.append_nil]
      exact ((rest_end _ _ _ _ ((hj i hp).2.1 rfl) ht.1).cons _).trans (List.perm_append_comm (l₁ := [_]))
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The live blocks after the step**: the climbed nodes' fewer. -/
theorem rest_perm : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → k < count n →
    (restBlocks n k).Perm (climbed n k ++ restBlocks n (k + 1))
  | .mk a keys edges, h, k, par, hF, hk => by
    have hl := frontAt_leaf hF
    rw [frontAt_mk] at hF
    rw [restBlocks_mk, restBlocks_mk, climbed_mk]
    by_cases he : edges = []
    · subst he; simp
    · have hh : 0 < h := by have := hl.not.mp he; omega
      obtain ⟨hlen, hj⟩ := hF.2.2 hh
      have hne : edges.map count ≠ [] := by simpa using he
      have ht0 := (lt_total_iff hne k).mp (by
        rw [count_mk (.inr hlen)] at hk
        simp only [he, ↓reduceIte] at hk
        rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < count edges[i] ∨ i + 1 < edges.length := by
        simpa only [hpk, getD_count hp, List.length_map] using ht0
      dsimp only
      simp only [hpk] at hj
      by_cases hr : r < count edges[i]
      · have hsucc : pick (edges.map count) (k + 1) = (i, r + 1) := by
          rw [pick_succ_in k hne (by rw [hpk, getD_count hp]; exact .inl hr), hpk]
        simp only [hsucc, hp, ↓reduceDIte, hr, ↓reduceIte]
        refine (((rest_perm _ _ _ _ ((hj i hp).2.1 rfl) hr).append_right _).cons _).trans ?_
        rw [List.append_assoc]
        exact List.perm_middle.symm
      · have hi1 : i + 1 < edges.length := by omega
        have hrle := pick_le (cs := edges.map count) k (by rw [List.length_map, hpk]; exact hi1)
        simp only [hpk, List.getElem_map] at hrle
        have hsucc : pick (edges.map count) (k + 1) = (i + 1, 0) := by
          rw [pick_succ_next k (by rw [hpk, List.length_map]; exact hi1)
            (by rw [hpk, getD_count hp]; omega), hpk]
        simp only [hsucc, hp, hi1, ↓reduceDIte, hr, ↓reduceIte, restBlocks_zero]
        have hd : edges.drop (i + 1) = edges[i + 1] :: edges.drop (i + 2) :=
          List.drop_eq_getElem_cons hi1
        rw [hd, List.flatMap_cons]
        refine (((rest_end _ _ _ _ ((hj i hp).2.1 rfl) (by omega)).append_right _).cons _).trans ?_
        exact List.perm_middle.symm
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The path's nodes are live. -/
theorem path_sub : ∀ (n : Node) (k : Nat), ∀ b ∈ pathBlocks n k, b ∈ restBlocks n k
  | .mk a keys edges, k => by
    rw [pathBlocks, restBlocks_mk]
    split
    · rename_i hp
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (path_sub _ _ b hb))
      · exact List.mem_cons_self
    · simp
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **A step down the first edge**: a leaf is the first edge's; above, the first child, its
nodes the node's. -/
theorem descend {h : Nat} {par : Option (BitVec 64 × Nat)} {c : Node} (hS : ShapeAt d h par c) :
    (h = 0 → frontEdge c 0 = (c.addr, 0) ∧ (c.addr, 544) ∈ nodeBlocks c) ∧
    (0 < h → ∃ c' : Node, UsizeAt d (off c.addr 544) c'.addr.toNat ∧
      ShapeAt d (h - 1) (some (c.addr, 0)) c' ∧ frontEdge c 0 = frontEdge c' 0 ∧
      (∀ b ∈ nodeBlocks c', b ∈ nodeBlocks c) ∧ (c.addr, 640) ∈ nodeBlocks c) := by
  obtain ⟨a, keys, edges⟩ := c
  rw [shapeAt_mk] at hS
  rw [frontEdge_mk, nodeBlocks_mk, pick_zero]
  refine ⟨fun h0 => ?_, fun hh => ?_⟩
  · have he := hS.2.1 h0
    subst he
    simp [Node.addr, Node.size]
  · obtain ⟨hlen, hj⟩ := hS.2.2 hh
    have h0 : 0 < edges.length := by omega
    have he : edges ≠ [] := List.ne_nil_of_length_pos h0
    refine ⟨edges[0], by simpa [Node.addr] using (hj 0 h0).1, (hj 0 h0).2, by simp [h0], fun b hb => ?_,
      by simp [Node.addr, Node.size, he]⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem h0, hb⟩)

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
