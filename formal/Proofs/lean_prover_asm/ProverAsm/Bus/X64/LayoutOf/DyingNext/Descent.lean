module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live

/-!
# A B-tree's descents and climbs, in its entry's memory

The parts of the front's path that a walk over a tree's links uses, apart from any function's code:
the front's situation (`Sit`), the path's `j`th node (`stepAt`), `path_split`'s parts (`Split`), the
blocks freed so far (`freedTo`, `Live`). A descent's node (`NodeD`) or edge word (`SlotD`) leads to
the target leaf edge in `r` loads from it (`nodeD_succ`, `nodeD_zero`, `slot_next`, `slot_node`). A
path's links (`chain_get`), its nodes' sizes (`path_size`), a node's place in it (`idxOf_getElem`).
Shared by `dying_next` and the drop of a `Form` (`drop_glue::<[Form]>`), which inlines it.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Runtime (WordAt)

/-! ## The path's parts -/

/-- The front is the edge after `k` of the tree `n`'s entries, at height `h`, or its lazy root. -/
def Sit (fr : Front) (n : Node) (h k : Nat) : Prop :=
  fr = .edge n h k ∨ (fr = .root n h ∧ k = 0)

/-- The path's `j`th node. -/
def stepAt (n : Node) (k j : Nat) : Step := (path n k).getD j ⟨0, 0, 0, 0⟩

/-- `path_split`'s parts: the nodes `pre` the front climbs out of, the entry's node `s`. -/
def Split (d : DataMem) (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step) :
    Prop :=
  path n k = pre ++ s :: post ∧ (∀ x ∈ pre, x.len ≤ x.idx) ∧ s.idx < s.len ∧
    kvAt n h k = (s.addr, pre.length, s.idx) ∧ climbed n k = pre.map Step.blk ∧
    (pre = [] → frontEdge n (k + 1) = (s.addr, s.idx + 1)) ∧
    (pre ≠ [] → ∃ c : Node, UsizeAt d (off s.addr (544 + 8 * (s.idx + 1))) c.addr.toNat ∧
      ShapeAt d (pre.length - 1) (some (s.addr, s.idx + 1)) c ∧
      frontEdge n (k + 1) = frontEdge c 0 ∧ ∀ b ∈ nodeBlocks c, b ∈ restBlocks n (k + 1))

/-- The first `j` of the path's blocks. -/
def freedTo (n : Node) (k j : Nat) : List (BitVec 64 × Nat) := ((path n k).take j).map Step.blk

/-- A block live at the entry and not freed. -/
def Live (bs F : List (BitVec 64 × Nat)) (b : BitVec 64 × Nat) : Prop := b ∈ bs ∧ b ∉ F

/-- **A descent's node** at `a`: its subtree's first leaf edge is `tgt`, at height `r`; its blocks
live and not freed. -/
def NodeD (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : Prop :=
  ∃ c par, c.addr = a ∧ ShapeAt D r par c ∧ frontEdge c 0 = tgt ∧ ∀ b ∈ nodeBlocks c, Live bs F b

/-- **A descent's edge word** at `a`, in a block live and not freed: it holds a node `NodeD` at
height `r - 1`. -/
def SlotD (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : Prop :=
  0 < r ∧ (∃ b, Live bs F b ∧ ∃ o, o + 8 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o) ∧
    ∃ c par, UsizeAt D a c.addr.toNat ∧ ShapeAt D (r - 1) par c ∧ frontEdge c 0 = tgt ∧
      ∀ b ∈ nodeBlocks c, Live bs F b

/-! ## Links along a list -/

/-- **A node's links in a chain**: its parent the next node, at the edge the path takes from it; the
last node's parent `par`; an edge at most the key count; each node above the first internal. -/
theorem chain_get {d : DataMem} : ∀ {par : Option (BitVec 64 × Nat)} {L : List Step},
    Chain d par L → ∀ j (hj : j < L.length),
    HeadAt d (if h : j + 1 < L.length then some (L[j + 1].addr, L[j + 1].idx) else par)
      L[j].addr L[j].len ∧ L[j].idx ≤ L[j].len ∧ ∀ h : j + 1 < L.length, L[j + 1].size = 640
  | _, [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | _, [s], hc, 0, _ => by simpa [Chain] using hc
  | _, [_], _, j + 1, hj => by simp at hj
  | _, s :: s' :: t, hc, 0, _ => by
    obtain ⟨h1, h2, h3, -⟩ := hc
    simpa using ⟨h1, h2, h3⟩
  | par, s :: s' :: t, hc, j + 1, hj => by
    have := chain_get hc.2.2.2 j (by simpa using hj)
    simpa using this

theorem stepAt_eq {n : Node} {k j : Nat} (hj : j < (path n k).length) :
    stepAt n k j = (path n k)[j] := by
  unfold stepAt; simp [List.getD_eq_getElem?_getD, hj]

/-- The place of a list's `j`th element when none before it is equal to it. -/
theorem idxOf_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {j : Nat} (hj : j < l.length), (∀ i (hi : i < j), l[i] ≠ l[j]) → l.idxOf l[j] = j
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: t, 0, _, _ => by simp
  | a :: t, j + 1, hj, h => by
    have ha : (a == (a :: t)[j + 1]) = false := beq_eq_false_iff_ne.mpr (h 0 (by omega))
    rw [List.idxOf_cons, ha]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_right_cancel_iff]
    simp only [List.getElem_cons_succ]
    exact (idxOf_getElem (by simpa using hj) fun i hi => by simpa using h (i + 1) (by omega))

/-- A path's node is at least 544 bytes. -/
theorem path_size : ∀ (n : Node) (k : Nat), ∀ x ∈ path n k, 544 ≤ x.size
  | .mk a keys edges, k, x, hx => by
    rw [path_mk] at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact path_size _ _ x hx
      · rw [List.mem_singleton] at hx; subst hx; exact size_ge edges
    · rw [List.mem_singleton] at hx; subst hx; exact size_ge edges
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-! ## The path's split -/

/-- A list split after `pre`: its elements before, then `s`. -/
theorem split_get {α : Type} {l pre post : List α} {s : α} (h : l = pre ++ s :: post) :
    l[pre.length]? = some s ∧ ∀ j < pre.length, l[j]? = pre[j]? := by
  subst h
  refine ⟨by simp, fun j hj => ?_⟩
  rw [List.getElem?_append_left hj]

theorem split_len {n : Node} {h kk : Nat} {D : DataMem} {pre post : List Step} {s : Step}
    (hsp : Split D n h kk pre s post) : (path n kk).length = pre.length + 1 + post.length := by
  rw [hsp.1]; simp; omega

theorem freedTo_pre {n : Node} {k : Nat} {pre post : List Step} {s : Step}
    (h : path n k = pre ++ s :: post) : freedTo n k pre.length = pre.map Step.blk := by
  rw [freedTo, h, List.take_append_of_le_length le_rfl, List.take_length]

theorem stepAt_pre {n : Node} {k : Nat} {pre post : List Step} {s : Step}
    (h : path n k = pre ++ s :: post) : stepAt n k pre.length = s := by
  unfold stepAt; rw [List.getD_eq_getElem?_getD, (split_get h).1]; rfl

/-- **The front edge's leaf**: the path's node `0`, a leaf of 544 bytes, its key count a word at 538
and at most eleven; the split: an entry after the edge is the leaf's, else the front climbs. -/
theorem leaf_facts {d : DataMem} {n : Node} {h kk : Nat} (hF : FrontAt d h none n kk)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split d n h kk pre s post) :
    (stepAt n kk 0).addr = (frontEdge n kk).1 ∧ (stepAt n kk 0).idx = (frontEdge n kk).2 ∧
      (stepAt n kk 0).size = 544 ∧ (stepAt n kk 0).len ≤ 11 ∧
      WordAt d (off (stepAt n kk 0).addr 538) 2 (stepAt n kk 0).len ∧
      ((stepAt n kk 0).idx < (stepAt n kk 0).len → pre = [] ∧ s = stepAt n kk 0) ∧
      ((stepAt n kk 0).len ≤ (stepAt n kk 0).idx → pre ≠ []) := by
  obtain ⟨hc, hl, hh, -⟩ := path_chain n h kk none hF
  have h0 : 0 < (path n kk).length := by omega
  obtain ⟨hhead, -, -⟩ := chain_get hc 0 h0
  rw [← stepAt_eq h0] at hhead
  have hp0 : (path n kk)[0]? = some (stepAt n kk 0) := by
    rw [stepAt_eq h0, List.getElem?_eq_getElem h0]
  have hhd : (path n kk).head? = some (stepAt n kk 0) := by
    rw [List.head?_eq_getElem?]; exact hp0
  rw [hhd] at hh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨h1, h2, h3⟩ := hh
  obtain ⟨hpath, hpre', hsl, -⟩ := hsp
  refine ⟨h1, h2, h3, hhead.1, hhead.2.1, fun hlt => ?_, fun hle hnil => ?_⟩
  · cases pre with
    | nil =>
      have := (split_get hpath).1
      simp only [List.length_nil] at this
      rw [hp0] at this
      exact ⟨rfl, (Option.some.inj this).symm⟩
    | cons x t =>
      have hx : x = stepAt n kk 0 := by
        have := (split_get hpath).2 0 (by simp)
        rw [hp0] at this; simpa using this.symm
      have := hpre' x List.mem_cons_self
      rw [hx] at this; omega
  · subst hnil
    have := (split_get hpath).1
    simp only [List.length_nil] at this
    rw [hp0, Option.some.injEq] at this
    rw [this] at hle; omega

/-! ## Descents' nodes -/

section
variable {D : DataMem} {bs F : List (BitVec 64 × Nat)} {tgt : BitVec 64 × Nat}

/-- **A step down** from a descent's node at height `r + 1`: its block (640 bytes) is live, its first
child's address at 544, a descent's node at height `r`, whose block is live, of 640 bytes above a
leaf. -/
theorem nodeD_succ {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt (r + 1) a) :
    Live bs F (a, 640) ∧ ∃ a', UsizeAt D (off a 544) a'.toNat ∧ NodeD D bs F tgt r a' ∧
      Live bs F (a', if r = 0 then 544 else 640) := by
  obtain ⟨c, par, rfl, hS, ht, hL⟩ := h
  obtain ⟨-, hd⟩ := descend hS
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := hd (by omega)
  refine ⟨hL _ h5, c'.addr, h1, ⟨c', _, rfl, h2, h3 ▸ ht, fun b hb => hL b (h4 b hb)⟩, ?_⟩
  simp only [Nat.add_sub_cancel] at h2
  obtain ⟨hd0, hd1⟩ := descend h2
  split
  · exact hL _ (h4 _ (hd0 (by assumption)).2)
  · obtain ⟨-, -, -, -, -, h⟩ := hd1 (by omega)
    exact hL _ (h4 _ h)

/-- **At height `0`** the node is the leaf of the target edge, at its first edge. -/
theorem nodeD_zero {a : BitVec 64} (h : NodeD D bs F tgt 0 a) : tgt = (a, 0) ∧ Live bs F (a, 544) := by
  obtain ⟨c, par, rfl, hS, ht, hL⟩ := h
  obtain ⟨hd0, -⟩ := descend hS
  obtain ⟨h1, h2⟩ := hd0 rfl
  exact ⟨ht ▸ h1, hL _ h2⟩

/-- A descent's node in agreeing memory is one. -/
theorem nodeD_mono {bs' F' : List (BitVec 64 × Nat)} (hL : ∀ b, Live bs F b → Live bs' F' b)
    {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt r a) : NodeD D bs' F' tgt r a := by
  obtain ⟨c, par, h1, h2, h3, h4⟩ := h
  exact ⟨c, par, h1, h2, h3, fun b hb => hL b (h4 b hb)⟩

/-- **A descent's node above a leaf** holds, at 544, the edge word of the next step. -/
theorem slot_next {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt (r + 1) a) :
    SlotD D bs F tgt (r + 1) (a + BitVec.ofNat 64 544) := by
  obtain ⟨hL, a', h544, ⟨c, par, rfl, hS, ht, hcL⟩, -⟩ := nodeD_succ h
  exact ⟨by omega, ⟨(a, 640), hL, 544, by simp, rfl⟩, c, par, h544, hS, ht, hcL⟩

/-- **An edge word's node** is a descent's node, one step down. -/
theorem slot_node {r : Nat} {a : BitVec 64} (h : SlotD D bs F tgt (r + 1) a) :
    ∃ c : Node, UsizeAt D a c.addr.toNat ∧ NodeD D bs F tgt r c.addr ∧
      ∃ b, Live bs F b ∧ ∃ o, o + 8 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o := by
  obtain ⟨-, hb, c, par, hu, hS, ht, hL⟩ := h
  exact ⟨c, hu, ⟨c, par, rfl, hS, ht, hL⟩, hb⟩

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
