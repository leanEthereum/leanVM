module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Contract

/-!
# `clone_subtree`'s model: the trees in memory

What `NodeAt` reads lies in the tree's blocks (`Node.blocks`), so memory that agrees on them keeps it
(`nodeAt_congr`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64.LayoutTables LeanVM.Parameters LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Agreement off a set -/

theorem bytesAt_congr {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R)
    {a : BitVec 64} {bs : List UInt8} (hb : BytesAt d a bs)
    (hR : ∀ i < bs.length, ¬R (a + BitVec.ofNat 64 i)) : BytesAt d' a bs :=
  fun i hi => (h _ (hR i hi)).trans (hb i hi)

theorem usizeAt_congr {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R)
    {a : BitVec 64} {v : Nat} (hb : UsizeAt d a v) (hR : ∀ i < 8, ¬R (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a v :=
  ⟨hb.1, bytesAt_congr h hb.2 fun i hi => hR i (by simpa [wordBytes] using hi)⟩

theorem wordAt_congr {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R)
    {a : BitVec 64} {n v : Nat} (hb : WordAt d a n v) (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v := by
  refine ⟨fun i hi => by rw [h _ (hR i hi)]; exact hb.1 i hi, ?_⟩
  rw [← hb.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [h _ (hR i (List.mem_range.mp hi))]

theorem esAt_congr {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R)
    {a : BitVec 64} {x : E} (hb : EsAt d a [x]) (hR : ∀ i < 24, ¬R (a + BitVec.ofNat 64 i)) :
    EsAt d' a [x] :=
  ⟨hb.1, bytesAt_congr h hb.2 fun i hi => hR i (by simpa [E.toBytes, K.toBytes,
    LeanVM.Protocol.KeccakHash.wordBytes] using hi)⟩

theorem usizesAt_congr {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R)
    {a : BitVec 64} {b : Buf} {xs : List Nat} (hb : UsizesAt d a b xs)
    (hR : ∀ i < 24, ¬R (a + BitVec.ofNat 64 i))
    (hB : ∀ i < 8 * xs.length, ¬R (b.ptr + BitVec.ofNat 64 i)) : UsizesAt d' a b xs := by
  have hw : ∀ o, o + 8 ≤ 24 → ∀ i < 8, ¬R (off a o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hR _ (by omega)
  obtain ⟨⟨h0, h8, h16, hl⟩, hx⟩ := hb
  refine ⟨⟨usizeAt_congr h h0 fun i hi => ?_, usizeAt_congr h h8 (hw 8 (by omega)),
    usizeAt_congr h h16 (hw 16 (by omega)), hl⟩, fun i hi => usizeAt_congr h (hx i hi) fun j hj => ?_⟩
  · simpa using hR i (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hB _ (by omega)

/-! ## Ranges -/

/-- The byte `x` of `a` is outside the range `[o, o + n)` of `a` when `x` is. -/
theorem not_inRange_off {a : BitVec 64} {o n x : Nat} (hx : x < 2 ^ 64) (hon : o + n ≤ 2 ^ 64)
    (h : x < o ∨ o + n ≤ x) : ¬InRange (a + BitVec.ofNat 64 o) n (a + BitVec.ofNat 64 x) := by
  unfold InRange
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A byte in two ranges that do not wrap: they are not apart. -/
theorem not_apart_of {a b p : BitVec 64} {n m : Nat} (ha : InRange a n p) (hb : InRange b m p)
    (hna : NoWrap a n) (hnb : NoWrap b m) : ¬Apart a n b m := by
  unfold InRange at ha hb
  unfold NoWrap at hna hnb
  unfold Apart
  rw [BitVec.toNat_sub] at ha hb
  omega

/-- A byte of the range `[o, o + k)` of `a` is in the range `[0, n)` of `a` when `o + k ≤ n`. -/
theorem inRange_sub {a p : BitVec 64} {o k n : Nat} (h : InRange (a + BitVec.ofNat 64 o) k p)
    (hk : o + k ≤ n) (hn : n ≤ 2 ^ 64) : InRange a n p := by
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

/-! ## A tree's bytes -/

theorem blocks_mk (a : BitVec 64) (keys : List (Buf × List Nat × E)) (edges : List Node) :
    (Node.mk a keys edges).blocks =
      (a, Node.size edges) :: keys.flatMap (·.1.block 8) ++ (edges.map Node.blocks).flatten := by
  rw [Node.blocks]
  simp

theorem inRange_add {a : BitVec 64} {k n : Nat} (h : k < n) : InRange a n (a + BitVec.ofNat 64 k) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A byte of the node's own block. -/
theorem inRegions_node {a : BitVec 64} {keys : List (Buf × List Nat × E)} {edges : List Node} {k : Nat}
    (hk : k < Node.size edges) : InRegions (Node.mk a keys edges).blocks (a + BitVec.ofNat 64 k) :=
  ⟨(a, Node.size edges), by rw [blocks_mk]; exact List.mem_cons_self, inRange_add hk⟩

/-- A byte of a key's buffer. -/
theorem inRegions_key {a : BitVec 64} {keys : List (Buf × List Nat × E)} {edges : List Node} {i : Nat}
    (hi : i < keys.length) {k : Nat} (hk : k < 8 * keys[i].1.cap) :
    InRegions (Node.mk a keys edges).blocks (keys[i].1.ptr + BitVec.ofNat 64 k) := by
  refine ⟨(keys[i].1.ptr, 8 * keys[i].1.cap), ?_, inRange_add hk⟩
  rw [blocks_mk]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩))
  have : keys[i].1.cap ≠ 0 := by omega
  simp [Buf.block, this]

/-- A byte of a child's blocks. -/
theorem inRegions_child {a : BitVec 64} {keys : List (Buf × List Nat × E)} {edges : List Node} {j : Nat}
    (hj : j < edges.length) {p : BitVec 64} (hp : InRegions edges[j].blocks p) :
    InRegions (Node.mk a keys edges).blocks p := by
  obtain ⟨b, hb, hr⟩ := hp
  refine ⟨b, ?_, hr⟩
  rw [blocks_mk]
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hb⟩))

/-- **Memory that agrees on a tree's blocks keeps it.** -/
theorem nodeAt_congr {d d' : DataMem} : ∀ (h : Nat) {par : Option (BitVec 64 × Nat)} {n : Node},
    NodeAt d h par n → SameOutside d d' (fun p => ¬InRegions n.blocks p) → NodeAt d' h par n
  | h, par, .mk a keys edges, hn, hs => by
    have hnode : ∀ o i, o + i < 544 → ¬¬InRegions (Node.mk a keys edges).blocks
        (off a o + BitVec.ofNat 64 i) := fun o i hi hc => hc (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRegions_node (by unfold Node.size; split <;> omega))
    rw [NodeAt.eq_def] at hn ⊢
    dsimp only at hn ⊢
    obtain ⟨hl, hlen, hpar, hkv, h0, hpos⟩ := hn
    refine ⟨hl, wordAt_congr hs hlen fun i hi => hnode 538 i (by omega), ?_,
      fun i hi => ⟨usizesAt_congr hs (hkv i hi).1 (fun j hj hc => hc ?_) fun j hj hc => hc ?_,
        esAt_congr hs (hkv i hi).2 fun j hj hc => hc ?_⟩, h0, fun hh => ⟨(hpos hh).1, fun j hj =>
          ⟨usizeAt_congr hs ((hpos hh).2 j hj).1 fun k hk hc => hc ?_,
            nodeAt_congr (h - 1) ((hpos hh).2 j hj).2 fun p hp => hs p fun hc =>
              hp fun hc' => hc (inRegions_child hj hc')⟩⟩⟩
    · cases par with
      | none => exact usizeAt_congr hs hpar fun i hi => by simpa using hnode 0 i (by omega)
      | some q =>
        exact ⟨usizeAt_congr hs hpar.1 fun i hi => by simpa using hnode 0 i (by omega),
          wordAt_congr hs hpar.2 fun i hi => hnode 536 i (by omega)⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRegions_node (by unfold Node.size; split <;> omega)
    · have := (hkv i hi).1.1.2.2.2.1
      exact inRegions_key hi (by omega)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRegions_node (by unfold Node.size; split <;> omega)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have he : edges ≠ [] := by intro he; simp [he] at hj
      have := (hpos hh).1
      exact inRegions_node (by simp only [Node.size, he, ite_false]; omega)
termination_by _ _ n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [Node.mk.sizeOf_spec]
  omega

/-! ## Writing a node's links -/

/-- The blocks are pairwise apart and do not wrap. -/
def BlocksOk (bs : List (BitVec 64 × Nat)) : Prop :=
  bs.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) ∧ ∀ b ∈ bs, NoWrap b.1 b.2

/-- The byte `q` is in one of the ranges `W` (offset, length) of `a`. -/
def InW (a : BitVec 64) (W : List (Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ w ∈ W, InRange (off a w.1) w.2 q

/-- A byte of the node outside the ranges `W`. -/
theorem not_inW_off {a : BitVec 64} {W : List (Nat × Nat)} {x : Nat} (hx : x < 2 ^ 64)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2 ^ 64 ∧ (x < w.1 ∨ w.1 + w.2 ≤ x)) :
    ¬InW a W (a + BitVec.ofNat 64 x) := fun ⟨w, hw, hr⟩ =>
  not_inRange_off hx (hW w hw).1 (hW w hw).2 hr

/-- A byte outside the node's block is outside the ranges `W` within it. -/
theorem not_inW_out {a q : BitVec 64} {W : List (Nat × Nat)} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ n) (hq : ¬InRange a n q) : ¬InW a W q := fun ⟨w, hw, hr⟩ =>
  hq (inRange_sub hr (hW w hw) hn)

/-- A byte of a key's buffer or of a child is outside the node's block. -/
theorem rest_not_node {a : BitVec 64} {keys : List (Buf × List Nat × E)} {edges : List Node}
    (hok : BlocksOk (Node.mk a keys edges).blocks) {q : BitVec 64}
    (hq : InRegions (keys.flatMap (·.1.block 8) ++ (edges.map Node.blocks).flatten) q) :
    ¬InRange a (Node.size edges) q := fun hn => by
  obtain ⟨b, hb, hr⟩ := hq
  rw [blocks_mk] at hok
  obtain ⟨hp, hnw⟩ := hok
  exact not_apart_of hn hr (hnw _ List.mem_cons_self) (hnw _ (List.mem_cons_of_mem _ hb))
    ((List.pairwise_cons.mp hp).1 b hb)

theorem key_in_rest {keys : List (Buf × List Nat × E)} {edges : List Node} {i : Nat}
    (hi : i < keys.length) {k : Nat} (hk : k < 8 * keys[i].1.cap) :
    InRegions (keys.flatMap (·.1.block 8) ++ (edges.map Node.blocks).flatten)
      (keys[i].1.ptr + BitVec.ofNat 64 k) := by
  refine ⟨(keys[i].1.ptr, 8 * keys[i].1.cap), List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩), inRange_add hk⟩
  have : keys[i].1.cap ≠ 0 := by omega
  simp [Buf.block, this]

theorem child_in_rest {keys : List (Buf × List Nat × E)} {edges : List Node} {j : Nat}
    (hj : j < edges.length) {p : BitVec 64} (hp : InRegions edges[j].blocks p) :
    InRegions (keys.flatMap (·.1.block 8) ++ (edges.map Node.blocks).flatten) p := by
  obtain ⟨b, hb, hr⟩ := hp
  exact ⟨b, List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hb⟩), hr⟩

theorem rest_in_blocks {a : BitVec 64} {keys : List (Buf × List Nat × E)} {edges : List Node}
    {q : BitVec 64} (hq : InRegions (keys.flatMap (·.1.block 8) ++ (edges.map Node.blocks).flatten) q) :
    InRegions (Node.mk a keys edges).blocks q := by
  obtain ⟨b, hb, hr⟩ := hq
  exact ⟨b, by rw [blocks_mk]; exact List.mem_cons_of_mem _ hb, hr⟩

theorem size_le (edges : List Node) : 544 ≤ Node.size edges ∧ Node.size edges ≤ 640 := by
  unfold Node.size; split <;> omega

/-- **A root's parent link** `(p, j)` written over a tree whose blocks are apart: it is a child. -/
theorem nodeAt_relink {d d' : DataMem} {h : Nat} {c : Node} {p : BitVec 64} {j : Nat}
    (hc : NodeAt d h none c) (hok : BlocksOk c.blocks) (hp : UsizeAt d' c.addr p.toNat)
    (hj : WordAt d' (off c.addr 536) 2 j)
    (hs : SameOutside d d' (fun q => ¬InRegions c.blocks q ∨ InW c.addr [(0, 8), (536, 2)] q)) :
    NodeAt d' h (some (p, j)) c := by
  obtain ⟨a, keys, edges⟩ := c
  have hW : ∀ w ∈ [(0, 8), (536, 2)], w.1 + w.2 ≤ Node.size edges := by
    have := size_le edges; simp; omega
  have hfld : ∀ o i, o + i < Node.size edges → 8 ≤ o + i → (o + i < 536 ∨ 538 ≤ o + i) →
      ¬(¬InRegions (Node.mk a keys edges).blocks (off a o + BitVec.ofNat 64 i) ∨
        InW a [(0, 8), (536, 2)] (off a o + BitVec.ofNat 64 i)) := fun o i h1 h2 h3 hc => by
    have := size_le edges
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
    refine hc.elim (fun hc => hc (inRegions_node h1)) ?_
    exact not_inW_off (by omega) (by simp; omega)
  have hrest : ∀ q, InRegions (keys.flatMap (·.1.block 8) ++ (edges.map Node.blocks).flatten) q →
      ¬(¬InRegions (Node.mk a keys edges).blocks q ∨ InW a [(0, 8), (536, 2)] q) := fun q hq hc =>
    hc.elim (fun hc => hc (rest_in_blocks hq))
      (not_inW_out (by have := size_le edges; omega) hW (rest_not_node hok hq))
  rw [NodeAt.eq_def] at hc ⊢
  dsimp only at hc ⊢
  obtain ⟨hl, hlen, -, hkv, h0, hpos⟩ := hc
  have hsz := size_le edges
  refine ⟨hl, wordAt_congr hs hlen fun i hi => hfld 538 i (by omega) (by omega) (by omega),
    ⟨hp, hj⟩, fun i hi => ⟨usizesAt_congr hs (hkv i hi).1 (fun k hk => ?_) fun k hk => ?_,
      esAt_congr hs (hkv i hi).2 fun k hk => ?_⟩, h0, fun hh => ⟨(hpos hh).1, fun j' hj' =>
        ⟨usizeAt_congr hs ((hpos hh).2 j' hj').1 fun k hk => ?_,
          nodeAt_congr (h - 1) ((hpos hh).2 j' hj').2 fun q hq => hs q fun hc =>
            hrest q (child_in_rest hj' (Classical.byContradiction hq)) hc⟩⟩⟩
  · exact hfld (8 + 24 * i) k (by omega) (by omega) (by omega)
  · exact hrest _ (key_in_rest hi (by have := (hkv i hi).1.1.2.2.2.1; omega))
  · exact hfld (272 + 24 * i) k (by omega) (by omega) (by omega)
  · have he : Node.size edges = 640 := by
      have := (hpos hh).1
      have he : edges ≠ [] := fun he => by simp [he] at this
      simp [Node.size, he]
    have := (hpos hh).1
    exact hfld (544 + 8 * j') k (by omega) (by omega) (by omega)

/-- The ranges a key's append writes: the length, key `i`, value `i`, and with a child `c` edge
`i + 1`. -/
def appendW (i : Nat) (cs : List Node) : List (Nat × Nat) :=
  [(538, 2), (8 + 24 * i, 24), (272 + 24 * i, 24)] ++ cs.map fun _ => (552 + 8 * i, 8)

/-- **A key appended to a node** (and, below a leaf, a child after it): the length, the key, the
value and the edge written, the rest of the tree's blocks as they were. -/
theorem nodeAt_push {d d' : DataMem} {h : Nat} {a : BitVec 64} {ks : List (Buf × List Nat × E)}
    {es cs : List Node} {k : Buf × List Nat × E}
    (hn : NodeAt d h none (.mk a ks es)) (hok : BlocksOk (Node.mk a ks es).blocks)
    (hi : ks.length < 11) (hcs : (h = 0 → cs = []) ∧ (0 < h → cs.length = 1))
    (hlen : WordAt d' (off a 538) 2 (ks.length + 1))
    (hk : UsizesAt d' (off a (8 + 24 * ks.length)) k.1 k.2.1)
    (hv : EsAt d' (off a (272 + 24 * ks.length)) [k.2.2])
    (hc : ∀ c ∈ cs, UsizeAt d' (off a (552 + 8 * ks.length)) c.addr.toNat ∧
      NodeAt d' (h - 1) (some (a, ks.length + 1)) c)
    (hs : SameOutside d d' (fun q => ¬InRegions (Node.mk a ks es).blocks q ∨
      InW a (appendW ks.length cs) q)) :
    NodeAt d' h none (.mk a (ks ++ [k]) (es ++ cs)) := by
  rw [NodeAt.eq_def] at hn ⊢
  dsimp only at hn ⊢
  obtain ⟨-, -, hpar, hkv, h0, hpos⟩ := hn
  have hsz := size_le es
  have hes : 0 < h → es.length = ks.length + 1 ∧ Node.size es = 640 := fun hh => by
    have := (hpos hh).1
    have he : es ≠ [] := fun he => by simp [he] at this
    exact ⟨this, by simp [Node.size, he]⟩
  have hW : ∀ w ∈ appendW ks.length cs, w.1 + w.2 ≤ Node.size es := by
    intro w hw
    simp only [appendW, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | ⟨c, hc, rfl⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · rcases Nat.eq_zero_or_pos h with h0' | hh
      · simp [hcs.1 h0'] at hc
      · simp; have := (hes hh).2; omega
  have hfld : ∀ o i, o + i < Node.size es → (∀ w ∈ appendW ks.length cs, i + o < w.1 ∨ w.1 + w.2 ≤ o + i) →
      ¬(¬InRegions (Node.mk a ks es).blocks (off a o + BitVec.ofNat 64 i) ∨
        InW a (appendW ks.length cs) (off a o + BitVec.ofNat 64 i)) := fun o i h1 h2 hc => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
    refine hc.elim (fun hc => hc (inRegions_node h1)) ?_
    exact not_inW_off (by omega) fun w hw => ⟨by have := hW w hw; omega, by have := h2 w hw; omega⟩
  have hrest : ∀ q, InRegions (ks.flatMap (·.1.block 8) ++ (es.map Node.blocks).flatten) q →
      ¬(¬InRegions (Node.mk a ks es).blocks q ∨ InW a (appendW ks.length cs) q) := fun q hq hc =>
    hc.elim (fun hc => hc (rest_in_blocks hq)) (not_inW_out (by omega) hW (rest_not_node hok hq))
  have hcW : ∀ w ∈ appendW ks.length cs, w = (538, 2) ∨ w = (8 + 24 * ks.length, 24) ∨
      w = (272 + 24 * ks.length, 24) ∨ w = (552 + 8 * ks.length, 8) := by
    intro w hw
    simp only [appendW, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hw
    rcases hw with (h | h | h) | ⟨_, _, h⟩ <;> simp [h]
  refine ⟨by simp; omega, by simpa using hlen, ?_, fun i hi' => ?_, fun hh => by simp [h0 hh, hcs.1 hh],
    fun hh => ⟨?_, fun j hj => ?_⟩⟩
  · exact usizeAt_congr hs hpar fun i hi' => by
      simpa using hfld 0 i (by omega) fun w hw => by rcases hcW w hw with rfl | rfl | rfl | rfl <;> simp <;> omega
  · simp only [List.length_append, List.length_singleton] at hi'
    by_cases hlt : i < ks.length
    · rw [List.getElem_append_left hlt]
      refine ⟨usizesAt_congr hs (hkv i hlt).1 (fun j hj => hfld (8 + 24 * i) j (by omega) fun w hw => ?_)
        fun j hj => hrest _ (key_in_rest hlt (by have := (hkv i hlt).1.1.2.2.2.1; omega)),
        esAt_congr hs (hkv i hlt).2 fun j hj => hfld (272 + 24 * i) j (by omega) fun w hw => ?_⟩
      · rcases hcW w hw with rfl | rfl | rfl | rfl <;> simp <;> omega
      · rcases hcW w hw with rfl | rfl | rfl | rfl <;> simp <;> omega
    · have hieq : i = ks.length := by omega
      subst hieq
      rw [List.getElem_append_right (by omega)]
      simpa using ⟨hk, hv⟩
  · obtain ⟨hl, -⟩ := hes hh
    simp [hl, hcs.2 hh]
  · obtain ⟨hl, hs640⟩ := hes hh
    simp only [List.length_append] at hj
    by_cases hlt : j < es.length
    · rw [List.getElem_append_left hlt]
      refine ⟨usizeAt_congr hs ((hpos hh).2 j hlt).1 fun k hk => hfld (544 + 8 * j) k (by omega) fun w hw => ?_,
        nodeAt_congr (h - 1) ((hpos hh).2 j hlt).2 fun q hq => hs q fun hc =>
          hrest q (child_in_rest hlt (Classical.byContradiction hq)) hc⟩
      rcases hcW w hw with rfl | rfl | rfl | rfl <;> simp <;> omega
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (hcs.2 hh)
      have hj' : j = es.length := by simp at hj; omega
      subst hj'
      rw [List.getElem_append_right (by omega)]
      have := hc c List.mem_cons_self
      simp only [Nat.sub_self, List.getElem_cons_zero, hl]
      simpa [show 544 + 8 * (ks.length + 1) = 552 + 8 * ks.length by omega] using this

/-- **An empty node**: its parent `0` and its length `0`; a leaf, or over its first child. -/
theorem nodeAt_start {d : DataMem} {h : Nat} {a : BitVec 64} {cs : List Node}
    (hcs : (h = 0 → cs = []) ∧ (0 < h → cs.length = 1)) (hp : UsizeAt d a 0)
    (hlen : WordAt d (off a 538) 2 0)
    (hc : ∀ c ∈ cs, UsizeAt d (off a 544) c.addr.toNat ∧ NodeAt d (h - 1) (some (a, 0)) c) :
    NodeAt d h none (.mk a [] cs) := by
  rw [NodeAt.eq_def]
  dsimp only
  refine ⟨by simp, by simpa using hlen, hp, fun i hi => by simp at hi, fun hh => hcs.1 hh,
    fun hh => ⟨by simp [hcs.2 hh], fun j hj => ?_⟩⟩
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (hcs.2 hh)
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  simpa using hc c List.mem_cons_self

/-! ## A clone's entries, count and blocks -/

theorem weave_length {α : Type} : ∀ (cs : List (List α)) (ks : List α),
    (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | c :: cs, k :: ks => by simp [Node.weave, weave_length cs ks]; omega
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave, List.length_flatten]

theorem entries_mk (a : BitVec 64) (ks : List (Buf × List Nat × E)) (es : List Node) :
    (Node.mk a ks es).entries = Node.weave (es.map Node.entries) (ks.map (·.2)) := by
  rw [Node.entries]
  simp

theorem count_mk (a : BitVec 64) (ks : List (Buf × List Nat × E)) (es : List Node) :
    count (.mk a ks es) = (es.map count).sum + ks.length := by
  simp only [count, entries_mk, weave_length, List.length_map, List.map_map, Function.comp_def]
  rfl

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp; omega

/-- A child's count is at most its parent's. -/
theorem count_child {a : BitVec 64} {ks : List (Buf × List Nat × E)} {es : List Node} {j : Nat}
    (hj : j < es.length) : count es[j] ≤ count (.mk a ks es) := by
  rw [count_mk]
  have := le_sum_of_mem (List.mem_map_of_mem (f := count) (List.getElem_mem hj))
  omega

/-- A clone holds the source's entries when its keys' monomials and values and its children's
entries are the source's. -/
theorem entries_copy {a a' : BitVec 64} {ks ks' : List (Buf × List Nat × E)} {es es' : List Node}
    (hk : ks'.map (·.2) = ks.map (·.2)) (he : es'.map Node.entries = es.map Node.entries) :
    (Node.mk a' ks' es').entries = (Node.mk a ks es).entries := by
  rw [entries_mk, entries_mk, hk, he]

theorem blocks_push_perm (a : BitVec 64) (ks : List (Buf × List Nat × E)) {es cs : List Node}
    (k : Buf × List Nat × E) (hcs : es = [] → cs = []) :
    (Node.mk a (ks ++ [k]) (es ++ cs)).blocks.Perm
      ((Node.mk a ks es).blocks ++ (k.1.block 8 ++ (cs.map Node.blocks).flatten)) := by
  have hs : Node.size (es ++ cs) = Node.size es := by
    unfold Node.size; by_cases he : es = [] <;> simp [he, hcs]
  rw [blocks_mk, blocks_mk, hs]
  simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.flatten_append,
    List.cons_append, List.append_assoc]
  refine List.Perm.cons _ (List.Perm.append_left _ ?_)
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

end

end ProverAsm.Bus.X64.LayoutTables.Clone
