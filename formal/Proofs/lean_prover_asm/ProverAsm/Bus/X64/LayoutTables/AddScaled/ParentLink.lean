module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentKey

/-!
# `Form::add_scaled`: a parent's children relinked

After the insertion into a parent with room the code writes each child's parent link from the new edge on,
the children's indices having moved. `LinkAt d h par n J` is `NodeAt d (h + 1) par n` but for the children
from `J` on, which are in memory with any parent; `link_step` relinks child `J` (`nodeAt_relink`), `link_done`
gives `NodeAt` once all are.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)

@[expose] public section

/-- **A node at height `h + 1` with its children from `J` on not yet relinked**: its keys, length, parent link
and edges as `NodeAt` has them; children below `J` below it, the others in memory with any parent. -/
def LinkAt (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) : Node → Nat → Prop
  | .mk a ks es, J =>
    ks.length ≤ 11 ∧ WordAt d (off a 538) 2 ks.length ∧ ParAt d a par ∧
      (∀ i (hi : i < ks.length), KeyAt d a i ks[i] ∧ ValAt d a i ks[i]) ∧ es.length = ks.length + 1 ∧
      ∀ j (hj : j < es.length), UsizeAt d (off a (544 + 8 * j)) es[j].addr.toNat ∧
        (j < J → NodeAt d h (some (a, j)) es[j]) ∧ (J ≤ j → ∃ q, NodeAt d h q es[j])

/-- **All children relinked**: the node. -/
theorem link_done {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    {es : List Node} (hL : LinkAt d h par (.mk a ks es) es.length) : NodeAt d (h + 1) par (.mk a ks es) := by
  obtain ⟨hl, hlen, hpar, hkv, hel, hes⟩ := hL
  rw [NodeAt.eq_def]
  refine ⟨hl, hlen, ?_, hkv, fun h0 => absurd h0 (by omega), fun _ => ⟨hel, fun j hj => ⟨(hes j hj).1, ?_⟩⟩⟩
  · cases par with
    | none => exact hpar
    | some q => exact hpar
  · simpa using (hes j hj).2.1 hj

/-- **A node's blocks apart**: a key's buffer and a child's share no byte, nor two children. -/
theorem blocks_parts {a : BitVec 64} {ks : List KV} {es : List Node} (hbo : BlocksOk (Node.mk a ks es).blocks) :
    (∀ q, InRegions (ks.flatMap (·.1.block 8)) q → ∀ j (hj : j < es.length), ¬InRegions es[j].blocks q) ∧
      ∀ j J (hj : j < es.length) (hJ : J < es.length), j ≠ J → ∀ q, InRegions es[j].blocks q →
        ¬InRegions es[J].blocks q := by
  obtain ⟨hpw, hnw⟩ := hbo
  rw [Clone.blocks_mk] at hpw hnw
  have hp := (List.pairwise_append.mp (List.pairwise_cons.mp hpw).2)
  have hnw' : ∀ b ∈ ks.flatMap (·.1.block 8) ++ (es.map Node.blocks).flatten, NoWrap b.1 b.2 := fun b hb =>
    hnw b (List.mem_cons_of_mem _ hb)
  have hC : ∀ j (hj : j < es.length), ∀ b ∈ es[j].blocks, b ∈ (es.map Node.blocks).flatten := fun j hj b hb =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hb⟩
  refine ⟨fun q ⟨x, hx, h1⟩ j hj ⟨y, hy, h2⟩ => ?_, fun j J hj hJ hne q ⟨x, hx, h1⟩ ⟨y, hy, h2⟩ => ?_⟩
  · exact not_apart_of h1 h2 (hnw' x (List.mem_append_left _ hx))
      (hnw' y (List.mem_append_right _ (hC j hj y hy))) (hp.2.2 x hx y (hC j hj y hy))
  · have hpf := (List.pairwise_flatten.mp hp.2.1).2
    rw [List.pairwise_iff_getElem] at hpf
    have hx' := hnw' x (List.mem_append_right _ (hC j hj x hx))
    have hy' := hnw' y (List.mem_append_right _ (hC J hJ y hy))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hpf j J (by simpa using hj) (by simpa using hJ) hlt
      simp only [List.getElem_map] at this
      exact not_apart_of h1 h2 hx' hy' (this x hx y hy)
    · have := hpf J j (by simpa using hJ) (by simpa using hj) hlt
      simp only [List.getElem_map] at this
      exact not_apart_of h2 h1 hy' hx' (this y hy x hx)

/-- A byte of a child's link words is the child's. -/
theorem inW_child {c : Node} (hnw : NoWrap c.addr (Node.size c.edges)) {q : BitVec 64}
    (h : InW c.addr [(0, 8), (536, 2)] q) : InRegions c.blocks q := by
  obtain ⟨ca, cks, ces⟩ := c
  have := (Clone.size_le ces).1
  refine ⟨(ca, Node.size ces), by rw [Clone.blocks_mk]; exact List.mem_cons_self, ?_⟩
  obtain ⟨w, hw, hr⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  refine Clone.inRange_sub (o := w.1) (k := w.2) ?_ (by rcases hw with rfl | rfl <;> simp <;> omega)
    (by change ca.toNat + Node.size ces ≤ 2 ^ 64 at hnw; omega)
  exact hr

/-- A child's block is its node's. -/
theorem child_mem {a : BitVec 64} {ks : List KV} {es : List Node} {j : Nat} (hj : j < es.length)
    {b : BitVec 64 × Nat} (hb : b ∈ es[j].blocks) : b ∈ (Node.mk a ks es).blocks := by
  rw [Clone.blocks_mk]
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hb⟩))

/-- A node's own block. -/
theorem own_blk (c : Node) : (c.addr, Node.size c.edges) ∈ c.blocks := by
  obtain ⟨ca, cks, ces⟩ := c
  rw [Clone.blocks_mk]
  exact List.mem_cons_self

/-- A child's blocks, apart. -/
theorem child_ok {a : BitVec 64} {ks : List KV} {es : List Node} (hbo : BlocksOk (Node.mk a ks es).blocks)
    {j : Nat} (hj : j < es.length) : BlocksOk es[j].blocks := by
  refine ⟨?_, fun b hb => hbo.2 b (child_mem hj hb)⟩
  have hpw := hbo.1
  rw [Clone.blocks_mk] at hpw
  exact (List.pairwise_flatten.mp (List.pairwise_append.mp (List.pairwise_cons.mp hpw).2).2.1).1 _
    (List.mem_map_of_mem (List.getElem_mem hj))

/-- **Child `J` relinked**: memory that changes off the node's blocks or in `J`'s link words, `J`'s parent link
`(a, J)` written. -/
theorem link_step {d d' : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    {es : List Node} {J : Nat} (hL : LinkAt d h par (.mk a ks es) J) (hbo : BlocksOk (Node.mk a ks es).blocks)
    (hJ : J < es.length) (hp : UsizeAt d' es[J].addr a.toNat) (hjw : WordAt d' (off es[J].addr 536) 2 J)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → ¬InRegions (Node.mk a ks es).blocks q ∨ InW es[J].addr [(0, 8), (536, 2)] q) :
    LinkAt d' h par (.mk a ks es) (J + 1) := by
  obtain ⟨hl, hlen, hpar, hkv, hel, hes⟩ := hL
  obtain ⟨hK, hCC⟩ := blocks_parts hbo
  have hnwJ : NoWrap es[J].addr (Node.size es[J].edges) := hbo.2 _ (child_mem hJ (own_blk _))
  have hR' : ∀ q, R q → ¬InRegions (Node.mk a ks es).blocks q ∨ InRegions es[J].blocks q := fun q hq =>
    (hR q hq).imp id (inW_child hnwJ)
  have hsz : Node.size es = 640 := by
    unfold Node.size; split
    · next h0 => rw [h0] at hel; simp at hel
    · rfl
  have hown : ∀ x < 640, ¬R (a + BitVec.ofNat 64 x) := fun x hx hr =>
    (hR' _ hr).elim (fun h' => h' (Clone.inRegions_node (by omega)))
      fun h' => Clone.rest_not_node hbo (Clone.child_in_rest hJ h') (by rw [hsz]; exact Clone.inRange_add hx)
  have hoff : ∀ o t, o + t < 640 → ¬R (off a o + BitVec.ofNat 64 t) := fun o t h hr => by
    rw [off, addr_add] at hr; exact hown _ h hr
  -- a byte of another child is kept
  have hother : ∀ j (hj : j < es.length), j ≠ J → SameOutside d d' (fun q => ¬InRegions es[j].blocks q) :=
    fun j hj hne q hq => hs q fun hr => (hR' q hr).elim (fun h' => h' (Clone.inRegions_child hj (not_not.mp hq)))
      fun h' => hCC j J hj hJ hne q (not_not.mp hq) h'
  refine ⟨hl, Clone.wordAt_congr hs hlen fun t ht => hoff _ _ (by omega),
    parAt_congr hpar hs (fun t ht => hown t (by omega)) (fun t ht => hoff _ _ (by omega)),
    fun i hi => ⟨Clone.usizesAt_congr hs (hkv i hi).1 (fun t ht => hoff _ _ (by omega)) fun u hu hr => ?_,
      Clone.esAt_congr hs (hkv i hi).2 fun t ht => hoff _ _ (by omega)⟩, hel, fun j hj =>
          ⟨?_, fun hjJ => ?_, fun hjJ => ?_⟩⟩
  · have hcap : ks[i].2.1.length ≤ ks[i].1.cap := (hkv i hi).1.1.2.2.2.1
    have hc0 : ks[i].1.cap ≠ 0 := by omega
    have hkq : InRegions (ks.flatMap (·.1.block 8)) (ks[i].1.ptr + BitVec.ofNat 64 u) :=
      ⟨(ks[i].1.ptr, 8 * ks[i].1.cap), List.mem_flatMap.mpr ⟨ks[i], List.getElem_mem hi, by simp [Buf.block, hc0]⟩,
        Clone.inRange_add (by omega)⟩
    exact (hR' _ hr).elim (fun h' => h' (Clone.inRegions_key hi (by omega))) fun h' => hK _ hkq J hJ h'
  · exact Clone.usizeAt_congr hs (hes j hj).1 fun t ht => hoff _ _ (by omega)
  · rcases Nat.lt_or_ge j J with hlt | hge
    · exact Clone.nodeAt_congr h ((hes j hj).2.1 hlt) (hother j hj (by omega))
    · obtain rfl : j = J := by omega
      obtain ⟨q, hq⟩ := (hes j hj).2.2 le_rfl
      exact Clone.nodeAt_relink hq (child_ok hbo hj) hp hjw (hs.mono fun q hq => (hR q hq).imp
        (fun h' h'' => h' (Clone.inRegions_child hJ h'')) id)
  · obtain ⟨q, hq⟩ := (hes j hj).2.2 (by omega)
    exact ⟨q, Clone.nodeAt_congr h hq (hother j hj (by omega))⟩

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
