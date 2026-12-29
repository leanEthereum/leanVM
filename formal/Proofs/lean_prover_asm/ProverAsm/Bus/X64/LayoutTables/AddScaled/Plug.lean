module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Model
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Facts

/-!
# `Form::add_scaled`: a subtree replaced in memory

The insertion rewrites one node (and, splitting, adds others) below parents it does not touch.

- `blocks_plug_perm`: the tree's blocks are the subtree's and those of the rest of the path, which do not
  depend on the subtree.
- `nodeAt_sub`: the tree in memory holds each subtree on the path, at its height, below its parent.
- `nodeAt_plug`: memory that changes only in the subtree's blocks (or off the tree), holding a new
  subtree at the same address, holds the tree with it.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Bus.X64.LayoutTables.Clone

@[expose] public section

/-- The parent link of the subtree below the parents `ctx`: none at the root. -/
def parOf (ctx : Path) : Option (BitVec 64 × Nat) := ctx.head?.map fun q => (q.1.addr, q.2)

theorem addr_setEdge (p : Node) (i : Nat) (n : Node) : (p.setEdge i n).addr = p.addr := by
  obtain ⟨a, ks, es⟩ := p
  rfl

theorem addr_plug : ∀ (ctx : Path) (n n' : Node), n'.addr = n.addr → (plug ctx n').addr = (plug ctx n).addr
  | [], _, _, h => h
  | (p, i) :: ctx, n, n', _ => addr_plug ctx _ _ (by rw [addr_setEdge, addr_setEdge])

theorem size_set (es : List Node) (i : Nat) (n : Node) : Node.size (es.set i n) = Node.size es := by
  unfold Node.size
  by_cases h : es = [] <;> simp [h]

/-- A child's blocks among the node's: the node's own, the keys' buffers, the other children's. -/
theorem blocks_setEdge (a : BitVec 64) (ks : List KV) (es : List Node) {i : Nat} (hi : i < es.length)
    (n : Node) : ((Node.mk a ks es).setEdge i n).blocks.Perm
      (n.blocks ++ ((a, Node.size es) :: ks.flatMap (·.1.block 8) ++ ((es.eraseIdx i).map Node.blocks).flatten)) := by
  simp only [Node.setEdge, blocks_mk, size_set]
  have h1 : (es.set i n).Perm (n :: es.eraseIdx i) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr (fun h => absurd hi h), List.eraseIdx_eq_take_drop_succ]
    exact List.perm_middle
  have hset := (h1.map Node.blocks).flatten
  simp only [List.map_cons, List.flatten_cons] at hset
  refine (List.Perm.cons _ (hset.append_left _)).trans ?_
  rw [← List.cons_append, ← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- **The tree's blocks around a subtree**: the subtree's and those of the rest of the path. -/
theorem blocks_plug_perm : ∀ (ctx : Path), PathOk ctx →
    ∃ R : List (BitVec 64 × Nat), ∀ n : Node, (plug ctx n).blocks.Perm (n.blocks ++ R)
  | [], _ => ⟨[], fun n => by simp [plug]⟩
  | (.mk a ks es, i) :: ctx, hok => by
    have hi : i < es.length := (hok _ List.mem_cons_self).2
    obtain ⟨R, hR⟩ := blocks_plug_perm ctx fun q hq => hok q (List.mem_cons_of_mem _ hq)
    refine ⟨((a, Node.size es) :: ks.flatMap (·.1.block 8) ++ ((es.eraseIdx i).map Node.blocks).flatten) ++ R,
      fun n => ?_⟩
    refine (hR _).trans ?_
    rw [← List.append_assoc]
    exact (blocks_setEdge a ks es hi n).append_right R

/-- A tree's blocks pairwise apart, none wrapping. -/
theorem blocksOk_perm {l l' : List (BitVec 64 × Nat)} (hp : l.Perm l') (h : BlocksOk l) : BlocksOk l' :=
  ⟨(hp.pairwise_iff fun {_ _} h => apart_symm h).mp h.1, fun b hb => h.2 b (hp.mem_iff.mpr hb)⟩

/-- **The subtree on the path**: the tree holds it at its height, below its parent. -/
theorem nodeAt_sub {d : DataMem} : ∀ (ctx : Path) {h : Nat} {n : Node}, PathOk ctx →
    NodeAt d (h + ctx.length) none (plug ctx n) → NodeAt d h (parOf ctx) n
  | [], _, _, _, hn => by simpa [plug, parOf] using hn
  | (.mk a ks es, i) :: ctx, h, n, hok, hn => by
    have hi : i < es.length := (hok _ List.mem_cons_self).2
    have hp := nodeAt_sub ctx (h := h + 1) (fun q hq => hok q (List.mem_cons_of_mem _ hq))
      (by simpa [plug, Nat.add_assoc, Nat.add_comm 1] using hn)
    simp only [Node.setEdge] at hp
    rw [NodeAt.eq_def] at hp
    obtain ⟨-, -, -, -, -, hpos⟩ := hp
    have := ((hpos (by omega)).2 i (by simpa using hi)).2
    simpa [parOf, Node.addr] using this

/-- **A child replaced**: the parent's bytes, its keys and its other children are off the old child's
blocks, so memory that changes only there (or off the parent's blocks) and holds the new child at the
same address holds the parent with it. -/
theorem nodeAt_setEdge {d d' : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {ks : List KV} {es : List Node} {i : Nat} (hi : i < es.length) {n n' : Node}
    (hn : NodeAt d (h + 1) par ((Node.mk a ks es).setEdge i n))
    (hok : BlocksOk ((Node.mk a ks es).setEdge i n).blocks)
    (hn' : NodeAt d' h (some (a, i)) n') (ha : n'.addr = n.addr) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R)
    (hR : ∀ p, R p → InRegions n.blocks p ∨ ¬InRegions ((Node.mk a ks es).setEdge i n).blocks p) :
    NodeAt d' (h + 1) par ((Node.mk a ks es).setEdge i n') := by
  have hperm := blocks_setEdge a ks es hi n
  have hok' := blocksOk_perm hperm hok
  set rest := (a, Node.size es) :: ks.flatMap (·.1.block 8) ++ ((es.eraseIdx i).map Node.blocks).flatten
    with hrest_def
  -- a byte of the parent's other blocks: not the child's, so not changed
  have hrest : SameOutside d d' fun p => ¬InRegions rest p := by
    intro p hp
    obtain ⟨b, hb, hin⟩ := Classical.not_not.mp hp
    refine (hs _ fun hr => ?_)
    rcases hR _ hr with hc | hc
    · obtain ⟨c, hc, hinc⟩ := hc
      have hap := (List.pairwise_append.mp hok'.1).2.2 c hc b hb
      exact not_apart_of hinc hin (hok'.2 c (List.mem_append_left _ hc))
        (hok'.2 b (List.mem_append_right _ hb)) hap
    · exact hc ⟨b, hperm.mem_iff.mpr (List.mem_append_right _ hb), hin⟩
  have hle : es ≠ [] := fun he => by simp [he] at hi
  have h640 : Node.size es = 640 := by simp [Node.size, hle]
  have hin' : ∀ o w, o + w ≤ 640 → ∀ j < w, ¬¬InRegions rest (off a o + BitVec.ofNat 64 j) :=
    fun o w hw j hj hc => hc ⟨_, List.mem_cons_self .., by
      rw [h640, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add (by omega)⟩
  have hes : (es.set i n).length = es.length := List.length_set ..
  simp only [Node.setEdge] at hn ⊢
  rw [NodeAt.eq_def] at hn ⊢
  dsimp only at hn ⊢
  obtain ⟨hl, hlen, hpar, hkv, -, hpos⟩ := hn
  obtain ⟨hlen', hch⟩ := hpos (by omega)
  refine ⟨hl, wordAt_congr hrest hlen (hin' 538 2 (by omega)), ?_, fun j hj => ⟨?_, ?_⟩, fun h0' => by omega,
    fun _ => ⟨by rw [List.length_set]; rw [hes] at hlen'; exact hlen', fun j hj => ?_⟩⟩
  · cases par with
    | none => exact usizeAt_congr hrest hpar fun j hj => by simpa [off] using hin' 0 8 (by omega) j hj
    | some q => exact ⟨usizeAt_congr hrest hpar.1 fun j hj => by simpa [off] using hin' 0 8 (by omega) j hj,
        wordAt_congr hrest hpar.2 (hin' 536 2 (by omega))⟩
  · refine usizesAt_congr hrest (hkv j hj).1 (hin' (8 + 24 * j) 24 (by omega)) fun u hu hc => hc ?_
    have hcap : ks[j].1.cap ≠ 0 := by have := (hkv j hj).1.1.2.2.2.1; omega
    exact ⟨(ks[j].1.ptr, 8 * ks[j].1.cap), List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, by simp [Buf.block, hcap]⟩)),
      inRange_add (by have := (hkv j hj).1.1.2.2.2.1; omega)⟩
  · exact esAt_congr hrest (hkv j hj).2 (hin' (272 + 24 * j) 24 (by omega))
  · have hj' : j < (es.set i n).length := by simpa using hj
    obtain ⟨hw, hc⟩ := hch j hj'
    have hw' : UsizeAt d' (off a (544 + 8 * j)) (es.set i n)[j].addr.toNat :=
      usizeAt_congr hrest hw (hin' (544 + 8 * j) 8 (by rw [hes] at hlen'; have := hj; simp at this; omega))
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem_set_self] at hw hw' ⊢
      exact ⟨by rw [ha]; exact hw', hn'⟩
    · have hne : (es.set i n')[j] = es[j]'(by simpa using hj) := by simp [Ne.symm hji]
      have hne' : (es.set i n)[j] = es[j]'(by simpa using hj) := by simp [Ne.symm hji]
      rw [hne] at ⊢
      rw [hne'] at hw' hc
      refine ⟨hw', nodeAt_congr h hc fun p hp => hrest p fun hr => hp fun ⟨b, hb, hin⟩ => hr ⟨b, ?_, hin⟩⟩
      have hmem : es[j]'(by simpa using hj) ∈ es.eraseIdx i :=
        List.mem_eraseIdx_iff_getElem.mpr ⟨j, by simpa using hj, hji, rfl⟩
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hmem, hb⟩)

/-- **The tree with a subtree replaced**: memory that changes only in the subtree's blocks (or off the
tree's), holding a new subtree at the same address below the same parent, holds the tree with it. -/
theorem nodeAt_plug {d d' : DataMem} : ∀ (ctx : Path) {h : Nat} {n n' : Node}, PathOk ctx →
    NodeAt d (h + ctx.length) none (plug ctx n) → BlocksOk (plug ctx n).blocks →
    NodeAt d' h (parOf ctx) n' → n'.addr = n.addr → ∀ {R : BitVec 64 → Prop}, SameOutside d d' R →
    (∀ p, R p → InRegions n.blocks p ∨ ¬InRegions (plug ctx n).blocks p) →
    NodeAt d' (h + ctx.length) none (plug ctx n')
  | [], _, _, _, _, _, _, hn', _, _, _, _ => by simpa [plug, parOf] using hn'
  | (.mk a ks es, i) :: ctx, h, n, n', hok, hn, hbo, hn', ha, R, hs, hR => by
    have hi : i < es.length := (hok _ List.mem_cons_self).2
    have hok' : PathOk ctx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
    have hn1 : NodeAt d (h + 1 + ctx.length) none (plug ctx ((Node.mk a ks es).setEdge i n)) := by
      simpa [plug, Nat.add_assoc, Nat.add_comm 1] using hn
    obtain ⟨Rb, hRb⟩ := blocks_plug_perm ctx hok'
    have hbo1 : BlocksOk ((Node.mk a ks es).setEdge i n).blocks := by
      have := blocksOk_perm (hRb _) hbo
      exact ⟨(List.pairwise_append.mp this.1).1, fun b hb => this.2 b (List.mem_append_left _ hb)⟩
    have hsub : ∀ p, InRegions n.blocks p → InRegions ((Node.mk a ks es).setEdge i n).blocks p :=
      fun p ⟨b, hb, hin⟩ => ⟨b, (blocks_setEdge a ks es hi n).mem_iff.mpr (List.mem_append_left _ hb), hin⟩
    have hY := nodeAt_setEdge hi (nodeAt_sub ctx hok' hn1) hbo1 (by simpa [parOf, Node.addr] using hn') ha hs
      fun p hp => (hR p hp).imp_right fun hc hc' => hc (by
        obtain ⟨b, hb, hin⟩ := hc'
        exact ⟨b, (hRb _).mem_iff.mpr (List.mem_append_left _ hb), hin⟩)
    have := nodeAt_plug ctx hok' hn1 hbo hY (by rw [addr_setEdge, addr_setEdge]) hs
      fun p hp => (hR p hp).imp_left (hsub p)
    simpa [plug, Nat.add_assoc, Nat.add_comm 1] using this

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
