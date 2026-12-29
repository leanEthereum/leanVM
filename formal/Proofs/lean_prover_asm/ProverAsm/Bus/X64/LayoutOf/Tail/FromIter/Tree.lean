module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Tree
import ProverAsm.Heavy

/-!
# A form's tree, read in key order

`BTreeMap`'s iterator reads the tree of a form and changes nothing. A place in the tree is the node, its height, an
index, and the entries `rem` that remain from there:

- `Ctx`: a node in its tree; `rem` are the entries after the whole node;
- `Cl`: before the entry `i` of a node, its child `i` done. `ClN.view`: the entry `i` is there (`Kv`), or the node is
  done and the place is the one in its parent;
- `Dn`: before a whole subtree. `Dn.view`: it is a leaf, or the place is before its first child.

All loads are of the tree's blocks `T`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutTables (Buf Node NodeAt FormAt UsizesAt VecHdrAt)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk off_off)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (entries_mk)
open ProverAsm.Model.Layout.Verifier (FormRs)

@[expose] public section

/-- An entry: a monomial and its coefficient. -/
abbrev Ent := List Nat × E

/-- The blocks of the trees: none at `0`, none past the end of memory. -/
def Blks (T : List Blk) : Prop := ∀ b ∈ T, b.1 ≠ 0 ∧ b.1.toNat + b.2 < 2 ^ 64

/-- The `n` bytes from `a` are in the blocks. -/
def InT (T : List Blk) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ ∀ x, InRange a n x → InRegions T x

/-- The entries from the keys `ks` on, each followed by a child's. -/
def tl : List (Buf × Ent) → List Node → List Ent
  | [], _ => []
  | k :: ks, [] => k.2 :: tl ks []
  | k :: ks, c :: cs => k.2 :: (c.entries ++ tl ks cs)

/-- The parent's words of the node at `a`. -/
def ParAt (D : DataMem) (a : BitVec 64) : Option (BitVec 64 × Nat) → Prop
  | none => UsizeAt D a 0
  | some (p, j) => UsizeAt D a p.toNat ∧ WordAt D (off a 536) 2 j

/-- **A node in its tree**: its depth, its height, its parent, and the entries after it. -/
inductive Ctx (D : DataMem) (T : List Blk) : Nat → Node → Nat → Option (BitVec 64 × Nat) → List Ent → Prop
  | root {n : Node} {h : Nat} (hh : h < 2 ^ 64) (hn : NodeAt D h none n) (hb : ∀ b ∈ n.blocks, b ∈ T) :
      Ctx D T 0 n h none []
  | child {k : Nat} {n : Node} {a : BitVec 64} {keys : List (Buf × Ent)} {edges : List Node} {h : Nat}
      {par : Option (BitVec 64 × Nat)} {r : List Ent} (j : Nat) (hj : j < edges.length) (hn : n = edges[j])
      (hp : Ctx D T k (.mk a keys edges) (h + 1) par r) :
      Ctx D T (k + 1) n h (some (a, j)) (tl (keys.drop j) (edges.drop (j + 1)) ++ r)

/-- **Before the entry `i`** of the node at `a`, its child `i` done; `k` is the node's depth. -/
def ClN (D : DataMem) (T : List Blk) (k : Nat) (a : BitVec 64) (h i : Nat) (rem : List Ent) : Prop :=
  ∃ keys edges par r, Ctx D T k (.mk a keys edges) h par r ∧ i ≤ keys.length ∧
    rem = tl (keys.drop i) (edges.drop (i + 1)) ++ r

/-- It, at some depth. -/
def Cl (D : DataMem) (T : List Blk) (a : BitVec 64) (h i : Nat) (rem : List Ent) : Prop := ∃ k, ClN D T k a h i rem

/-- **Before the whole subtree** at `a`. -/
def Dn (D : DataMem) (T : List Blk) (a : BitVec 64) (h : Nat) (rem : List Ent) : Prop :=
  ∃ k n par r, Ctx D T k n h par r ∧ n.addr = a ∧ rem = n.entries ++ r

/-- The words of the entry `t` at the index `i` of the node at `a`: the key's buffer and length, the key, and the
coefficient. -/
def EntAt (D : DataMem) (T : List Blk) (a : BitVec 64) (i : Nat) (t : Ent) : Prop :=
  ∃ q : BitVec 64, UsizeAt D (off a (24 * i + 16)) q.toNat ∧ UsizeAt D (off a (24 * i + 24)) t.1.length ∧
    (∀ j (h : j < t.1.length), UsizeAt D (off q (8 * j)) t.1[j]) ∧ (0 < t.1.length → InT T q (8 * t.1.length)) ∧
    UsizeAt D (off a (24 * i + 272)) t.2.c0.lane.toNat ∧ UsizeAt D (off a (24 * i + 280)) t.2.c1.lane.toNat ∧
    UsizeAt D (off a (24 * i + 288)) t.2.c2.lane.toNat

/-- **At the entry `i`** of the node at `a`: the entry, and the place after it. -/
def Kv (D : DataMem) (T : List Blk) (a : BitVec 64) (h i : Nat) (rem : List Ent) : Prop :=
  ∃ t rem', rem = t :: rem' ∧ i < 11 ∧ InT T a 544 ∧ EntAt D T a i t ∧
    ((h = 0 ∧ Cl D T a 0 (i + 1) rem') ∨ ∃ h' c, h = h' + 1 ∧ InT T (off a (8 * i + 552)) 8 ∧
      UsizeAt D (off a (8 * i + 552)) c.toNat ∧ Dn D T c h' rem')

end

public section

variable {D : DataMem} {T : List Blk} {a : BitVec 64} {h i k : Nat} {rem : List Ent} {n : Node}
  {par : Option (BitVec 64 × Nat)} {r : List Ent}

/-- A part of a block. -/
theorem inT_of (hT : Blks T) {b : Blk} (hb : b ∈ T) {o m : Nat} (ho : o + m ≤ b.2) : InT T (off b.1 o) m := by
  obtain ⟨-, h2⟩ := hT b hb
  have he : (off b.1 o).toNat = b.1.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, fun x hx ↦ ⟨b, hb, ?_⟩⟩
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at hx
  exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)

theorem InT.part {m m' o : Nat} (h : InT T a m) (ho : o + m' ≤ m) (h0 : 0 < m') : InT T (off a o) m' := by
  obtain ⟨h1, h2⟩ := h
  have he : (off a o).toNat = a.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, fun x hx ↦ h2 x ?_⟩
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at hx
  exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)

/-- The three words of a coefficient. -/
theorem words_E {x : E} (h : BytesAt D a x.toBytes) : UsizeAt D a x.c0.lane.toNat ∧
    UsizeAt D (off a 8) x.c1.lane.toNat ∧ UsizeAt D (off a 16) x.c2.lane.toNat := by
  have hl : ∀ w : UInt64, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun w ↦ by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have key : ∀ (w : UInt64) (o : Nat) (pre post : List UInt8), pre.length = o →
      BytesAt D a (pre ++ (LeanVM.Protocol.KeccakHash.wordBytes w ++ post)) → UsizeAt D (off a o) w.toNat :=
    fun w o pre post ho hb ↦ by
      unfold UsizeAt
      rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]
      refine ⟨w.toBitVec.isLt, fun i hi ↦ ?_⟩
      have hi' := (hl w) ▸ hi
      have := hb (o + i) (by simp only [List.length_append, hl]; omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this, List.getElem_append_right (by omega),
        List.getElem_append_left (by omega)]
      simp only [ho, Nat.add_sub_cancel_left]
  have hb : BytesAt D a (LeanVM.Protocol.KeccakHash.wordBytes x.c0.lane ++
      LeanVM.Protocol.KeccakHash.wordBytes x.c1.lane ++ LeanVM.Protocol.KeccakHash.wordBytes x.c2.lane) := h
  refine ⟨?_, key _ 8 _ (LeanVM.Protocol.KeccakHash.wordBytes x.c2.lane) (hl _) (by rw [← List.append_assoc]; exact hb),
    key _ 16 (LeanVM.Protocol.KeccakHash.wordBytes x.c0.lane ++ LeanVM.Protocol.KeccakHash.wordBytes x.c1.lane) []
      (by rw [List.length_append, hl, hl]) (by rw [List.append_nil]; exact hb)⟩
  have := key x.c0.lane 0 [] _ rfl (by rw [List.nil_append, ← List.append_assoc]; exact hb)
  rwa [show off a 0 = a from BitVec.add_zero a] at this

/-- The entries of a node. -/
theorem weave_tl : ∀ (ks : List (Buf × Ent)) (cs : List Node) (c : Node), cs.length = ks.length →
    Node.weave ((c :: cs).map Node.entries) (ks.map (·.2)) = c.entries ++ tl ks cs
  | [], [], c, _ => by simp [Node.weave, tl]
  | k :: ks, c' :: cs, c, h => by
    have := weave_tl ks cs c' (Nat.succ.inj h)
    simp only [List.map_cons] at this ⊢
    rw [Node.weave, this, tl]

theorem tl_nil : ∀ ks : List (Buf × Ent), tl ks [] = ks.map (·.2)
  | [] => rfl
  | k :: ks => by rw [tl, tl_nil ks, List.map_cons]

theorem entries_leaf {keys : List (Buf × Ent)} : (Node.mk a keys []).entries = tl keys [] := by
  rw [entries_mk, tl_nil, List.map_nil, Node.weave]

theorem entries_node {keys : List (Buf × Ent)} {c : Node} {cs : List Node} (h : cs.length = keys.length) :
    (Node.mk a keys (c :: cs)).entries = c.entries ++ tl keys cs := by
  rw [entries_mk, weave_tl _ _ _ h]

/-- The parts of a node in memory. -/
theorem node_parts {keys : List (Buf × Ent)} {edges : List Node} (h1 : NodeAt D h par (.mk a keys edges)) :
    keys.length ≤ 11 ∧ WordAt D (off a 538) 2 keys.length ∧
    ParAt D a par ∧
    (∀ i (hi : i < keys.length), UsizesAt D (off a (8 + 24 * i)) keys[i].1 keys[i].2.1 ∧
      ProverAsm.Statement.Bus.EsAt D (off a (272 + 24 * i)) [keys[i].2.2]) ∧
    (h = 0 → edges = []) ∧
    (0 < h → edges.length = keys.length + 1 ∧ ∀ j (hj : j < edges.length),
      UsizeAt D (off a (544 + 8 * j)) edges[j].addr.toNat ∧ NodeAt D (h - 1) (some (a, j)) edges[j]) := by
  rw [NodeAt.eq_def] at h1
  obtain ⟨h2, h3, h4, h5⟩ := h1
  refine ⟨h2, h3, ?_, h5⟩
  cases par with
  | none => exact h4
  | some q => exact h4

theorem node_blocks {keys : List (Buf × Ent)} {edges : List Node} :
    (Node.mk a keys edges).blocks =
      (a, Node.size edges) :: (keys.flatMap (·.1.block 8) ++ edges.flatMap Node.blocks) := by
  rw [Node.blocks, List.flatMap_def (f := Node.blocks)]
  simp

/-- A node of a tree is in memory, in the tree's blocks. -/
theorem Ctx.at (hc : Ctx D T k n h par r) : NodeAt D h par n ∧ ∀ b ∈ n.blocks, b ∈ T := by
  induction hc with
  | root _ hn hb => exact ⟨hn, hb⟩
  | child j hj hn hp ih =>
    subst hn
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨-, -, -, -, -, h3⟩ := node_parts h1
    refine ⟨((h3 (Nat.succ_pos _)).2 j hj).2, fun b hb ↦ h2 b ?_⟩
    rw [node_blocks]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, hb⟩))

/-- No height and depth together reach `2^64`. -/
theorem Ctx.lt (hc : Ctx D T k n h par r) : h + k < 2 ^ 64 := by
  induction hc with
  | root hh _ _ => exact hh
  | child j hj hn hp ih => omega

/-- The node's bytes. -/
theorem Ctx.inT (hT : Blks T) {keys : List (Buf × Ent)} {edges : List Node}
    (hc : Ctx D T k (.mk a keys edges) h par r) : InT T a 544 ∧ (0 < h → InT T a 640) := by
  obtain ⟨h1, h2⟩ := hc.at
  have hb : (a, Node.size edges) ∈ T := h2 _ (by rw [node_blocks]; exact List.mem_cons_self)
  have e : off a 0 = a := BitVec.add_zero a
  refine ⟨e ▸ inT_of hT hb (by unfold Node.size; split <;> omega), fun h0 ↦ e ▸ inT_of hT hb ?_⟩
  obtain ⟨-, -, -, -, -, h3⟩ := node_parts h1
  have hne : edges ≠ [] := fun he ↦ by
    have := (h3 h0).1
    rw [he] at this
    exact absurd this.symm (Nat.succ_ne_zero _)
  unfold Node.size
  rw [ite_eq_right hne]

/-- **The entry at a key.** -/
theorem Ctx.ent (hT : Blks T) {keys : List (Buf × Ent)} {edges : List Node}
    (hc : Ctx D T k (.mk a keys edges) h par r) (hi : i < keys.length) : EntAt D T a i keys[i].2 := by
  obtain ⟨h1, h2⟩ := hc.at
  obtain ⟨-, -, -, h3, -, -⟩ := node_parts h1
  obtain ⟨⟨⟨-, u2, u3, u4, u5, -, -⟩, u6⟩, -, v⟩ := h3 i hi
  rw [off_off, show 8 + 24 * i + 8 = 24 * i + 16 by omega] at u2
  rw [off_off, show 8 + 24 * i + 16 = 24 * i + 24 by omega] at u3
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at v
  obtain ⟨v1, v2, v3⟩ := words_E v
  rw [off_off] at v2 v3
  rw [show 272 + 24 * i = 24 * i + 272 by omega] at v1
  rw [show 272 + 24 * i + 8 = 24 * i + 280 by omega] at v2
  rw [show 272 + 24 * i + 16 = 24 * i + 288 by omega] at v3
  refine ⟨keys[i].1.ptr, u2, u3, u6, fun h0 ↦ ?_, v1, v2, v3⟩
  have hb : (keys[i].1.ptr, 8 * keys[i].1.cap) ∈ T := h2 _ (by
    rw [node_blocks]
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩))
    unfold Buf.block
    rw [ite_eq_right (by omega)]
    exact List.mem_singleton_self _)
  have e : off keys[i].1.ptr 0 = keys[i].1.ptr := BitVec.add_zero _
  exact e ▸ inT_of hT hb (by omega)

/-- **The place in a node**: the entry `i` is there, or the node is done. -/
theorem ClN.view (hT : Blks T) (hc : ClN D T k a h i rem) (hr : rem ≠ []) : ∃ l, l ≤ 11 ∧ WordAt D (off a 538) 2 l ∧
    InT T a 544 ∧ ((l ≤ i ∧ ∃ p j, p ≠ 0 ∧ j ≤ 11 ∧ UsizeAt D a (BitVec.toNat p) ∧ WordAt D (off a 536) 2 j ∧
      ∃ k', k = k' + 1 ∧ ClN D T k' p (h + 1) j rem) ∨ (i < l ∧ Kv D T a h i rem)) := by
  obtain ⟨keys, edges, par, r, hx, hi, rfl⟩ := hc
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := node_parts hx.at.1
  refine ⟨keys.length, h1, h2, (hx.inT hT).1, ?_⟩
  rcases Nat.lt_or_ge i keys.length with hlt | hge
  · refine .inr ⟨hlt, ?_⟩
    rw [List.drop_eq_getElem_cons hlt]
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · obtain rfl := h5 rfl
      refine ⟨keys[i].2, tl (keys.drop (i + 1)) [] ++ r, by rw [List.drop_nil, tl, List.cons_append], by omega,
        (hx.inT hT).1, hx.ent hT hlt, .inl ⟨rfl, k, keys, [], par, r, hx, hlt, by rw [List.drop_nil]⟩⟩
    · obtain ⟨hl, hj⟩ := h6 h0
      have hi1 : i + 1 < edges.length := by omega
      obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h0)
      refine ⟨keys[i].2, edges[i + 1].entries ++ (tl (keys.drop (i + 1)) (edges.drop (i + 1 + 1)) ++ r), by
        rw [List.drop_eq_getElem_cons hi1, tl, List.cons_append, List.append_assoc], by omega, (hx.inT hT).1,
        hx.ent hT hlt, .inr ⟨h', edges[i + 1].addr, rfl, ?_, ?_, k + 1, edges[i + 1], _, _, .child (i + 1) hi1 rfl hx,
          rfl, rfl⟩⟩
      · exact ((hx.inT hT).2 h0).part (by omega) (by omega)
      · have := (hj (i + 1) hi1).1
        rwa [show 544 + 8 * (i + 1) = 8 * i + 552 by omega] at this
  · refine .inl ⟨hge, ?_⟩
    rw [List.drop_eq_nil_of_le hge, tl, List.nil_append] at hr ⊢
    cases hx with
    | root => exact absurd rfl hr
    | @child k' _ p ks es _ par' r' j hj hn hp =>
      obtain ⟨g1, -, -, -, -, g6⟩ := node_parts hp.at.1
      have hl := (g6 (Nat.succ_pos _)).1
      have hb : (p, Node.size es) ∈ T := hp.at.2 _ (by rw [node_blocks]; exact List.mem_cons_self)
      exact ⟨p, j, (hT _ hb).1, by omega, h3.1, h3.2, k', rfl, ks, es, par', r', hp, by omega, rfl⟩

/-- **A node that is done**: the place is at the entry `j` of its parent `p`. -/
@[expose] def Up (D : DataMem) (T : List Blk) (k : Nat) (a : BitVec 64) (h : Nat) (rem : List Ent) : Prop :=
  ∃ p : BitVec 64, ∃ j, p ≠ 0 ∧ j ≤ 11 ∧ UsizeAt D a p.toNat ∧ WordAt D (off a 536) 2 j ∧ InT T a 544 ∧ h + 1 < 2 ^ 64 ∧
    ∃ k', k = k' + 1 ∧ ClN D T k' p (h + 1) j rem

/-- `ClN.view` with `Up`. -/
theorem ClN.up (hT : Blks T) (hc : ClN D T k a h i rem) (hr : rem ≠ []) : ∃ l, l ≤ 11 ∧ WordAt D (off a 538) 2 l ∧
    InT T a 544 ∧ ((l ≤ i ∧ Up D T k a h rem) ∨ (i < l ∧ Kv D T a h i rem)) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hc.view hT hr
  refine ⟨l, h1, h2, h3, h4.imp_left fun ⟨g1, p, j, g2, g3, g4, g5, k', g6, g7⟩ ↦
    ⟨g1, p, j, g2, g3, g4, g5, h3, ?_, k', g6, g7⟩⟩
  obtain ⟨_, _, _, _, hx, -⟩ := g7
  have := hx.lt
  omega

theorem ClN.base (hT : Blks T) (hc : ClN D T k a h i rem) : a ≠ 0 ∧ InT T a 544 ∧ i ≤ 11 := by
  obtain ⟨keys, edges, par, r, hx, hi, -⟩ := hc
  refine ⟨(hT _ (hx.at.2 _ (by rw [node_blocks]; exact List.mem_cons_self))).1, (hx.inT hT).1, ?_⟩
  have := (node_parts hx.at.1).1
  omega

/-- **A leaf** before its entries. -/
theorem Dn.leaf (hd : Dn D T a 0 rem) : Cl D T a 0 0 rem := by
  obtain ⟨k, ⟨b, keys, edges⟩, par, r, hx, rfl, rfl⟩ := hd
  obtain ⟨-, -, -, -, h5, -⟩ := node_parts hx.at.1
  obtain rfl := h5 rfl
  exact ⟨k, keys, [], par, r, hx, Nat.zero_le _, by rw [entries_leaf, List.drop_zero, List.drop_nil]⟩

/-- **A node above the leaves**: its first child. -/
theorem Dn.down (hT : Blks T) (hd : Dn D T a (h + 1) rem) : InT T a 640 ∧ ∃ c : BitVec 64,
    UsizeAt D (off a 544) c.toNat ∧ Dn D T c h rem := by
  obtain ⟨k, ⟨b, keys, edges⟩, par, r, hx, rfl, rfl⟩ := hd
  obtain ⟨-, -, -, -, -, h6⟩ := node_parts hx.at.1
  obtain ⟨hl, hj⟩ := h6 (Nat.succ_pos _)
  refine ⟨(hx.inT hT).2 (Nat.succ_pos _), ?_⟩
  match edges, hl with
  | e :: es, hl =>
    have h0 := (hj 0 (Nat.succ_pos _)).1
    refine ⟨e.addr, h0, k + 1, e, _, _, .child 0 (by simp) rfl hx, rfl, ?_⟩
    rw [entries_node (Nat.succ.inj hl), List.append_assoc]
    rfl

/-- **A form's root.** -/
theorem dn_root {f : FormRs} (hf : FormAt D a f (some n)) (hb : ∀ b ∈ n.blocks, b ∈ T) : ∃ h,
    UsizeAt D a n.addr.toNat ∧ UsizeAt D (off a 8) h ∧ UsizeAt D (off a 16) f.terms.length ∧
      Dn D T n.addr h f.terms := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := hf
  exact ⟨h, h1, h2, h3, 0, n, none, [], .root h2.1 h4 hb, rfl, by rw [List.append_nil, h5]⟩

end

#guard_axioms ClN.view
#guard_axioms Dn.leaf
#guard_axioms Dn.down
#guard_axioms dn_root

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
