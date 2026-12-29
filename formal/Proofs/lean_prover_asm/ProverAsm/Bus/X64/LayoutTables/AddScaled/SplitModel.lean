module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentRelink
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Occupancy

/-!
# `Form::add_scaled`: a full parent's halves

A full parent `p` takes the split child's halves at its edge `i` as `insP` does, then splits around the key at
`splitIdx i` (`ins_insP`): its left half `splitLeft` at `p`'s address, its right half `splitRight` at the new node `b`.
The code splits `p` first, with the left child `l` at `i` (`hL0`, `hR0`: the keys below and past the middle
`midOld i`, the edges to and past it), then inserts the key going up and `r` into the half `i` is in
(`split_halves`). The halves' entries are `insP`'s (`split_entries`), their blocks `insP`'s and the new node
(`split_blocks`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open ProverAsm.Bus.X64.LayoutTables ProverAsm.Model.Layout.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters (E)

@[expose] public section

/-- `insP`'s left half: its keys below `splitIdx i`, its edges to it. -/
def splitLeft (p : Node) (i : Nat) (l : Node) (kup : KV) (r : Node) : Node :=
  .mk p.addr ((insP p i l kup r).keys.take (splitIdx i)) ((insP p i l kup r).edges.take (splitIdx i + 1))

/-- `insP`'s right half, the new node `b`: its keys and edges past `splitIdx i`. -/
def splitRight (b : BitVec 64) (p : Node) (i : Nat) (l : Node) (kup : KV) (r : Node) : Node :=
  .mk b ((insP p i l kup r).keys.drop (splitIdx i + 1)) ((insP p i l kup r).edges.drop (splitIdx i + 1))

/-- `insP`'s middle key, going up. -/
def splitKey (p : Node) (i : Nat) (l : Node) (kup : KV) (r : Node) : KV :=
  (insP p i l kup r).keys.getD (splitIdx i) kup

/-- The full parent's left part with `l` at `i`: its keys below the middle `midOld i`, its edges to it. -/
def hL0 (p : Node) (i : Nat) (l : Node) : Node :=
  .mk p.addr (p.keys.take (midOld i)) ((p.edges.set i l).take (midOld i + 1))

/-- Its right part, the new node `b`: the keys and edges past the middle. -/
def hR0 (b : BitVec 64) (p : Node) (i : Nat) (l : Node) : Node :=
  .mk b (p.keys.drop (midOld i + 1)) ((p.edges.set i l).drop (midOld i + 1))

/-- **The halves as the code builds them**: the key going up and `r` inserted into the part `i` is in, at `i`
left of the middle, at `i - (midOld i + 1)` past it; the middle key the parent's. -/
theorem split_halves {p : Node} (hk : p.keys.length = 11) (he : p.edges.length = 12) {i : Nat} (hi : i ≤ 11)
    (l : Node) (kup : KV) (r : Node) (b : BitVec 64) :
    (i ≤ 5 → splitLeft p i l kup r = insP (hL0 p i l) i l kup r ∧ splitRight b p i l kup r = hR0 b p i l) ∧
      (¬i ≤ 5 → splitLeft p i l kup r = hL0 p i l ∧
        splitRight b p i l kup r = insP (hR0 b p i l) (i - (midOld i + 1)) l kup r) ∧
      splitKey p i l kup r = p.keys.getD (midOld i) kup := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.keys, Node.edges] at hk he
  match ks, hk, es, he with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _, [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11], _ =>
    interval_cases i
    all_goals refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, ?_⟩
    all_goals first
      | exact absurd h (by decide)
      | rfl

/-- **A full parent's split is `insP`'s halves**, its entries the parent's with the child's replaced by the split
child's halves'. -/
theorem split_entries {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hi : i < p.edges.length)
    (hk : p.keys.length = 11) (l : Node) (kup : KV) (r : Node) (b : BitVec 64) :
    (splitLeft p i l kup r).entries ++ (splitKey p i l kup r).2 :: (splitRight b p i l kup r).entries =
      Node.weave ((p.edges.map Node.entries).set i (l.entries ++ kup.2 :: r.entries)) (p.keys.map (·.2)) := by
  obtain ⟨a, ks, es⟩ := p
  replace hk : ks.length = 11 := hk
  have h1 := ins_node_entries a ks es i hel hi l kup r b
  have h0 := ins_insP (.mk a ks es) i l kup r b
  simp only [Node.keys, hk, lt_irrefl, ite_false] at h0
  change ins (Node.mk a ks (es.set i l)) i kup (some r) b = _ at h0
  rw [h0] at h1
  exact h1

/-- A node's 640 bytes: an internal node's. -/
theorem size_ne {es : List Node} (h : es ≠ []) : Node.size es = 640 := by
  simp only [Node.size, h, ite_false]

/-- **The halves' blocks and the middle key's**: `insP`'s and the new node's 640 bytes. -/
theorem split_blocks {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hi : i < p.edges.length)
    (hk : p.keys.length = 11) (l : Node) (kup : KV) (r : Node) (b : BitVec 64) :
    ((splitLeft p i l kup r).blocks ++ (splitKey p i l kup r).1.block 8 ++ (splitRight b p i l kup r).blocks).Perm
      ((insP p i l kup r).blocks ++ [(b, 640)]) := by
  obtain ⟨hE, hK⟩ := insP_len hel hi l kup r
  rw [hk] at hK
  have hs := splitIdx_lt i
  have hPa : (insP p i l kup r).addr = p.addr := rfl
  unfold splitLeft splitRight splitKey
  rw [← hPa]
  generalize insP p i l kup r = P at hE hK ⊢
  obtain ⟨a, K, Es⟩ := P
  simp only [Node.keys, Node.edges, Node.addr] at hE hK ⊢
  have hsK : splitIdx i < K.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsK, Option.getD_some]
  have eK : K.flatMap (fun k : Buf × List Nat × E => k.1.block 8) =
      (K.take (splitIdx i)).flatMap (fun k : Buf × List Nat × E => k.1.block 8) ++ K[splitIdx i].1.block 8 ++
      (K.drop (splitIdx i + 1)).flatMap (fun k : Buf × List Nat × E => k.1.block 8) := by
    have e : K = K.take (splitIdx i) ++ K[splitIdx i] :: K.drop (splitIdx i + 1) := by
      rw [← List.drop_eq_getElem_cons hsK, List.take_append_drop]
    conv_lhs => rw [e, List.flatMap_append, List.flatMap_cons]
    simp only [List.append_assoc]
  have eE : (Es.map Node.blocks).flatten = ((Es.take (splitIdx i + 1)).map Node.blocks).flatten ++
      ((Es.drop (splitIdx i + 1)).map Node.blocks).flatten := by
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hne : Es ≠ [] := fun h => by rw [h] at hE; simp at hE
  have hne1 : Es.take (splitIdx i + 1) ≠ [] := fun h => by
    have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
  have hne2 : Es.drop (splitIdx i + 1) ≠ [] := fun h => by
    have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
  simp only [Clone.blocks_mk, size_ne hne, size_ne hne1, size_ne hne2, eK, eE]
  exact List.perm_iff_count.mpr fun x => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega

theorem splitIdx_ge (i : Nat) : 5 ≤ splitIdx i := by unfold splitIdx; split <;> omega

/-- **A full parent's left half is full.** -/
theorem full_splitLeft {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hi : i < p.edges.length)
    (hk : p.keys.length = 11)
    {o l r : Node} (kup : KV) (hes : ∀ c ∈ p.edges.set i o, c.Full) (hl : l.Full) (hr : r.Full) :
    (splitLeft p i l kup r).Full := by
  have he := insP_edges_full hi kup hes hl hr
  have hs := splitIdx_ge i
  have hs7 := splitIdx_lt i
  have hik : i ≤ p.keys.length := by omega
  refine Node.full_mk.mpr ⟨?_, fun c hc => he c (List.mem_of_mem_take hc)⟩
  rw [List.length_take, show (insP p i l kup r).keys = p.keys.insertIdx i kup from rfl,
    List.length_insertIdx_of_le_length hik]
  omega

/-- **A full parent's right half is full.** -/
theorem full_splitRight (b : BitVec 64) {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1)
    (hi : i < p.edges.length) (hk : p.keys.length = 11)
    {o l r : Node} (kup : KV) (hes : ∀ c ∈ p.edges.set i o, c.Full) (hl : l.Full) (hr : r.Full) :
    (splitRight b p i l kup r).Full := by
  have he := insP_edges_full hi kup hes hl hr
  have hs7 := splitIdx_lt i
  have hik : i ≤ p.keys.length := by omega
  refine Node.full_mk.mpr ⟨?_, fun c hc => he c (List.mem_of_mem_drop hc)⟩
  rw [List.length_drop, show (insP p i l kup r).keys = p.keys.insertIdx i kup from rfl,
    List.length_insertIdx_of_le_length hik]
  omega


section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {tf : Option Node}

/-- **`WorldM` over a permutation of its blocks.** -/
theorem worldM_perm {σ : RtState} {bl bl' : List (BitVec 64 × Nat)} {d : MachineData}
    (h : WorldM rt σ0 m0 tf σ bl d) (hp : bl.Perm bl') : WorldM rt σ0 m0 tf σ bl' d := by
  obtain ⟨hrt, hdf, ⟨rest, h1, h2⟩, hnew, hpw⟩ := h
  exact ⟨hrt, hdf, ⟨rest, h1, h2.trans (hp.append_right rest)⟩, fun b hb => hnew b (hp.mem_iff.mpr hb),
    (hp.pairwise_iff fun h => apart_symm h).mp hpw⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
