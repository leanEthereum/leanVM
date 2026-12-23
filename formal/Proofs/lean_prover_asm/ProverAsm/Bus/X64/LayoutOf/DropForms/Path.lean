module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Free

/-!
# `drop_glue::<[Form]>`: the front's path in the entry's memory

The path's nodes are live nodes of the tree, pairwise apart, at most `2^64` of them (`path_facts`),
each at its place on the path (`path_inj`, `endIdx_step`). A node of the path not freed is a live
block (`TreeAt.free`: freeing it, the tree with it freed), and its `parent` word is the next node's
address, nonzero, or `0` at the root (`parent_word`). With every node of the path freed and no
entry left, the tree is gone (`TreeAt.done`).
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

/-- **The path's facts**: its blocks the tree's live nodes, pairwise apart, each once, at most
`2^64`; its links; `h + 1` nodes. -/
theorem path_facts (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) :
    (∀ x ∈ path n k, x.blk ∈ restBlocks n k) ∧ PwApart ((path n k).map Step.blk) ∧
      ((path n k).map Step.blk).Nodup ∧ (path n k).length ≤ 2 ^ 64 ∧ Chain m0.dmem none (path n k) ∧
      (path n k).length = h + 1 := by
  obtain ⟨-, -, hn, -, hF, -⟩ := hT
  have hsub := pathBlocks_subperm n k
  rw [pathBlocks_eq] at hsub
  have hpw : PwApart ((path n k).map Step.blk) :=
    PwApart.subperm (hsub.trans (rest_tree hn k)) (tree_apart hpre).1
  have hpos : ∀ b ∈ (path n k).map Step.blk, 0 < b.2 := fun b hb => restBlocks_pos n k b (hsub.subset hb)
  obtain ⟨hc, hl, -, -⟩ := path_chain n h k none hF
  refine ⟨fun x hx => hsub.subset (List.mem_map_of_mem hx), hpw, nodup_of_apart hpw hpos, ?_, hc, hl⟩
  simpa using length_le hpw hpos

/-- **The path's nodes are at different addresses.** -/
theorem path_inj (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    {a b : Nat} (ha : a < (path n k).length) (hb : b < (path n k).length)
    (he : (stepAt n k a).addr = (stepAt n k b).addr) : a = b := by
  obtain ⟨hin, hpw, -⟩ := path_facts hpre hT
  have hpos : ∀ x ∈ (path n k).map Step.blk, 0 < x.2 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact restBlocks_pos n k _ (hin y hy)
  refine fst_inj hpw hpos (i := a) (j := b) (by simpa using ha) (by simpa using hb) ?_
  rw [stepAt_eq ha, stepAt_eq hb] at he
  simpa [Step.blk] using he

/-- **A node's place on the path at the drop's end.** -/
theorem endIdx_step (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    (hk : count n ≤ k) {a : Nat} (ha : a < (path n k).length) : endIdx ns i (stepAt n k a).addr = a := by
  have hk' : k = count n := by have := hT.2.2.2.2.2.1; omega
  have hn := hT.2.2.1
  unfold endIdx treeOf
  rw [hn]
  simp only [Option.bind_some, id, Option.getD_some]
  rw [← hk']
  have ha' : a < ((path n k).map Step.addr).length := by simpa using ha
  have he : (stepAt n k a).addr = ((path n k).map Step.addr)[a] := by
    rw [List.getElem_map, stepAt_eq ha]
  rw [he, idxOf_getElem ha' fun b hb he' => ?_]
  simp only [List.getElem_map] at he'
  have := path_inj hpre hT (a := b) (b := a) (by omega) ha
    (by rw [stepAt_eq (by omega), stepAt_eq ha]; exact he')
  omega

/-- **The path's `j`th node is not freed yet**, and freeing it extends the freed nodes. -/
theorem freed_split (hpre : DropFormsPre rt S σ0 fs ns m0) (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    {a : Nat} (ha : a < (path n k).length) :
    (stepAt n k a).blk ∈ restBlocks n k ∧ (stepAt n k a).blk ∉ freedTo n k a ∧
      freedTo n k (a + 1) = freedTo n k a ++ [(stepAt n k a).blk] := by
  obtain ⟨hin, -, hnd, -⟩ := path_facts hpre hT
  have hmem : (stepAt n k a) ∈ path n k := by rw [stepAt_eq ha]; exact List.getElem_mem ha
  refine ⟨hin _ hmem, fun hf => ?_, ?_⟩
  · have hsplit : (path n k).map Step.blk =
        freedTo n k a ++ (stepAt n k a).blk :: ((path n k).drop (a + 1)).map Step.blk := by
      rw [freedTo, stepAt_eq ha, ← List.map_cons, ← List.map_append, ← List.drop_eq_getElem_cons ha,
        List.take_append_drop]
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ hf _ List.mem_cons_self rfl
  · unfold freedTo
    rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem ha, stepAt_eq ha]
    rfl

end

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {fs : List FormRs} {ns : List (Option Node)}
  {m0 : MachineData} {i : Nat} {n : Node} {h k j : Nat} {C : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {d : MachineData}

/-- **A tree's live node `x` freed**: the memory's live blocks are `x` and `L'`, the tree's others
in `L'`; with `L'` live, the tree with `x` freed. -/
theorem TreeAt.free (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) {x : BitVec 64 × Nat}
    (hx : Live (restBlocks n k) C x) :
    ∃ L L', MemL rt σ0 m0 ns L d ∧ L.Perm (x :: L') ∧
      (∀ b, Live (restBlocks n k) C b → b ≠ x → b ∈ L') ∧
      ∀ (g' : Nat → BitVec 64) (d' : MachineData), g' 20 = g 20 → MemL rt σ0 m0 ns L' d' →
        TreeAt rt σ0 m0 fs ns i n h k j (C ++ [x]) g' d' := by
  obtain ⟨hi, hil, hn, hnd, hF, hk, Lt, hp, hL⟩ := hT
  have hxLt : x ∈ Lt := by
    rcases List.mem_append.mp (hp.mem_iff.mpr hx.1) with h | h
    · exact h
    · exact absurd h hx.2
  have hLt := List.perm_cons_erase hxLt
  refine ⟨_, Lt.erase x ++ keysFrom n j ++ treeBlocks (ns.drop (i + 1)), hL, ?_, fun b hb hbx => ?_,
    fun g' d' h20 hM => ⟨by rw [h20]; exact hi, hil, hn, hnd, hF, hk, Lt.erase x, ?_, hM⟩⟩
  · simpa [List.append_assoc] using hLt.append_right (keysFrom n j ++ treeBlocks (ns.drop (i + 1)))
  · rcases List.mem_append.mp (hp.mem_iff.mpr hb.1) with h | h
    · have := hLt.mem_iff.mp h
      rcases List.mem_cons.mp this with h | h
      · exact absurd h hbx
      · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact absurd h hb.2
  · refine List.Perm.trans ?_ hp
    rw [← List.append_assoc]
    exact (List.perm_append_singleton _ _).trans (hLt.append_right C).symm

/-- **Every node of the path freed, no entry left**: the tree is gone. -/
theorem TreeAt.done (hT : TreeAt rt σ0 m0 fs ns i n h k k (pathBlocks n k) g d) (hk : count n ≤ k) :
    MemL rt σ0 m0 ns (treeBlocks (ns.drop (i + 1))) d := by
  obtain ⟨-, -, -, -, hF, hk', Lt, hp, hL⟩ := hT
  have hpe := hp.trans (rest_end n h k none hF hk)
  have hLt : Lt = [] := List.length_eq_zero_iff.mp (by
    have := hpe.length_eq
    rw [List.length_append] at this
    omega)
  have hkc : k = count n := by omega
  rw [hLt, hkc, keysFrom_count] at hL
  simpa using hL

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
