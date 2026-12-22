module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Form

/-!
# `drop_glue::<[Form]>`: a form's tree at its drop's start

The memory with the live blocks `L` holds for any reordering of `L` (`memL_perm`). At a form's root
(`tree_start`): the tree whole, its front before its first entry, its keys all live. The path's
first node is the front edge's leaf (`step0_addr`); a root at height `0` is that leaf.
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
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {fs : List FormRs}
  {ns : List (Option Node)}

/-- **The memory, its live blocks reordered.** -/
theorem memL_perm {L L' : List (BitVec 64 × Nat)} (hp : L.Perm L') {d : MachineData}
    (h : MemL rt σ0 m0 ns L d) : MemL rt σ0 m0 ns L' d := by
  obtain ⟨F, hdf, hLF, ⟨σ, σr, hrt, h0, h1⟩, hkeep⟩ := h
  exact ⟨F, hdf, (hp.append_right F).symm.trans hLF, ⟨σ, σr, hrt, h0, h1.trans (hp.append_right σr)⟩,
    fun b hb => hkeep b (hp.mem_iff.mpr hb)⟩

/-- **A form's tree at its drop's start**: the tree whole, the front before its first entry. -/
theorem tree_start {i : Nat} {n : Node} {h : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hi : (g 20).toNat = i) (hil : i < fs.length) (hn : ns[i]? = some (some n))
    (hnd : NodeAt m0.dmem h none n) (hM : MemL rt σ0 m0 ns (treeBlocks (ns.drop i)) d) :
    TreeAt rt σ0 m0 fs ns i n h 0 0 [] g d := by
  refine ⟨hi, hil, hn, hnd, (frontAt_zero n h none).mpr (shapeAt_of_nodeAt n h none hnd),
    Nat.zero_le _, restBlocks n 0, by simp, memL_perm ?_ hM⟩
  rw [drop_tree hn]
  exact ((blocks_start n).append_right _).trans (by simp)

/-- A live block is a tree block. -/
theorem memL_tree {L : List (BitVec 64 × Nat)} {d : MachineData} (h : MemL rt σ0 m0 ns L d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) : b ∈ treeBlocks ns := by
  obtain ⟨F, -, hp, -⟩ := h
  exact hp.mem_iff.mp (List.mem_append_left _ hb)

/-- **A tree across a step** that keeps the form's index and moves the memory. -/
theorem TreeAt.step {i : Nat} {n : Node} {h k j : Nat} {C : List (BitVec 64 × Nat)}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d)
    (h20 : g' 20 = g 20) (hM : ∀ L, MemL rt σ0 m0 ns L d → MemL rt σ0 m0 ns L d') :
    TreeAt rt σ0 m0 fs ns i n h k j C g' d' := by
  obtain ⟨hi, hil, hn, hnd, hF, hk, Lt, hp, hL⟩ := hT
  exact ⟨by rw [h20]; exact hi, hil, hn, hnd, hF, hk, Lt, hp, hM _ hL⟩

/-- **A tree's live node not freed** is a live block. -/
theorem TreeAt.live {i : Nat} {n : Node} {h k j : Nat} {C : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (hT : TreeAt rt σ0 m0 fs ns i n h k j C g d) :
    ∃ L, MemL rt σ0 m0 ns L d ∧ ∀ b, Live (restBlocks n k) C b → b ∈ L := by
  obtain ⟨-, -, -, -, -, -, Lt, hp, hL⟩ := hT
  refine ⟨_, hL, fun b ⟨hb, hbC⟩ => ?_⟩
  have := hp.mem_iff.mpr hb
  rcases List.mem_append.mp this with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact absurd h hbC

end

/-- The path's first node is the front edge's leaf. -/
theorem step0_addr {d : DataMem} {n : Node} {h k : Nat} (hF : FrontAt d h none n k) :
    (stepAt n k 0).addr = (frontEdge n k).1 ∧ 0 < (path n k).length := by
  obtain ⟨-, hl, hh, -⟩ := path_chain n h k none hF
  unfold stepAt
  cases hp : path n k with
  | nil => rw [hp] at hh; cases hh
  | cons x t =>
    rw [hp] at hh
    simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
    simp [hh.1]

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
