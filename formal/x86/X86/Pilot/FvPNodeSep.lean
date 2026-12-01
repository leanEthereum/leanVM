module

public import X86.Pilot.FvPNodeImg

/-!
# `leanvm_fv_prove`: the node's ranges

`Sep`'s relation (`SR`) on the ranges the node reads and writes: a block of `hpL` (a vector's block, `hp_vec`) not
wrapping, apart from the registry and data memory where nonempty (`blk_nw`, `blk_own`), apart from every range of
data memory at the entry (`sr_fh`); the elements of a vector inside its block (`el_sub`, `SR.sub`); the pairs of
`hpL` (`hp_split`). The frame's ranges as numbers (`fa_nat`, `frm`, `frg`).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPCuts
open X86.Pilot.FvPOwn

@[expose] public section

/-- Two ranges apart where both are nonempty (`Sep`'s relation). -/
def SR (a b : BitVec 64 × Nat) : Prop := a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

theorem SR.symm {a b : BitVec 64 × Nat} (h : SR a b) : SR b a := fun hb ha => (h ha hb).symm

/-- A part at a range's start. -/
theorem SR.sub {a a' b : BitVec 64 × Nat} (h : SR a b) (hs : a'.2 ≠ 0 → a'.1 = a.1 ∧ a'.2 ≤ a.2) : SR a' b :=
  fun ha hb => by
    obtain ⟨h1, h2⟩ := hs ha
    rw [h1]
    exact (h (by omega) hb).mono h2 (Nat.le_refl _)

/-- The pairs of a separated list of the shape `[T, C] ++ CB ++ [X, S]`. -/
theorem hp_split {T C X S : BitVec 64 × Nat} {CB : List (BitVec 64 × Nat)}
    (h : ADCallees.Sep ([T, C] ++ CB ++ [X, S])) :
    SR T C ∧ (∀ b ∈ CB, SR T b ∧ SR C b ∧ SR b X ∧ SR b S) ∧ SR T X ∧ SR T S ∧ SR C X ∧ SR C S ∧ ADCallees.Sep CB ∧
      SR X S := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp h
  obtain ⟨h4, h5, h6⟩ := List.pairwise_append.mp h1
  have m1 : ∀ {a}, a ∈ [T, C] ++ CB ↔ a = T ∨ a = C ∨ a ∈ CB := by simp
  have hX : X ∈ [X, S] := by simp
  have hS : S ∈ [X, S] := by simp
  refine ⟨List.rel_of_pairwise_cons h4 (by simp), fun b hb => ⟨h6 T (by simp) b hb, h6 C (by simp) b hb,
    h3 b (m1.mpr (.inr (.inr hb))) X hX, h3 b (m1.mpr (.inr (.inr hb))) S hS⟩, h3 T (m1.mpr (.inl rfl)) X hX,
    h3 T (m1.mpr (.inl rfl)) S hS, h3 C (m1.mpr (.inr (.inl rfl))) X hX, h3 C (m1.mpr (.inr (.inl rfl))) S hS, h5,
    List.rel_of_pairwise_cons h2 (by simp)⟩

section
variable [AllocModel]

theorem blk_nw {d : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) : NoWrap (blkR d v e).1 (blkR d v e).2 := by
  unfold blkR blkAt
  dsimp only
  split
  · unfold NoWrap; have := (ptrAt d v).isLt; omega
  · exact (h.own ‹_›).2.2.2.1

omit [AllocModel] in
theorem blk_cap {d : DataMem} {v : BitVec 64} {e : Nat} (h0 : (blkR d v e).2 ≠ 0) : capAt d v ≠ 0 := fun hc =>
  h0 (by simp [blkR, blkAt, hc])

theorem blk_own {d : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (h0 : (blkR d v e).2 ≠ 0) :
    Mapped d (blkR d v e).1 (blkR d v e).2 ∧ Apart (blkR d v e).1 (blkR d v e).2 base size := by
  have hc := blk_cap h0
  obtain ⟨-, -, hm, -, hg, -⟩ := h.own hc
  simp only [blkR, blkAt, hc, ↓reduceIte]
  exact ⟨hm, hg⟩

/-- **The elements inside the block.** -/
theorem el_sub {d : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) :
    (ptrAt d v, e * lenAt d v).2 ≠ 0 → (ptrAt d v, e * lenAt d v).1 = (blkR d v e).1 ∧
      (ptrAt d v, e * lenAt d v).2 ≤ (blkR d v e).2 := fun h0 => by
  have hle := h.le
  have hc : capAt d v ≠ 0 := fun hc => h0 (by
    show e * lenAt d v = 0
    rw [hc] at hle; rw [Nat.le_zero.mp hle, Nat.mul_zero])
  refine ⟨by simp only [blkR], ?_⟩
  simp only [blkR, blkAt, hc, ↓reduceIte]
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hle

omit [AllocModel] in
/-- A fresh range is apart from data memory at the entry. -/
theorem sr_fh {m : MachineData} {a b : BitVec 64 × Nat} (hf : Fr m a.1 a.2) (hn : NoWrap a.1 a.2)
    (hm : Mapped m.dmem b.1 b.2) : SR a b := fun ha hb =>
  ByteVecKit.fresh_apart hf hn hm (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

end

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- A frame address as a number. -/
theorem fa_nat (hpre : Pre K Kn M m) {o : Nat} (ho : o < 19664) : (fa m o).toNat = (rspOf m).toNat - 19656 + o := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  unfold fa
  rw [toNat_add_ofNat _ _ (by omega), n5]

/-- A frame range: data memory, not wrapping. -/
theorem frm (hpre : Pre K Kn M m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 19664) (hn : 0 < n) :
    Mapped d (fa m o) n ∧ NoWrap (fa m o) n := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hf := fa_nat hpre (o := o) (by omega)
  exact part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [hf, n4]; omega) (by rw [hf, n4]; omega)

/-- A frame range apart from the registry. -/
theorem frg (hpre : Pre K Kn M m) {o n : Nat} (h : o + n ≤ 19664) (hn : 0 < n) : Apart (fa m o) n base size := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hf := fa_nat hpre (o := o) (by omega)
  unfold Apart
  rw [hf]
  omega

end

end

end X86.Pilot.FvPNode
