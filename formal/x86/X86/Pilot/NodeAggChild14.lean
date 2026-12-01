module

public import X86.Pilot.NodeAggChild13

/-!
# `Node::__aggregate_with`: the children's loop, the separation facts behind 595 to 647

`sep_vs`: in `VSepX`'s list, the extra blocks, the sums' and the carried points' are apart from the statements' and the
claims' blocks. `x631_stmt`, `x631_claims`: a byte of the statements' (claims') block outside slot `i` (slots `2 i`,
`2 i + 1`) is not changed by the walks. `M631`: the memory after them.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- `Sep`'s relation. -/
def SR (a b : BitVec 64 × Nat) : Prop := a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

theorem sr_symm {a b : BitVec 64 × Nat} (h : SR a b) : SR b a := fun hb ha => (h ha hb).symm

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- **Apart from the statements' and claims' blocks**: the two extra blocks, the sums', the carried points'. -/
theorem sep_vs {d : DataMem} {x y : BitVec 64 × Nat} {i : Nat} (h : Sep ([x, y] ++ vsBlks m d i))
    (r : BitVec 64 × Nat)
    (hr : r = x ∨ r = y ∨ r = blkR d (fa m 280) 16 ∨ ∃ j < i, r = blkR d (cSlot m d j 40) 16) :
    SR r (ptrAt d (fa m 192), 32 * nCh m) ∧ SR r (ptrAt d (fa m 256), 80 * nCh m) := by
  have h' : List.Pairwise SR (x :: y :: (ptrAt d (fa m 192), 32 * nCh m) :: (ptrAt d (fa m 256), 80 * nCh m) ::
      blkR d (fa m 280) 16 :: (List.range i).map fun j => blkR d (cSlot m d j 40) 16) := h
  obtain ⟨hx, h1⟩ := List.pairwise_cons.mp h'
  obtain ⟨hy, h2⟩ := List.pairwise_cons.mp h1
  obtain ⟨hP, h3⟩ := List.pairwise_cons.mp h2
  obtain ⟨hC, -⟩ := List.pairwise_cons.mp h3
  rcases hr with rfl | rfl | rfl | ⟨j, hj, rfl⟩
  · exact ⟨hx _ (by simp), hx _ (by simp)⟩
  · exact ⟨hy _ (by simp), hy _ (by simp)⟩
  · exact ⟨sr_symm (hP _ (by simp)), sr_symm (hC _ (by simp))⟩
  · have hm : blkR d (cSlot m d j 40) 16 ∈ (List.range i).map fun j => blkR d (cSlot m d j 40) 16 :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    exact ⟨sr_symm (hP _ (by simp [hm])), sr_symm (hC _ (by simp [hm]))⟩

omit [XHostV] [AllocModel] in
/-- The statements' and the claims' blocks apart. -/
theorem sep_pc {d : DataMem} {x y : BitVec 64 × Nat} {i : Nat} (h : Sep ([x, y] ++ vsBlks m d i)) :
    SR (ptrAt d (fa m 192), 32 * nCh m) (ptrAt d (fa m 256), 80 * nCh m) := by
  have h' : List.Pairwise SR (x :: y :: (ptrAt d (fa m 192), 32 * nCh m) :: (ptrAt d (fa m 256), 80 * nCh m) ::
      blkR d (fa m 280) 16 :: (List.range i).map fun j => blkR d (cSlot m d j 40) 16) := h
  obtain ⟨-, h1⟩ := List.pairwise_cons.mp h'
  obtain ⟨-, h2⟩ := List.pairwise_cons.mp h1
  exact (List.pairwise_cons.mp h2).1 _ (by simp)

/-- **A byte of the statements' block outside slot `i`** is not changed. -/
theorem x631_stmt (hpre : Pre K Kc F m) {d : DataMem} {i : Nat} (hi : i < nCh m) (hV : VP F m d i)
    (hPC : SR (ptrAt d (fa m 192), 32 * nCh m) (ptrAt d (fa m 256), 80 * nCh m)) {q : BitVec 64}
    (hq : InRange (ptrAt d (fa m 192)) (32 * nCh m) q)
    (ho : q.toNat < (ptrAt d (fa m 192)).toNat + 32 * i ∨ (ptrAt d (fa m 192)).toNat + 32 * i + 32 ≤ q.toNat) :
    ¬X631 m d i q := by
  have pb := hV.pblk (by omega)
  have cb := hV.cblk (by omega)
  rintro (h | h | h)
  · have := lim_some hpre (by decide) h
    rw [in_blk (P := fun q => m.dmem.get? q = none) pb.fr hq] at this
    exact absurd this (by decide)
  · have := inR_nat pb.nw (a := 32 * i) (s := 32) (by omega) h
    omega
  · have := inR_nat cb.nw (a := 80 * i) (s := 80) (by omega) (by unfold cSlot at h; rwa [Nat.add_zero] at h)
    exact ap_out (hPC (by omega) (by omega)) pb.nw cb.nw hq ((inRange_iff cb.nw).mpr (by omega))

/-- **A byte of the claims' block outside slots `2 i`, `2 i + 1`** is not changed. -/
theorem x631_claims (hpre : Pre K Kc F m) {d : DataMem} {i : Nat} (hi : i < nCh m) (hV : VP F m d i)
    (hPC : SR (ptrAt d (fa m 192), 32 * nCh m) (ptrAt d (fa m 256), 80 * nCh m)) {q : BitVec 64}
    (hq : InRange (ptrAt d (fa m 256)) (80 * nCh m) q)
    (ho : q.toNat < (ptrAt d (fa m 256)).toNat + 80 * i ∨ (ptrAt d (fa m 256)).toNat + 80 * i + 80 ≤ q.toNat) :
    ¬X631 m d i q := by
  have pb := hV.pblk (by omega)
  have cb := hV.cblk (by omega)
  rintro (h | h | h)
  · have := lim_some hpre (by decide) h
    rw [in_blk (P := fun q => m.dmem.get? q = none) cb.fr hq] at this
    exact absurd this (by decide)
  · have := inR_nat pb.nw (a := 32 * i) (s := 32) (by omega) h
    exact ap_out (hPC (by omega) (by omega)) pb.nw cb.nw ((inRange_iff pb.nw).mpr (by omega)) hq
  · have := inR_nat cb.nw (a := 80 * i) (s := 80) (by omega) (by unfold cSlot at h; rwa [Nat.add_zero] at h)
    omega

/-- **The memory after 595 to 647's walks**: `MK`; `VP` of `i + 1`; the sums' vector at 280 still children `< i`'s,
its block new; the carried claim's sums at 336; `VSepX` of `i + 1` with their block. -/
structure M631 (F : Fns) (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  mem : MKw F m d
  vp : VP F m d (i + 1)
  sv : VecAt d (fa m 280) 16
  sc : vecV d (fa m 280) = sumsOf ((cSumsM F m).take i)
  sfr : NewBlk m.dmem 0 0 (blkR d (fa m 280) 16)
  s336 : NewVec m d (fa m 336) 16
  v336 : (cSumsM F m)[i]? = some (vecV d (fa m 336))
  sep : VSw m d (i + 1) [blkR d (fa m 336) 16]

end

end X86.Pilot.NodeAggChild
