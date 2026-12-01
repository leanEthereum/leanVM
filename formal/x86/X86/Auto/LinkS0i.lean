module

public import X86.Auto.LinkS0h
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the chain's tail
The chain's slot (`ciS`) becomes a heap range beside the new edge's, is carved, and its last edge is read: none
(the chain's head is written, to the join), or one (to the last edge's slot).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- **Slot `i` of the chains or edges** (below the capacity), in the vector's block, at its index. -/
theorem slotIn2 {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {o i kb : Nat}
    (ho : (o = 56 ∧ kb = 2) ∨ (o = 80 ∧ kb = 3)) (hic : i < capAt d (at' M o)) :
    (memBlocks d M)[lenAt d M + kb]? = some (ptrAt d (at' M o), capAt d (at' M o) * 8) ∧
      Within (ptrAt d (at' M o) + BitVec.ofNat 64 (8 * i)) 8 (ptrAt d (at' M o)) (capAt d (at' M o) * 8) := by
  have hvec : VecAt d (at' M o) 8 := by
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hI.chains
    · exact hI.edges
  have hc0 : capAt d (at' M o) ≠ 0 := by omega
  obtain ⟨-, -, -, vN, -, -⟩ := hvec.own hc0
  have hv : vblk d (at' M o) 8 = (ptrAt d (at' M o), capAt d (at' M o) * 8) := by
    unfold vblk blkAt
    simp only [hc0, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [← hv]
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mb_ch d M
    · exact mb_ed d M
  · unfold Within
    unfold NoWrap at vN
    have hsN : (ptrAt d (at' M o) + BitVec.ofNat 64 (8 * i)).toNat = (ptrAt d (at' M o)).toNat + 8 * i :=
      X86.Sym.toNat_add_ofNat _ _ (by omega)
    rw [hsN]
    omega

omit [AllocModel] in
theorem within_nowrap {x b : BitVec 64} {l n : Nat} (hb : NoWrap b n) (hw : Within x l b n) : NoWrap x l := by
  unfold NoWrap at hb ⊢
  unfold Within at hw
  omega

/-- **A slot of the edges and a slot of the chains** are apart. -/
theorem slotAp {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {i j : Nat} (hic : i < capAt d (at' M 56))
    (hjc : j < capAt d (at' M 80)) :
    SepH (ptrAt d (at' M 80) + BitVec.ofNat 64 (8 * j)) 8 (ptrAt d (at' M 56) + BitVec.ofNat 64 (8 * i)) 8 := by
  obtain ⟨hbc, hwc⟩ := slotIn2 hI (o := 56) (i := i) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  obtain ⟨hbe, hwe⟩ := slotIn2 hI (o := 80) (i := j) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  have hc0 : capAt d (at' M 56) ≠ 0 := by omega
  have he0 : capAt d (at' M 80) ≠ 0 := by omega
  obtain ⟨-, -, -, vNc, -, -⟩ := hI.chains.own hc0
  obtain ⟨-, -, -, vNe, -, -⟩ := hI.edges.own he0
  have cn : NoWrap (ptrAt d (at' M 56) + BitVec.ofNat 64 (8 * i)) 8 := within_nowrap vNc hwc
  refine .inr (.inr (X86.Pilot.PushKit.apart_of_out (within_nowrap vNe hwe) (by decide) (by decide) fun k hk hq => ?_))
  exact mb_disj hI (i := lenAt d M + 3) (j := lenAt d M + 2) (by omega) hbe hbc
    (inRange_within (within_nowrap vNe hwe) vNe hwe hq) (inRange_within cn vNc hwc (inRange_add cn hk))

end

end X86.Auto.Link
