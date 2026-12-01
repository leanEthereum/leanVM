module

public import X86.Pilot.FvPHCuts

/-!
# `leanvm_fv_prove`'s guest: the hints' loop's blocks from the pending drops

`hbl_eq`: the blocks `hbl` are the error path's drops' blocks. `hs_own`: the pending drops at 169 (`IHint`'s `Own`)
give `HS` with nothing else pending. `HS.stable`: `HS` through a change keeping the vectors' headers, every block's
bytes and registry entry.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf)
open X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPOwn X86.Pilot.FvPCuts

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
theorem optF_blk {d : MachineData} (c a : BitVec 64) :
    (optF c a).flatMap (fun p => p.C.blk (vm m d p)) = if c = 0 then [] else [(a, szOf d.dmem a)] := by
  unfold optF
  split
  · rfl
  · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, FvPNode.free_blk]

omit [XHostV] in
theorem bufB_fa (d : DataMem) (o : Nat) :
    bufB d (fa m o) =
      if word d (fa m o) = 0 then [] else [(word d (fa m (o + 8)), szOf d (word d (fa m (o + 8))))] := by
  unfold bufB capOf ptrOf
  rw [FvPNode.fa_add]

/-- **The blocks `hbl`** are the error path's drops'. -/
theorem hbl_eq (d : MachineData) : hbl m d.dmem = FvPPg.blksOf m d (hintDrops m d.dmem) := by
  unfold hbl FvPPg.blksOf hintDrops opsDrop
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, FvPHd.d4_blk,
    optF_blk, optF_blk, bufB_fa, bufB_fa]

theorem hd_mem {d : DataMem} {p : Pd} (h : p ∈ hintDrops m d) : (∃ a, p = frP a) ∨ ∃ a n, p = d4P a n := by
  simp only [hintDrops, opsDrop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (h | h) | h
  · exact .inr ⟨_, _, h⟩
  · exact .inl ⟨_, (FvPPg.optF_eq h).1⟩
  · exact .inl ⟨_, (FvPPg.optF_eq h).1⟩

omit [XHostV] in
/-- A vector's block, if any, nonempty. -/
theorem vec_pos {d : DataMem} {v : BitVec 64} {e : Nat} (hv : VecAt d v e) (he : 0 < e) (hc : capAt d v ≠ 0) :
    szOf d (ptrAt d v) ≠ 0 := by
  unfold szOf
  rw [(hv.own hc).2.1]
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.pos_of_ne_zero hc) he)

omit [XHostV] [AllocModel] in
theorem cap_ne {d : DataMem} {v : BitVec 64} (h : word d v ≠ 0) : capAt d v ≠ 0 := fun e =>
  h (BitVec.eq_of_toNat_eq (by unfold capAt at e; rw [e]; rfl))

omit [XHostV] [AllocModel] in
theorem ptr_fa {d : DataMem} (o : Nat) : ptrAt d (fa m o) = word d (fa m (o + 8)) := by
  unfold ptrAt; rw [FvPNode.fa_add]

omit [XHostV] [AllocModel] in
theorem len_fa {d : DataMem} (o : Nat) : lenAt d (fa m o) = (word d (fa m (o + 16))).toNat := by
  unfold lenAt; rw [FvPNode.fa_add]

/-- Every block of the pending drops nonempty. -/
theorem hd_pos {d : MachineData} {hs : List (Nat × List HintV)} {ops : List (List Nat)}
    (hh : HintsAt d.dmem (fa m 6384) hs) (ho : OpsAt d.dmem (fa m 480) ops) :
    ∀ p ∈ hintDrops m d.dmem, ∀ b ∈ p.C.blk (vm m d p), b.2 ≠ 0 := by
  intro p hp b hb
  simp only [hintDrops, opsDrop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | hp) | hp
  · rw [FvPHd.d4_blk] at hb
    have := hh.pos b
    rw [ptr_fa, ← hh.len, len_fa] at this
    exact this hb
  · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hp
    rw [FvPNode.free_blk, List.mem_singleton] at hb
    subst hb
    have := vec_pos hh.vec (by decide) (cap_ne hc)
    rwa [ptr_fa] at this
  · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hp
    rw [FvPNode.free_blk, List.mem_singleton] at hb
    subst hb
    have := vec_pos ho.vec (by decide) (cap_ne hc)
    rwa [ptr_fa] at this

/-- **`HS` from the pending drops.** -/
theorem hs_own {d : MachineData} {hs : List (Nat × List HintV)} {ops : List (List Nat)}
    (hO : Own K m d (hintDrops m d.dmem)) (hh : HintsAt d.dmem (fa m 6384) hs)
    (ho : OpsAt d.dmem (fa m 480) ops) : HS m d.dmem [] := by
  have hpos := hd_pos hh ho
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [List.append_nil, hbl_eq] at hb
    obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := FvPHd.fd_blk (hd_mem hp) (hO.ok p hp) b hb
    exact ⟨h1, h2, h3, h4, h5, hpos p hp b hb, (hO.ok p hp).blk b hb⟩
  · rw [List.append_nil, hbl_eq]
    refine FvPPg.own_dist hO.sep (fun p hp' b hb => ?_) (fun p hp' => ?_)
      (fun p hp' b hb => ⟨(FvPHd.fd_blk (hd_mem hp') (hO.ok p hp') b hb).2.2.2.1, hpos p hp' b hb⟩)
    · rcases hd_mem hp' with ⟨a, rfl⟩ | ⟨a, n, rfl⟩
      · rw [FvPHd.free_foot]; rw [FvPNode.free_blk] at hb; exact hb
      · rw [FvPHd.d4_foot]; rw [FvPHd.d4_blk] at hb
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
    · rcases hd_mem hp' with ⟨a, rfl⟩ | ⟨a, n, rfl⟩
      · rw [FvPNode.free_blk]; exact List.pairwise_singleton _ _
      · have hq : Drop4.Pre (vm m d (d4P a n)) := (hO.ok _ hp').q
        exact hq.core.dist

end

end

end X86.Pilot.FvPH
