module

public import X86.Pilot.FvPHMv1

/-!
# `leanvm_fv_prove`'s guest: the last group's buffer moved, the groups' block and `Drop_4`'s blocks

`mv_bytes`: the groups' block's bytes off the last group's vector header kept. `mv_blks`: the earlier groups' blocks
and `Good`, the last group's `RHint`s' blocks (copied to the new buffer), the two frame vectors' buffers kept; the
last group's buffer the new one.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop5 (bufB_congr)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

omit [AllocModel] in
/-- The last group's vector's header in the groups' block. -/
theorem lastV_eq (m : MachineData) (d : DataMem) (n' : Nat) :
    lastV m d n' = ptrAt d (fa m 6384) + BitVec.ofNat 64 (32 * n' + 8) := by
  unfold lastV vv eAt; rw [← add_ofNat_add]

/-- **The groups' block's bytes** off the last group's vector header: kept. -/
theorem mv_bytes {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) (hM : Mv m d d' n') :
    ∀ i < capAt d (fa m 6384) * 32, (i < 32 * n' + 8 ∨ 32 * n' + 24 ≤ i) →
      d'.get? (ptrAt d (fa m 6384) + BitVec.ofNat 64 i) = d.get? (ptrAt d (fa m 6384) + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, hby, -⟩ := rest_of hS hh hn hM
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  have hEm : (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) ∈ Rb m d n' F := by
    unfold Rb; rw [hHb]; simp
  intro i hi hio
  refine hby _ hEm i hi fun hin => ?_
  have hnw := hE.2.2.2.1
  dsimp only at hnw
  unfold NoWrap at hnw
  rw [lastV_eq, inRange_iff (by show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at hin
  dsimp only at hin
  rw [toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **`Drop_4`'s blocks and the frame vectors' buffers after the move.** -/
theorem mv_blks {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) (hM : Mv m d d' n') :
    Drop4.Good d' (ptrAt d (fa m 6384)) n' ∧
      blks d' (ptrAt d (fa m 6384)) n' = blks d (ptrAt d (fa m 6384)) n' ∧
      ins d' (eAt (ptrAt d (fa m 6384)) n') (lenAt d (lastV m d n')) =
        ins d (eAt (ptrAt d (fa m 6384)) n') (lenAt d (lastV m d n')) ∧
      bufB d' (fa m 6384) = bufB d (fa m 6384) ∧ bufB d' (fa m 480) = bufB d (fa m 480) ∧
      bufB d' (lastV m d n') = [yB m d' d n'] ∧
      ∀ b ∈ blks d (ptrAt d (fa m 6384)) n' ++ ins d (eAt (ptrAt d (fa m 6384)) n') (lenAt d (lastV m d n')),
        SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1 := by
  obtain ⟨hR, hoR, -, -, hlv, hby, -⟩ := rest_of hS hh hn hM
  have hEb := mv_bytes hS hh hn hM
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  have hEm : (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) ∈ Rb m d n' F := by
    unfold Rb; rw [hHb]; simp
  have hnw := hE.2.2.2.1
  dsimp only at hnw
  -- blocks of the earlier groups and the last group's `RHint`s: apart from the groups' block
  have hA : ∀ b ∈ blks d (ptrAt d (fa m 6384)) n' ++ ins d (eAt (ptrAt d (fa m 6384)) n') (lenAt d (lastV m d n')),
      b ∈ Rb m d n' F ∧ FvPPg.DistR b (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) := fun b hb => by
    have hm : b ∈ Rb m d n' F := by
      unfold Rb
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
    refine ⟨hm, ?_⟩
    unfold Rb at hR
    obtain ⟨h1, -, -⟩ := List.pairwise_append.mp hR
    obtain ⟨h2, -, -⟩ := List.pairwise_append.mp h1
    obtain ⟨-, -, h3⟩ := List.pairwise_append.mp h2
    exact h3 b hb _ (by rw [hHb]; exact List.mem_singleton_self _)
  have hsame : ∀ b ∈ blks d (ptrAt d (fa m 6384)) n' ++
      ins d (eAt (ptrAt d (fa m 6384)) n') (lenAt d (lastV m d n')),
      SameB d d' b.1 b.2 := fun b hb i hi => by
    obtain ⟨hm, hd⟩ := hA b hb
    refine hby b hm i hi ?_
    have ha := (ap_sub hd.2.symm hnw (o := 32 * n' + 8) (w := 16) (by omega) (by decide)).symm
    rw [lastV_eq]
    exact not_inRange_of_apart ha (hoR b hm).2.2.2.1 (hnw.shift (by omega) (by decide)) hi
  -- the earlier groups
  obtain ⟨hg', hb'⟩ := Drop4.congr (d := d) (d' := d') (p := ptrAt d (fa m 6384)) (n := n')
    (fun i hi => hh.good i (by omega))
    (fun i hi => hEb i (by omega) (.inl (by omega)))
    (fun b hb => ⟨hsame b (List.mem_append_left _ hb), hlv b (hA b (List.mem_append_left _ hb)).1⟩)
  refine ⟨hg', hb', ?_, ?_, ?_, ?_, fun b hb => ⟨hsame b hb, hlv b (hA b hb).1⟩⟩
  · -- the last group's `RHint`s, copied
    have hmv := hM.mv
    have hfull := hM.full
    have hgt := hM.gt
    unfold ins
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have hc : capAt d (lastV m d n') ≠ 0 := by omega
    have hblk : blkAt d (lastV m d n') 40 = capAt d (lastV m d n') * 40 := by
      unfold blkAt; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    refine rblk_shift (fun i hi => ?_) fun b hb => hlv b (hA b (List.mem_append_right _
      (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, hb⟩))).1
    have := hmv.2.2.2.2.2.1 (40 * j + i) (by rw [hblk]; omega)
    unfold rAt
    rw [← add_ofNat_add, ← add_ofNat_add]
    exact this
  · refine bufB_congr hM.w6384 (by unfold ptrOf; rw [FvPNode.fa_add]; exact hM.w6392) fun _ => hlv _ hEm
  · refine bufB_congr hM.w480 (by unfold ptrOf; rw [FvPNode.fa_add]; exact hM.w488) fun h0 =>
      hlv (ptrOf d (fa m 480), szOf d (ptrOf d (fa m 480))) ?_
    unfold Rb
    exact List.mem_append_left _ (List.mem_append_right _ (mem_buf h0))
  · have hc' : capOf d' (lastV m d n') ≠ 0 := fun e => by
      have := hM.gt
      unfold capAt at this
      rw [show word d' (lastV m d n') = 0 from e] at this
      exact absurd this (Nat.not_lt_zero _)
    unfold bufB szOf
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
    show [(ptrAt d' (lastV m d n'), (live d' (ptrAt d' (lastV m d n'))).getD 0)] = _
    rw [hM.mv.2.2.2.2.2.2.2.2.1]
    rfl

end

end

end X86.Pilot.FvPH
