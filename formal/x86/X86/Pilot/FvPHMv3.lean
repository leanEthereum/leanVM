module

public import X86.Pilot.FvPHMv2

/-!
# `leanvm_fv_prove`'s guest: the last group's buffer moved, `HS` and `HintsAt`

`hs_move`: after `grow_one` on the last group's vector (`Mv`), `HS` with the same pending blocks and the hints'
vector holding the same groups, the last group's buffer the new one.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB same_off)
open X86.Pilot.Drop5 (bufB_congr same_word)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **`HS` and `HintsAt` after the last group's buffer moved.** -/
theorem hs_move {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) (hM : Mv m d d' n') :
    HS m d' F ∧ HintsAt d' (fa m 6384) hs := by
  obtain ⟨hR, hoR, -, hRy, hlv, -, hout⟩ := rest_of hS hh hn hM
  obtain ⟨hg', hb', hins, hB1, hB2, hB3, hsm⟩ := mv_blks hS hh hn hM
  have hEb := mv_bytes hS hh hn hM
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  have hEm : (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) ∈ Rb m d n' F := by
    unfold Rb; rw [hHb]; simp
  have hnw := hE.2.2.2.1
  dsimp only at hnw
  have hmv := hM.mv
  have hP' : ptrAt d' (fa m 6384) = ptrAt d (fa m 6384) := by rw [ptr_fa, ptr_fa, hM.w6392]
  have hL' : lenAt d' (fa m 6384) = lenAt d (fa m 6384) := by rw [len_fa, len_fa, hM.w6400]
  have hC' : capAt d' (fa m 6384) = capAt d (fa m 6384) := by unfold capAt; rw [hM.w6384]
  -- the blocks: those but the last group's buffer, then the new one
  have hperm : (hbl m d' ++ F).Perm (Rb m d n' F ++ [yB m d' d n']) := by
    have e1 : hbl m d' = blks d' (ptrAt d (fa m 6384)) (n' + 1) ++ bufB d' (fa m 6384) ++ bufB d' (fa m 480) := by
      unfold hbl
      rw [← ptr_fa, hP', show (word d' (fa m 6400)).toNat = n' + 1 by rw [← len_fa, hL', hh.len, hn]]
    rw [e1, Drop4.blks_succ]
    unfold eblk
    have e2 : lenOf d' (vv (eAt (ptrAt d (fa m 6384)) n')) = lenAt d (lastV m d n') := hM.len'
    rw [e2, hb', hins, hB1, hB2, show bufB d' (vv (eAt (ptrAt d (fa m 6384)) n')) = _ from hB3]
    unfold Rb
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  -- the new buffer, owned
  have hyO : OwnF m d' (yB m d' d n') := by
    have hgt := hM.gt
    refine ⟨hmv.1, hmv.2.2.2.2.2.2.2.2.1, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1, by unfold yB; dsimp only; omega,
      fun i hi => ?_⟩
    by_cases hin : InRange (ptrAt d (lastV m d n')) (blkAt d (lastV m d n') 40) (ptrAt d' (lastV m d n') +
      BitVec.ofNat 64 i)
    · obtain ⟨j, hj, e⟩ := ByteVecKit.of_inRange hin
      have hc : capAt d (lastV m d n') ≠ 0 := fun h0 => by
        unfold blkAt at hj; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hj; omega
      have hc' : capOf d (lastV m d n') ≠ 0 := fun e => hc (by unfold capAt; rw [show word d _ = 0 from e]; rfl)
      have hQ := hS.own _ ((hbl_perm (F := F) hh hn).symm.subset (List.mem_append_right _ (mem_buf hc')))
      have hsz : szOf d (ptrOf d (lastV m d n')) = blkAt d (lastV m d n') 40 := by
        unfold blkAt szOf
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        show (live d (ptrAt d (vv (eAt (ptrAt d (fa m 6384)) n')))).getD 0 = _
        rw [((hh.inner n' (by omega)).1.own hc).2.1]
        rfl
      show m.dmem.get? (ptrAt d' (lastV m d n') + BitVec.ofNat 64 i) = none
      rw [e]
      exact hQ.2.2.2.2.2.2 j (by dsimp only; rw [hsz]; exact hj)
    · exact ByteVecKit.none_of_kept hM.km (hmv.2.2.2.2.2.2.1 i hi hin)
  have hown' : ∀ b ∈ hbl m d' ++ F, OwnF m d' b := fun b hb => by
    rcases List.mem_append.mp (hperm.subset hb) with hb | hb
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hoR b hb
      exact ⟨h1, by rw [hlv b hb]; exact h2, fun i hi => hM.kp _ (hout b hb i hi) (h3 i hi), h4, h5, h6, h7⟩
    · rw [List.mem_singleton.mp hb]; exact hyO
  have hdist' : (hbl m d' ++ F).Pairwise FvPPg.DistR :=
    (List.Perm.pairwise_iff distR_symm hperm).mpr (List.pairwise_append.mpr ⟨hR, List.pairwise_singleton _ _,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact hRy a ha⟩)
  have hEmd : (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) ∈ hbl m d' ++ F :=
    hperm.symm.subset (List.mem_append_left _ hEm)
  refine ⟨⟨hown', hdist'⟩, ?_⟩
  -- the hints' vector
  have hpc4 : ∀ g < n' + 1, wordN d' (ptrAt d (fa m 6384) + BitVec.ofNat 64 (32 * g)) 4 =
      wordN d (ptrAt d (fa m 6384) + BitVec.ofNat 64 (32 * g)) 4 := fun g hg =>
    wordN_congr fun t ht => by rw [← add_ofNat_add]; exact hEb _ (by omega) (.inl (by omega))
  refine ⟨vec_keep hh.vec hM.w6384 hP' hL' (fun _ => hlv _ hEm) (fun _ => (hown' _ hEmd).2.2.1),
    by rw [hL']; exact hh.len,
    fun g hg => by rw [hP', hpc4 g (by omega)]; exact hh.pc g hg, ?_, fun b hb => ?_,
    fun h0 => absurd (hC' ▸ h0) hcap0, fun g hg => ?_, hh.pcLt, ?_⟩
  · -- `Good`
    rw [hP', hn]
    intro i hi
    rcases Nat.lt_or_ge i n' with hi' | hi'
    · exact hg' i hi'
    · have : i = n' := by omega
      subst this
      have hgt := hM.gt
      have hl' := hM.len'
      have hfull := hM.full
      have hc' : capOf d' (vv (eAt (ptrAt d (fa m 6384)) i)) ≠ 0 := fun e => by
        unfold capAt at hgt
        rw [show word d' (lastV m d i) = 0 from e] at hgt
        exact absurd hgt (Nat.not_lt_zero _)
      refine ⟨fun h0 => absurd h0 hc', fun _ => ?_, fun j hj => ?_⟩
      · show 40 * lenAt d' (lastV m d i) ≤ (live d' (ptrAt d' (lastV m d i))).getD 0
        rw [hmv.2.2.2.2.2.2.2.2.1]
        show 40 * lenAt d' (lastV m d i) ≤ capAt d' (lastV m d i) * 40
        omega
      · have hj' : j < capAt d (lastV m d i) := by
          have : lenOf d' (vv (eAt (ptrAt d (fa m 6384)) i)) = lenAt d (lastV m d i) := hl'
          omega
        have hc : capAt d (lastV m d i) ≠ 0 := by omega
        have hblk : blkAt d (lastV m d i) 40 = capAt d (lastV m d i) * 40 := by
          unfold blkAt; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        have h16 := (hh.good i (by omega)).2.2 j (by
          show j < lenAt d (lastV m d i)
          omega)
        unfold Drop4.tg at h16 ⊢
        rw [FvPHd.wordN_shift (d := d) (a := rAt d (eAt (ptrAt d (fa m 6384)) i) j) fun t ht => by
          have := hmv.2.2.2.2.2.1 (40 * j + t) (by rw [hblk]; omega)
          unfold rAt
          rw [← add_ofNat_add, ← add_ofNat_add]
          exact this]
        exact h16
  · -- blocks nonempty
    rw [hP', hn] at hb
    have : b ∈ hbl m d' ++ F := by
      unfold hbl
      rw [← ptr_fa, hP', show (word d' (fa m 6400)).toNat = n' + 1 by rw [← len_fa, hL', hh.len, hn]]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
    exact (hown' b this).2.2.2.2.2.1
  · -- each group's vector
    rw [hP']
    rcases Nat.lt_or_ge g n' with hg' | hg'
    · obtain ⟨iA, iL⟩ := hh.inner g hg
      have hs24 : SameB d d' (vv (eAt (ptrAt d (fa m 6384)) g)) 24 := fun t ht => by
        unfold vv eAt
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact hEb _ (by omega) (.inl (by omega))
      have w0 := same_word hs24 (o := 0) (by omega)
      have w8 := same_word hs24 (o := 8) (by omega)
      have w16 := same_word hs24 (o := 16) (by omega)
      rw [BitVec.add_zero] at w0
      have hRb : ∀ h0 : capAt d (vv (eAt (ptrAt d (fa m 6384)) g)) ≠ 0,
          (ptrOf d (vv (eAt (ptrAt d (fa m 6384)) g)), szOf d (ptrOf d (vv (eAt (ptrAt d (fa m 6384)) g)))) ∈
            Rb m d n' F := fun h0 => by
        have hc' : capOf d (vv (eAt (ptrAt d (fa m 6384)) g)) ≠ 0 := fun e => h0 (by
          unfold capAt; rw [show word d _ = 0 from e]; rfl)
        unfold Rb
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (Drop4.mem_blks hg' (List.mem_append_right _ (mem_buf hc'))))))
      refine ⟨vec_keep iA w0 w8 (by unfold lenAt; rw [w16]) (fun h0 => hlv _ (hRb h0)) (fun h0 => ?_),
        by unfold lenAt; rw [w16]; exact iL⟩
      have hsz : szOf d (ptrOf d (vv (eAt (ptrAt d (fa m 6384)) g))) =
          capAt d (vv (eAt (ptrAt d (fa m 6384)) g)) * 40 := by
        unfold szOf; rw [show ptrOf d _ = ptrAt d _ from rfl, (iA.own h0).2.1]; rfl
      have := (hown' _ (hperm.symm.subset (List.mem_append_left _ (hRb h0)))).2.2.1
      rw [hsz] at this
      exact this
    · have : g = n' := by omega
      subst this
      exact ⟨hM.vec', hM.len'.trans (hh.inner g hg).2⟩
  · -- each `RHint` decodes: the earlier groups' kept, the last group's copied
    rw [hP']
    intro g hg j hj
    rcases Nat.lt_or_ge g n' with hg' | hg'
    · exact hdec_pre (n := n') (by omega) hh.dec (fun i hi => hh.good i (by omega)) (fun g hg => (hh.inner g hg).2)
        (fun g hg => by
          unfold ptrOf vv eAt
          refine PushKit.word_shift fun i hi => ?_
          simp only [← add_ofNat_add]
          exact hEb _ (by omega) (.inl (by omega)))
        (fun b hb => hsm b (List.mem_append_left _ hb)) g hg' j hj
    · have e : g = n' := by omega
      subst e
      have hmv := hM.mv
      have hfull := hM.full
      have hgt := hM.gt
      have hjl : j < lenAt d (lastV m d g) := by
        show j < lenAt d (vv (eAt (ptrAt d (fa m 6384)) g))
        rw [(hh.inner g hg).2]
        exact hj
      have hc : capAt d (lastV m d g) ≠ 0 := by omega
      have hblk : blkAt d (lastV m d g) 40 = capAt d (lastV m d g) * 40 := by
        unfold blkAt; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      refine rdec_shift (hh.dec g hg j hj) (fun i hi => ?_) fun b hb => hsm b (List.mem_append_right _
        (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hjl, rfl⟩, hb⟩))
      have := hmv.2.2.2.2.2.1 (40 * j + i) (by rw [hblk]; omega)
      unfold rAt
      rw [← add_ofNat_add, ← add_ofNat_add]
      exact this

end

end

end X86.Pilot.FvPH
