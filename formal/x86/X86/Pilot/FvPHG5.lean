module

public import X86.Pilot.FvPHG4

/-!
# `leanvm_fv_prove`'s guest: `HS` and `HintsAt` after the groups' buffer moved

`hs_moveG`: after `grow_one` on the groups' vector (`MvG`), `HS` with the same pending blocks and the hints' vector
holding the same groups, its elements copied to the new buffer.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB same_off)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **`HS` and `HintsAt` after the groups' buffer moved.** -/
theorem hs_moveG {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) (hM : MvG m d d') : HS m d' F ∧ HintsAt d' (fa m 6384) hs := by
  obtain ⟨hR, hoR, hRy, hlv, hsb, hout⟩ := rest_ofG hS hh hM
  have hmv := hM.mv
  have hgt := hM.gt
  have hn : hs.length = capAt d (fa m 6384) := by rw [← hh.len]; exact hM.full
  have hcopy : ∀ i < 32 * hs.length, d'.get? (ptrAt d' (fa m 6384) + BitVec.ofNat 64 i) =
      d.get? (ptrAt d (fa m 6384) + BitVec.ofNat 64 i) := fun i hi => by
    have hc : capAt d (fa m 6384) ≠ 0 := by omega
    have hb : blkAt d (fa m 6384) 32 = capAt d (fa m 6384) * 32 := by
      unfold blkAt; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact hmv.2.2.2.2.2.1 i (by rw [hb, Nat.lt_min]; omega)
  have inR : ∀ b ∈ blks d (ptrAt d (fa m 6384)) hs.length, b ∈ RbG m d hs.length F := fun b hb => by
    unfold RbG; exact List.mem_append_left _ (List.mem_append_left _ hb)
  obtain ⟨hg', hblk'⟩ := congr_shift hh.good hcopy fun b hb => ⟨hsb b (inR b hb), hlv b (inR b hb)⟩
  have e1 : hbl m d' = blks d' (ptrAt d' (fa m 6384)) hs.length ++ bufB d' (fa m 6384) ++ bufB d' (fa m 480) := by
    unfold hbl
    rw [← ptr_fa, show (word d' (fa m 6400)).toNat = hs.length by rw [← len_fa, hM.len', hh.len]]
  have hc' : capOf d' (fa m 6384) ≠ 0 := fun e => by
    unfold capAt at hgt
    rw [show word d' (fa m 6384) = 0 from e] at hgt
    exact absurd hgt (Nat.not_lt_zero _)
  have hB' : bufB d' (fa m 6384) = [(ptrAt d' (fa m 6384), capAt d' (fa m 6384) * 32)] := by
    unfold bufB szOf
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
    show [(ptrAt d' (fa m 6384), (live d' (ptrAt d' (fa m 6384))).getD 0)] = _
    rw [hmv.2.2.2.2.2.2.2.2.1]
    rfl
  have b480 : bufB d' (fa m 480) = bufB d (fa m 480) :=
    Drop5.bufB_congr hM.w480 (by unfold ptrOf; rw [FvPNode.fa_add]; exact hM.w488) fun h0 =>
      hlv (ptrOf d (fa m 480), szOf d (ptrOf d (fa m 480))) (by
        unfold RbG; exact List.mem_append_left _ (List.mem_append_right _ (mem_buf h0)))
  have hperm : (hbl m d' ++ F).Perm
      (RbG m d hs.length F ++ [(ptrAt d' (fa m 6384), capAt d' (fa m 6384) * 32)]) := by
    rw [e1, hblk', hB', b480]
    unfold RbG
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  have hyO : OwnF m d' (ptrAt d' (fa m 6384), capAt d' (fa m 6384) * 32) := by
    refine ⟨hmv.1, hmv.2.2.2.2.2.2.2.2.1, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1, by dsimp only; omega,
      fun i hi => ?_⟩
    by_cases hin : InRange (ptrAt d (fa m 6384)) (blkAt d (fa m 6384) 32)
      (ptrAt d' (fa m 6384) + BitVec.ofNat 64 i)
    · obtain ⟨j, hj, e⟩ := ByteVecKit.of_inRange hin
      have hc : capAt d (fa m 6384) ≠ 0 := fun h0 => by
        unfold blkAt at hj; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hj; omega
      obtain ⟨-, hQ⟩ := blk_old hS hh hc
      show m.dmem.get? (ptrAt d' (fa m 6384) + BitVec.ofNat 64 i) = none
      rw [e]
      exact hQ.2.2.2.2.2.2 j hj
    · exact ByteVecKit.none_of_kept hM.km (hmv.2.2.2.2.2.2.1 i hi hin)
  have hown' : ∀ b ∈ hbl m d' ++ F, OwnF m d' b := fun b hb => by
    rcases List.mem_append.mp (hperm.subset hb) with hb | hb
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hoR b hb
      exact ⟨h1, by rw [hlv b hb]; exact h2, fun i hi => hM.kp _ (hout b hb i hi) (h3 i hi), h4, h5, h6, h7⟩
    · rw [List.mem_singleton.mp hb]; exact hyO
  have hdist' : (hbl m d' ++ F).Pairwise FvPPg.DistR :=
    (List.Perm.pairwise_iff distR_symm hperm).mpr (List.pairwise_append.mpr ⟨hR, List.pairwise_singleton _ _,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact hRy a ha⟩)
  refine ⟨⟨hown', hdist'⟩, hM.vec', by rw [hM.len']; exact hh.len, fun g hg => ?_, hg', fun b hb => ?_,
    fun h0 => absurd h0 (by omega), fun g hg => ?_, hh.pcLt, ?_⟩
  · rw [FvPHd.wordN_shift (d := d) (a := ptrAt d (fa m 6384) + BitVec.ofNat 64 (32 * g)) fun t ht => by
      rw [← add_ofNat_add, ← add_ofNat_add]; exact hcopy _ (by omega)]
    exact hh.pc g hg
  · rw [hblk'] at hb; exact hh.pos b hb
  · obtain ⟨iA, iL⟩ := hh.inner g hg
    have hmemI : ∀ h0 : capAt d (vv (eAt (ptrAt d (fa m 6384)) g)) ≠ 0,
        (ptrAt d (vv (eAt (ptrAt d (fa m 6384)) g)), capAt d (vv (eAt (ptrAt d (fa m 6384)) g)) * 40) ∈
          RbG m d hs.length F := fun h0 => by
      have hc' : capOf d (vv (eAt (ptrAt d (fa m 6384)) g)) ≠ 0 := fun e => h0 (by
        unfold capAt; rw [show word d _ = 0 from e]; rfl)
      have hm := inR _ (Drop4.mem_blks hg (List.mem_append_right _ (mem_buf hc')))
      unfold szOf at hm
      rw [show ptrOf d (vv (eAt (ptrAt d (fa m 6384)) g)) = ptrAt d (vv (eAt (ptrAt d (fa m 6384)) g)) from rfl,
        (iA.own h0).2.1] at hm
      exact hm
    obtain ⟨vA, -, -, vL⟩ := vec_shift (v' := vv (eAt (ptrAt d' (fa m 6384)) g)) iA
      (fun i hi => by
        unfold vv eAt
        rw [← add_ofNat_add, ← add_ofNat_add, ← add_ofNat_add, ← add_ofNat_add]
        exact hcopy _ (by omega))
      (fun h0 => hlv _ (hmemI h0))
      (fun h0 i hi => hM.kp _ (hout _ (hmemI h0) i hi) ((iA.own h0).2.2.1 i hi))
      (fun h0 => by
        have hb := hmemI h0
        have ha := (hRy _ hb).2
        have := Apart.shift ha (hoR _ hb).2.2.2.1 hmv.2.1 (o := 0)
          (m := capAt d (vv (eAt (ptrAt d (fa m 6384)) g)) * 40)
          (o' := 32 * g + 8) (m' := 24) (by dsimp only; omega) (by dsimp only; omega)
          (Nat.pos_of_ne_zero (hoR _ hb).2.2.2.2.2.1) (by decide)
        rw [BitVec.add_zero] at this
        rw [show vv (eAt (ptrAt d' (fa m 6384)) g) = ptrAt d' (fa m 6384) + BitVec.ofNat 64 (32 * g + 8) by
          unfold vv eAt; rw [← add_ofNat_add]]
        exact this)
    exact ⟨vA, vL.trans iL⟩
  · refine hdec_same hh.dec hh.good (fun g hg => (hh.inner g hg).2) (fun g hg => ?_)
      fun b hb => ⟨hsb b (inR b hb), hlv b (inR b hb)⟩
    unfold ptrOf vv eAt
    refine PushKit.word_shift fun i hi => ?_
    simp only [← add_ofNat_add]
    exact hcopy _ (by omega)

end

end

end X86.Pilot.FvPH
