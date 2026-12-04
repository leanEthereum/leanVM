/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P5

  **P5** (labels 388 to 430): `extend` of the basis by pass `k`'s products. Where `cap - len < len` (label 393) the
  reserve (`do_reserve_and_handle`, its stop to `¬ Room` at `novelP` by `grow_room`) moves the basis to a block of
  `capK (k + 1)` words; then `memcpy` of the products past the basis' `2^k` words, the length doubled, the products'
  block freed (`deallocate`, `used -= size`); to pass `k + 1`, or at `what`'s end to the basis done. Three runs, split
  at the copy (label 394, `Mid`) and after `memcpy` (label 403, `Cp`).

  ## Main results

  * `p5_free`, `p5_copy`, `p5_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.P5Lemmas

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Auto (AllocAtS allocFacts)
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks hdrCap hdrPtr)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 403 to 422**: the length doubled, the products' block freed, `used -= size`; to pass `k + 1` or the basis
done. -/
theorem p5_free (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (k : Nat)
    (bB bD : List Hole) (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ bB' r M, N1At X (k + 1) bB' r M → AtV p i Q ret top rest 182 r M)
    (k5 : ∀ bB' r M, N5At X (k + 1) bB' r M → AtV p i Q ret top rest 862 r M) :
    ∀ r M, Cp X k bB bD r M → AtV p i Q ret top rest 806 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  intro r M hC
  have hFr := hC.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hSl, hMk, hP1, hk, -, -, -, hPS, hHp, h8, h9, h19, h20, h25, h26, h27⟩ := id hC
  have hp := F.hp
  have hL := F.hL
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hx2] at hroom hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  have hp1 := Nat.one_le_two_pow (n := k)
  obtain ⟨cD, rfl, hD1, hD2⟩ := kbuf_in hPS.2.1 hp1
  have s18 := hMk.2.1
  have s30 := hMk.2.2.1
  have s50 := hPS.2.2.2.2.1
  have s20 := hSl.2.1
  have s28 := hSl.2.2
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := id hHp
  have hcD : cD ∈ lv := hperm.mem_iff.2 (by simp)
  have hsz : alignSize (M.getMem (X.at_ 64)).toNat = cD.size := by
    have := X.env.layout
    have := X.env.staticLo.isLt
    have := (block_heap hA hcD).2.1
    simp only [Hole.stop] at hD2 this
    obtain ⟨hB, -⟩ := hPS.2.1
    rcases hB with ⟨h0, -⟩ | ⟨-, b, hb, -, hbs⟩
    · simp only [kb8] at h0; omega
    · cases hb
      rw [hbs, hPS.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [kb8]; omega)]
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hcD
  obtain ⟨i1, -⟩ := imgFacts F.hae
  have e8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [i1]; rfl
  have ha := F.hD.site F.hae hcD rfl hd e8
  have hA' := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hwin2
  have hst := Stash.mk hC
  clear hC hPS hHp hFr hMk hSl
  unfold AtV at k1 k5 ⊢
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h19 (And.intro h20 (And.intro h25
    (And.intro h26 h27))))))
  rv_introT hR
  rv_symTH hp stop [182, 862] with [hL] using [ha]
  iterate 5 fr_side htop hwin2 hcode
  · rw [sp_toNat htop]; omega
  · rw [fr_toNat (o := 312) htop (by omega)]; omega
  · refine AllocAtS.keep hA' (fun b h1 h3 => MachineState.getMem_setMem_ne fun e => ?_)
      (fun b h1 h3 => MachineState.getMem_setMem_ne fun e => ?_)
    all_goals subst e; rw [fr_toNat (o := 312) htop (by omega)] at h1 h3; omega
  · rw [show M.getMem (X.sp + 32#64) = M.getMem (X.at_ 0x20) from rfl, s20, i1]; rfl
  · rw [Tactic.rf_get_x2, sp_toNat htop]; omega
  · exact (hwin2.after ((MachineState.code_setMem ..).trans hcode)).callee
      (by rw [Tactic.rf_get_x2, sp_toNat htop]; omega)
  all_goals have e40 : m1.getMem (X.sp + 40#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (callee_at hsl hret1_14 (o := 40) (by omega)).trans ((sm_off (by omega) (by omega) (by omega)).trans s28)
  all_goals have hc1 : m1.code = X.m.code := hret1_19.trans ((MachineState.code_setMem ..).trans hcode)
  all_goals try rw [e40] at hc
  all_goals try rw [e40]
  iterate 2 fr_side htop hwin2 hcode
  iterate 2 (first | (rw [inWindow_iff, e8]; omega) | (rw [e8]; omega))
  iterate 2 (first | (rw [inWindow_iff, e8]; omega) | (rw [e8]; omega))
  · exact (WindowsH.after hwin2 hc1).noCodeAt (by rw [inWindow_iff, e8]; omega) (by decide)
  iterate 6 fr_side htop hwin2 hcode
  all_goals have hF := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) => fin_post hE hsl hst.out hA hperm hfr hhi
              hd rfl hret1_18.get hret1_14 (pow_dbl k) hret1_15 (hret1_19.trans (MachineState.code_setMem ..)) h2'
  all_goals obtain ⟨-, hAr3, hSl3, hMk3, hB3, hH3, hK3, h130⟩ := hF r1 hret1_1
  all_goals have kk : ∀ o, o < 0x1c0 → o ≠ 0x128 → o ≠ 0x130 → o ≠ 0x138 →
              (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) -
                r1 .x11)).getMem (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o) := hK3
  all_goals have s50' : M.getMem (X.sp + 80#64) = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) := s50
  all_goals have s30' : M.getMem (X.sp + 48#64) =
              X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * X.what.length) := s30
  all_goals rw [kk 80 (by omega) (by omega) (by omega) (by omega), kk 48 (by omega) (by omega) (by omega)
              (by omega), s50', s30'] at hc
  · -- pass `k + 1`
    have hne : k + 1 ≠ X.what.length := fun h => hc ((cur_iff hE hk).2 h)
    refine k1 _ _ _ ⟨⟨(hF _ (Tactic.rf_get_x2 ..)).1, hAr3, hSl3, hMk3, hP1, by omega, hB3⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hH3⟩
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x18]; exact s20
    · rw [Tactic.rf_get_x19]; exact pow_dbl k
    · rw [Tactic.rf_get_x20, kk 24 (by omega) (by omega) (by omega) (by omega)]; exact s18
    · rw [Tactic.rf_get_x21, kk 80 (by omega) (by omega) (by omega) (by omega), s50']; exact cur_succ _ _
    · rw [Tactic.rf_get_x25]
    · rw [Tactic.rf_get_x26]; exact h130.symm
    · rw [Tactic.rf_get_x27]
  · -- the basis done
    refine k5 _ _ _ ⟨(hF _ (Tactic.rf_get_x2 ..)).1, hAr3, hSl3, ⟨hP1, .inl ((cur_iff hE hk).1 hc)⟩, hB3, ?_, ?_,
      ?_, hH3⟩
    · rw [Tactic.rf_get_x19]; exact pow_dbl k
    · rw [Tactic.rf_get_x20, kk 24 (by omega) (by omega) (by omega) (by omega)]; exact s18
    · rw [Tactic.rf_get_x26]; exact h130.symm

set_option rv_sym.heap true in
/-- **Labels 394 to 402**: `memcpy` of the products past the basis' first `2^k` words, then `p5_free`. -/
theorem p5_copy (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (k : Nat)
    (bB bD : List Hole) (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ bB' r M, N1At X (k + 1) bB' r M → AtV p i Q ret top rest 182 r M)
    (k5 : ∀ bB' r M, N5At X (k + 1) bB' r M → AtV p i Q ret top rest 862 r M) :
    ∀ r M, Mid X k bB bD r M → AtV p i Q ret top rest 788 r M := by
  have hcp := p5_free X Q ret top rest k bB bD hH k1 k5
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  intro r M hN
  have hFr := hN.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h19, h20, h25, h27⟩ := id hN
  have hp := F.hp
  have hL := F.hL
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hx2] at hroom hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  have hp1 := Nat.one_le_two_pow (n := k)
  have hc2 := capK_succ_ge k
  obtain ⟨cB, cD, -, -, hB1, hB2, hD1, hD2, hdj, hBl, hBt, hB8, hDl, hDt, hD8, e40⟩ := mid_geo hN
  unfold Disj at hdj
  simp only [Hole.stop] at hB2 hD2 hdj hBt hDt
  have ed : (M.getMem (X.sp + 304#64) + BitVec.ofNat 64 (2 ^ k) <<< 3).toNat = cB.addr + 8 * 2 ^ k := by
    rw [shl3, add_toNat (by simp only [Ctx.at_] at hB1; omega)]; simp only [Ctx.at_] at hB1; omega
  simp only [Ctx.at_] at e40 hD1
  have hst := Stash.mk hN
  clear hN hFr
  unfold AtV at k1 k5 hcp ⊢
  have hR := And.intro h2 (And.intro h19 (And.intro h20 (And.intro h25 h27)))
  rv_introT hR
  rv_symTH hp stop [806] with [hL] using [F.hM]
  iterate 6 fr_side htop hwin2 hcode
  · rw [sp_toNat htop]; omega
  · rw [e40, hD1]
    refine .inr ⟨?_, .inl (by omega)⟩
    rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [e40, ed]; exact .inr (.inr ⟨by omega, by omega⟩)
  · rw [e40, ed, hD1]; omega
  · rw [Tactic.rf_get_x2, sp_toNat htop]; omega
  · exact (hwin2.after hcode).callee (by rw [Tactic.rf_get_x2, sp_toNat htop]; omega)
  · exact hcp _ _ (cp_post hE hsl hst.out hret1_14 hret1_15 hret1_16 hret1_18 (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

set_option rv_sym.heap true in
/-- **Labels 388 to 393, 423 to 430**: the test `cap - len < len`, the reserve where it holds, then `p5_copy`. -/
theorem p5_proof : P5Goal env p i L n need := by
  intro X Q ret top rest k bB bD hH k1 k5 r M hN
  have ht := fun bB' => p5_copy X Q ret top rest k bB' bD hH k1 k5
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hLF, hPS, h27, hHp⟩ := id hN
  obtain ⟨hFr, -, -, hMk, hP, hk, hB⟩ := id hLF
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hx2] at hroom hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  have hpk := pow_le_capK k
  have hp1 := Nat.one_le_two_pow (n := k)
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP1 := passed_succ hP hk hPS.1
  have s90 : M.getMem (X.sp + 144#64) = 0x000000000000ff00#64 := hMk.2.2.2.1
  have s48 : M.getMem (X.sp + 72#64) = BitVec.ofNat 64 (2 ^ k) := by
    rw [show M.getMem (X.sp + 72#64) = M.getMem (X.at_ 0x48) from rfl, hPS.2.2.2.1]
  have s128 : M.getMem (X.sp + 296#64) = BitVec.ofNat 64 (capK k) := hB.1
  have hc64 : capK k < 2 ^ 64 := by have := hB.2.2.2.1; simp only [kb8] at this; omega
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := id hHp
  have hown : oldBlocks (capK k) (M.getMem (X.at_ 0x130)).toNat 8 = bB := by
    rw [bB_eq hB]; simp only [oldBlocks, show ¬ capK k = 0 by omega, ↓reduceIte]
  have hg := F.hR.siteHdr F.hae (g := g) (lv := lv) hhi (a := X.sp + 296#64) (cap := capK k)
    (ptr := (M.getMem (X.at_ 0x130)).toNat) (s := 8) (n := capK (k + 1)) hown
  have e296 := fr_toNat (X := X) (o := 296) htop (by omega)
  have hhc : ∀ r : Reg → Word, r .x10 = X.sp + 296#64 → hdrCap r M = capK k := fun r h => by
    unfold hdrCap
    rw [h, memNat_word rfl, s128, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  have hhp : ∀ r : Reg → Word, r .x10 = X.sp + 296#64 → hdrPtr r M = (M.getMem (X.at_ 0x130)).toNat :=
    fun r h => by
      unfold hdrPtr
      rw [h, memNat_word (a := X.at_ 0x130) (by rw [Ctx.at_, fr_toNat htop (by omega), e296])]
  have hA' := AllocAtS.intro hA
  have hst := Stash.mk hN
  clear hN hLF hPS hHp hFr hMk hB
  unfold AtV at ht ⊢
  have hR := And.intro h2 h27
  rv_introT hR
  rv_symTH hp stop [788] with [hL] using [hg]
  · rw [s48, s128, BitVec.lt_def, bv_sub hpk hc64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    refine ⟨rfl, hhc _ rfl, hhp _ rfl, rfl, ?_⟩
    rw [hhc _ rfl]
    show max (max (2 * capK k) ((M.getMem (X.sp + 72#64)).toNat + (M.getMem (X.sp + 72#64)).toNat)) 4 = capK (k + 1)
    rw [s48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show capK (k + 1) = stepCap (2 ^ k) (capK k) from rfl]
    simp only [stepCap, show capK k < 2 * 2 ^ k by omega, ↓reduceIte]
    omega
  · exact .inl ⟨by rw [e296, sp_toNat htop]; omega, by rw [e296]; omega⟩
  · exact fun b hb => hperm.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ hb))
  · rw [s48, s128, BitVec.lt_def, bv_sub hpk hc64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    rintro fr st r' m' ⟨h10, hnr⟩ hacc
    exact hS fr st r' m' ⟨h10, .inl (grow_room hP1 (by omega) hnr)⟩ hacc
  · -- the reserve
    rw [s48, s128, BitVec.lt_def, bv_sub hpk hc64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    obtain ⟨q, g', hN', hc1, hq1, hcp⟩ := hret1_16
    exact ht _ _ _ (mid_grow hE hsl hst.out (by omega) hA hperm hfr hN' hc1 hq1 hcp hret1_14 rfl hret1_15 hret1_17
      (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x19 ..).trans s48) (Tactic.rf_get_x20 ..)
      ((Tactic.rf_get_x25 ..).trans s90) (Tactic.rf_get_x27 ..))
  · -- no reserve
    rw [s48, s128, BitVec.le_def, bv_sub hpk hc64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    exact ht _ _ _ (mid_keep hst.out (by omega) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x19 ..).trans s48)
      ((Tactic.rf_get_x20 ..).trans s48) ((Tactic.rf_get_x25 ..).trans s90) (Tactic.rf_get_x27 ..))

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p5_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p5_proof
