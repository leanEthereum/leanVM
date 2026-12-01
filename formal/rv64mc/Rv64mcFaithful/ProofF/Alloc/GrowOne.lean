/-
  Rv64mcFaithful.ProofF.Alloc.GrowOne

  **Every `RawVec<T>::grow_one` of the image is total** (`GrowOneSpecT`, `Hyps.lean`), by one proof over the shared
  template (`GrowOneTmpl.lean`) with `T`'s alignment and size as parameters: the new capacity `max (2 cap) 4` (`2 cap`
  never wraps: a buffer in use lies inside the heap), then `finish_grow` (`FinishGrowSpecT`, a hypothesis here), then
  on `Ok` the header's two stores (`GrowCommon.grow_post`), on `Err` `handle_error` (`HandleErrH`), which aborts.
  Each of the eight instances at the image is `total_image_*`, from `finish_grow`'s and `handle_error`'s contracts.

  ## Main results

  * `nc_shl`, `nc_four`: the new capacity as the code computes it
  * `total`
  * `total_image_u16`, `total_image_k`, `total_image_e`, `total_image_vecForm`, `total_image_foldRound`,
    `total_image_tVecUsizeEE`, `total_image_columnClaim`, `total_image_gluedClaim`
-/

import Rv64mcFaithful.ProofF.Alloc.GrowOneTmpl
import Rv64mcFaithful.ProofF.Alloc.HandleError
import Rv64mcFaithful.ProofF.Alloc.GrowCommon
import Rv64mc.GenF.Link.Alloc.RawVec

namespace Rv64mc.ProofF.Alloc.GrowOne

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Grow
open Rv64mc.ProofF.Alloc.HandleError (HandleErrH)

/-- The new capacity `2 cap` where it exceeds the minimum 4, as the code computes it. -/
theorem nc_shl {w : Word} {cap sz : Nat} (hw : w.toNat = cap) (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz)
    (hc : 4#64 < w <<< 1) : (w <<< 1).toNat = max (2 * cap) 4 ∧ cap ≤ (w <<< 1).toNat := by
  have hlt : w.toNat < 2 ^ 63 := by
    rw [hw]; have := Nat.le_mul_of_pos_left cap hsz; omega
  rw [BitVec.lt_def, toNat_shl1 hlt] at hc
  rw [toNat_shl1 hlt, hw] at *
  simp only [show (4#64 : Word).toNat = 4 from rfl] at hc
  omega

/-- The new capacity the minimum 4. -/
theorem nc_four {w : Word} {cap sz : Nat} (hw : w.toNat = cap) (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz)
    (hc : w <<< 1 ≤ 4#64) : (4#64 : Word).toNat = max (2 * cap) 4 ∧ cap ≤ (4#64 : Word).toNat := by
  have hlt : w.toNat < 2 ^ 63 := by
    rw [hw]; have := Nat.le_mul_of_pos_left cap hsz; omega
  rw [BitVec.le_def, toNat_shl1 hlt] at hc
  rw [hw] at hc
  simp only [show (4#64 : Word).toNat = 4 from rfl] at hc ⊢
  omega

-- measured between 300k and 400k (bisected); the executor over two capacity branches, 45 goals
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **`grow_one` is total** for `T` of size `sz` at alignment `al` (`0 < sz`; `al ∣ 8` is in `GrowArgs`), with its
48 bytes of frame above `finish_grow`'s and `handle_error`'s. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needF needH : Nat} {L : GLink} {al sz : Word}
    (hp : p[i]? = some (tmpl L al sz)) (hL : L.WF p) (hsz : 0 < sz.toNat)
    (hnF : 48 + needF ≤ need) (hnH : 48 + needH ≤ need)
    (hF : FinishGrowSpecT env p L.finishGrow.idx needF) (hH : HandleErrH env p L.handleError.idx needH) :
    GrowOneSpecT env al.toNat sz.toNat p i need := by
  intro hae h live
  have hF' := hF hae h live
  rv_autoTH hp stop [] with [hL] using [hF', hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hpre_21.winFacts
  all_goals have hA : AllocAt env.alloc m h live :=
              ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8⟩, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
  all_goals have hHd : HdrOk live (oldBlocks (hdrCap regs m) (hdrPtr regs m) sz.toNat) (regs .x2)
                (regs .x10).toNat := ⟨hpre_17, hpre_18⟩
  all_goals have hargs : GrowArgs al.toNat sz.toNat live regs m := ⟨hpre_15, hpre_16, hHd, hpre_19⟩
  all_goals have e8 := toNat_neg (t := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  all_goals have e16 := toNat_neg (t := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  all_goals have e24 := toNat_neg (t := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  all_goals have h0 : FrameW (Below env top) m (((m.setMem (top + 18446744073709551608#64) ret).setMem
                (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) :=
              (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                ⟨by omega, by omega⟩
  all_goals obtain ⟨hM, hcap, hptr, hszc⟩ := fg_pre hA hpre_21 hpre_2 (by omega) hargs h0
  all_goals obtain ⟨ex8, hw1, hw2, ha1, ha2⟩ := hdr_win hA hpre_21 (by omega) (hpre_2 ▸ hHd)
  · exact hw1
  · exact hw2
  · exact hM.2.1
  · exact hM.2.2.1
  · exact hM.2.2.2.1
  · exact hM.2.2.2.2.1
  · exact hM.2.2.2.2.2.1
  · exact hM.2.2.2.2.2.2
  · rw [hcap]; exact (nc_shl hcap hszc hpre_16 hc).2
  · rw [hcap, hptr]; exact hpre_19
  · exact (fg_stop hcap hptr (nc_shl hcap hszc hpre_16 hc).1 rfl rfl hs).2
  · exact (fg_err (r' := r1) (by omega) rfl (nc_shl hcap hszc hpre_16 hc_1).1 rfl rfl hret1_16 hc).2
  · exact .inl (fg_err (r' := r1) (by omega) rfl (nc_shl hcap hszc hpre_16 hc_1).1 rfl rfl hret1_16 hc).1
  · exact hw1
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret1_17]) hw1 (by decide)
  · exact hw2
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret1_17]) hw2 (by decide)
  · rw [Tactic.rf_get_x1, slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret1_14 (by omega) (by omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret1_14 (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret1_14 (by omega) (by omega),
        MachineState.getMem_setMem_eq]
  · exact (grow_post (r' := r1) (r'' := r1)
      hA hpre_21 hpre_2 (by omega) hargs (by have := Nat.le_max_left (2 * hdrCap regs m) 4; omega) h0 rfl rfl hcap hptr
      (nc_shl hcap hszc hpre_16 hc_1).1 rfl rfl hret1_14 hret1_16 hc (nc_shl hcap hszc hpre_16 hc_1).1).2
  · exact ha1
  · exact ha2
  · exact (grow_post (r' := r1) (r'' := r1)
      hA hpre_21 hpre_2 (by omega) hargs (by have := Nat.le_max_left (2 * hdrCap regs m) 4; omega) h0 rfl rfl hcap hptr
      (nc_shl hcap hszc hpre_16 hc_1).1 rfl rfl hret1_14 hret1_16 hc (nc_shl hcap hszc hpre_16 hc_1).1).1
  · exact hw2
  · exact hM.2.1
  · exact hM.2.2.1
  · exact hM.2.2.2.1
  · exact hM.2.2.2.2.1
  · exact hM.2.2.2.2.2.1
  · exact hM.2.2.2.2.2.2
  · rw [hcap]; exact (nc_four hcap hszc hpre_16 hc).2
  · rw [hcap, hptr]; exact hpre_19
  · exact (fg_stop hcap hptr (nc_four hcap hszc hpre_16 hc).1 rfl rfl hs).2
  · exact (fg_err (r' := r3) (by omega) rfl (nc_four hcap hszc hpre_16 hc_1).1 rfl rfl hret3_16 hc).2
  · exact .inl (fg_err (r' := r3) (by omega) rfl (nc_four hcap hszc hpre_16 hc_1).1 rfl rfl hret3_16 hc).1
  · exact hw1
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret3_17]) hw1 (by decide)
  · exact hw2
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret3_17]) hw2 (by decide)
  · rw [Tactic.rf_get_x1, slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret3_14 (by omega) (by omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret3_14 (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret3_14 (by omega) (by omega),
        MachineState.getMem_setMem_eq]
  · exact (grow_post (r' := r3) (r'' := r3)
      hA hpre_21 hpre_2 (by omega) hargs (by have := Nat.le_max_left (2 * hdrCap regs m) 4; omega) h0 rfl rfl hcap hptr
      (nc_four hcap hszc hpre_16 hc_1).1 rfl rfl hret3_14 hret3_16 hc (nc_four hcap hszc hpre_16 hc_1).1).2
  · exact ha1
  · exact ha2
  · exact (grow_post (r' := r3) (r'' := r3)
      hA hpre_21 hpre_2 (by omega) hargs (by have := Nat.le_max_left (2 * hdrCap regs m) 4; omega) h0 rfl rfl hcap hptr
      (nc_four hcap hszc hpre_16 hc_1).1 rfl rfl hret3_14 hret3_16 hc (nc_four hcap hszc hpre_16 hc_1).1).1


section Image

open MachineChecked.RiscV.Lift GenF.Alloc.RawVec

variable (env : EnvH) {need needF needH : Nat} (hnF : 48 + needF ≤ need) (hnH : 48 + needH ≤ need)
  (hF : FinishGrowSpecT env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecInner.FinishGrow needF)
  (hH : HandleErrH env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.HandleError needH)
include hnF hnH hF hH

/-- **`RawVecU16`'s `grow_one` of the faithful image is total.** -/
theorem total_image_u16 :
    GrowOneSpecT env 2 2 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecU16.GrowOne need :=
  total (al := 2#64) (sz := 2#64) (by rw [RawVecU16.GrowOne.tmpl_eq, tmpl_u16])
    (wf_u16 RawVecU16.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecK`'s `grow_one` of the faithful image is total.** -/
theorem total_image_k :
    GrowOneSpecT env 8 8 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecK.GrowOne need :=
  total (al := 8#64) (sz := 8#64) (by rw [RawVecK.GrowOne.tmpl_eq, tmpl_k])
    (wf_k RawVecK.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecE`'s `grow_one` of the faithful image is total.** -/
theorem total_image_e :
    GrowOneSpecT env 8 16 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecE.GrowOne need :=
  total (al := 8#64) (sz := 16#64) (by rw [RawVecE.GrowOne.tmpl_eq, tmpl_e])
    (wf_e RawVecE.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecVecForm`'s `grow_one` of the faithful image is total.** -/
theorem total_image_vecForm :
    GrowOneSpecT env 8 24 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecVecForm.GrowOne need :=
  total (al := 8#64) (sz := 24#64) (by rw [RawVecVecForm.GrowOne.tmpl_eq, tmpl_vecForm])
    (wf_vecForm RawVecVecForm.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecFoldRound`'s `grow_one` of the faithful image is total.** -/
theorem total_image_foldRound :
    GrowOneSpecT env 8 32 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecFoldRound.GrowOne need :=
  total (al := 8#64) (sz := 32#64) (by rw [RawVecFoldRound.GrowOne.tmpl_eq, tmpl_foldRound])
    (wf_foldRound RawVecFoldRound.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecTVecUsizeEE`'s `grow_one` of the faithful image is total.** -/
theorem total_image_tVecUsizeEE :
    GrowOneSpecT env 8 40 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne need :=
  total (al := 8#64) (sz := 40#64) (by rw [RawVecTVecUsizeEE.GrowOne.tmpl_eq, tmpl_tVecUsizeEE])
    (wf_tVecUsizeEE RawVecTVecUsizeEE.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecColumnClaim`'s `grow_one` of the faithful image is total.** -/
theorem total_image_columnClaim :
    GrowOneSpecT env 8 48 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecColumnClaim.GrowOne need :=
  total (al := 8#64) (sz := 48#64) (by rw [RawVecColumnClaim.GrowOne.tmpl_eq, tmpl_columnClaim])
    (wf_columnClaim RawVecColumnClaim.GrowOne.wf) (by decide) hnF hnH hF hH

/-- **`RawVecGluedClaim`'s `grow_one` of the faithful image is total.** -/
theorem total_image_gluedClaim :
    GrowOneSpecT env 8 80 (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecGluedClaim.GrowOne need :=
  total (al := 8#64) (sz := 80#64) (by rw [RawVecGluedClaim.GrowOne.tmpl_eq, tmpl_gluedClaim])
    (wf_gluedClaim RawVecGluedClaim.GrowOne.wf) (by decide) hnF hnH hF hH

end Image

end Rv64mc.ProofF.Alloc.GrowOne

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_u16' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_u16

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_k' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_k

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_e' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_e

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_vecForm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_vecForm

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_foldRound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_foldRound

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_tVecUsizeEE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_tVecUsizeEE

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_columnClaim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_columnClaim

/-- info: 'Rv64mc.ProofF.Alloc.GrowOne.total_image_gluedClaim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.GrowOne.total_image_gluedClaim
