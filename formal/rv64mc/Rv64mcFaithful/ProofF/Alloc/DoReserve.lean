/-
  Rv64mcFaithful.ProofF.Alloc.DoReserve

  **`do_reserve_and_handle::<Global>` is total** (`DoReserveSpecT`, `Hyps.lean`): `len + additional`, `handle_error`
  (`HandleErrH`) where it wraps (then the new capacity, in `Nat`, overflows: `dr_wrap`); else the new capacity
  `max (max (2 cap) (len + additional)) 4` (four branches, `dr_b1` to `dr_b4`), then as `grow_one`: `finish_grow`
  (`FinishGrowSpecT`, a hypothesis here), the header's two stores (`GrowCommon.grow_post`) or `handle_error`.

  ## Main results

  * `sum_toNat`, `dr_wrap`, `dr_b1`, `dr_b2`, `dr_b3`, `dr_b4`: the new capacity as the code computes it
  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Alloc.HandleError
import Rv64mcFaithful.ProofF.Alloc.GrowCommon
import Rv64mc.GenF.Link.Alloc.RawVec

namespace Rv64mc.ProofF.Alloc.DoReserve

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Grow
open Rv64mc.ProofF.Alloc.HandleError (HandleErrH)
open Rv64mc.GenF.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal (Link tmpl)

/-- `len + additional` without wrap. -/
theorem sum_toNat {a b : Word} (h : a ≤ a + b) : (a + b).toNat = b.toNat + a.toNat := by
  rw [BitVec.le_def, BitVec.toNat_add] at h
  rw [BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  omega

/-- `len + additional` wraps: the new capacity, in `Nat`, overflows. -/
theorem dr_wrap {a b : Word} {cap sz : Nat} (hsz : 0 < sz) (h : a + b < a) :
    GrowOvf (max (max (2 * cap) (b.toNat + a.toNat)) 4) 8 sz := by
  rw [BitVec.lt_def, BitVec.toNat_add] at h
  have := a.isLt; have := b.isLt
  have := Nat.le_mul_of_pos_left (max (max (2 * cap) (b.toNat + a.toNat)) 4) hsz
  unfold GrowOvf
  omega

/-- A buffer in use holds fewer than `2^62` elements. -/
theorem cap_lt {cap sz : Nat} (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz) : cap < 2 ^ 62 := by
  have := Nat.le_mul_of_pos_left cap hsz; omega

/-- The new capacity `2 cap`. -/
theorem dr_b1 {w s : Word} {cap sz n : Nat} (hw : w.toNat = cap) (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz)
    (hsn : s.toNat = n) (h1 : s < w <<< 1) (h2 : 4#64 < w <<< 1) :
    (w <<< 1).toNat = max (max (2 * cap) n) 4 ∧ cap ≤ (w <<< 1).toNat := by
  have := cap_lt hs hsz
  have hlt : w.toNat < 2 ^ 63 := by omega
  rw [BitVec.lt_def, toNat_shl1 hlt] at h1 h2
  rw [toNat_shl1 hlt]
  simp only [show (4#64 : Word).toNat = 4 from rfl] at h2
  omega

/-- The new capacity the minimum 4, above `2 cap`. -/
theorem dr_b2 {w s : Word} {cap sz n : Nat} (hw : w.toNat = cap) (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz)
    (hsn : s.toNat = n) (h1 : s < w <<< 1) (h2 : w <<< 1 ≤ 4#64) :
    (4#64 : Word).toNat = max (max (2 * cap) n) 4 ∧ cap ≤ (4#64 : Word).toNat := by
  have := cap_lt hs hsz
  have hlt : w.toNat < 2 ^ 63 := by omega
  rw [BitVec.lt_def, toNat_shl1 hlt] at h1
  rw [BitVec.le_def, toNat_shl1 hlt] at h2
  simp only [show (4#64 : Word).toNat = 4 from rfl] at h2 ⊢
  omega

/-- The new capacity `len + additional`. -/
theorem dr_b3 {w s : Word} {cap sz n : Nat} (hw : w.toNat = cap) (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz)
    (hsn : s.toNat = n) (h1 : w <<< 1 ≤ s) (h2 : 4#64 < s) :
    s.toNat = max (max (2 * cap) n) 4 ∧ cap ≤ s.toNat := by
  have := cap_lt hs hsz
  have hlt : w.toNat < 2 ^ 63 := by omega
  rw [BitVec.le_def, toNat_shl1 hlt] at h1
  rw [BitVec.lt_def] at h2
  simp only [show (4#64 : Word).toNat = 4 from rfl] at h2
  omega

/-- The new capacity the minimum 4, above `len + additional`. -/
theorem dr_b4 {w s : Word} {cap sz n : Nat} (hw : w.toNat = cap) (hs : sz * cap ≤ 0x78000000) (hsz : 0 < sz)
    (hsn : s.toNat = n) (h1 : w <<< 1 ≤ s) (h2 : s ≤ 4#64) :
    (4#64 : Word).toNat = max (max (2 * cap) n) 4 ∧ cap ≤ (4#64 : Word).toNat := by
  have := cap_lt hs hsz
  have hlt : w.toNat < 2 ^ 63 := by omega
  rw [BitVec.le_def, toNat_shl1 hlt] at h1
  rw [BitVec.le_def] at h2
  simp only [show (4#64 : Word).toNat = 4 from rfl] at h2 ⊢
  omega

-- measured between 600k and 800k (bisected); the executor over four capacity branches, 94 goals
set_option maxHeartbeats 1200000 in
set_option rv_sym.heap true in
/-- **`do_reserve_and_handle` is total**, with its 48 bytes of frame above `finish_grow`'s and `handle_error`'s. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needF needH : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnF : 48 + needF ≤ need) (hnH : 48 + needH ≤ need)
    (hF : FinishGrowSpecT env p L.finishGrow.idx needF) (hH : HandleErrH env p L.handleError.idx needH) :
    DoReserveSpecT env p i need := by
  intro hae h live
  have hF' := hF hae h live
  rv_autoTH hp stop [] with [hL] using [hF', hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hpre_21.winFacts
  all_goals have hA : AllocAt env.alloc m h live :=
              ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8⟩, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
  all_goals have hHd : HdrOk live (oldBlocks (hdrCap regs m) (hdrPtr regs m) (regs .x13).toNat) (regs .x2)
                (regs .x10).toNat := ⟨hpre_17, hpre_18⟩
  all_goals have hargs : GrowArgs 8 (regs .x13).toNat live regs m := ⟨hpre_15, hpre_16, hHd, hpre_19⟩
  all_goals have e8 := toNat_neg (t := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  all_goals have e16 := toNat_neg (t := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  all_goals have e24 := toNat_neg (t := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  all_goals have h0 : FrameW (Below env top) m (((m.setMem (top + 18446744073709551608#64) ret).setMem
                (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) :=
              (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                ⟨by omega, by omega⟩
  all_goals obtain ⟨hM, hcap, hptr, hszc⟩ := fg_pre hA hpre_21 hpre_2 (by omega) hargs h0
  all_goals obtain ⟨ex8, hw1, hw2, ha1, ha2⟩ := hdr_win hA hpre_21 (by omega) (hpre_2 ▸ hHd)
  · exact .inl (dr_wrap hpre_16 hc)
  · exact hw1
  · exact hw2
  · exact hM.2.1
  · exact hM.2.2.1
  · exact hM.2.2.2.1
  · exact hM.2.2.2.2.1
  · exact hM.2.2.2.2.2.1
  · exact hM.2.2.2.2.2.2
  · exact ⟨1, rfl⟩
  · have hn := dr_b1 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    rw [hcap]; exact hn.2
  · rw [hcap, hptr]; exact hpre_19
  · have hn := dr_b1 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    exact (fg_stop hcap hptr hn.1 rfl rfl hs).2
  · have hn := dr_b1 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (fg_err (r' := r2) (by omega) rfl hn.1 rfl rfl hret2_16 hc).2
  · have hn := dr_b1 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact .inl (fg_err (r' := r2) (by omega) rfl hn.1 rfl rfl hret2_16 hc).1
  · exact hw1
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret2_17]) hw1 (by decide)
  · exact hw2
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret2_17]) hw2 (by decide)
  · rw [Tactic.rf_get_x1, slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret2_14 (by omega) (by omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret2_14 (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret2_14 (by omega) (by omega),
        MachineState.getMem_setMem_eq]
  · have hn := dr_b1 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r2) (r'' := r2)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret2_14 hret2_16 hc hn.1).2
  · exact ha1
  · exact ha2
  · have hn := dr_b1 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r2) (r'' := r2)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret2_14 hret2_16 hc hn.1).1
  · exact hw2
  · exact hM.2.1
  · exact hM.2.2.1
  · exact hM.2.2.2.1
  · exact hM.2.2.2.2.1
  · exact hM.2.2.2.2.2.1
  · exact hM.2.2.2.2.2.2
  · exact ⟨1, rfl⟩
  · have hn := dr_b2 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    rw [hcap]; exact hn.2
  · rw [hcap, hptr]; exact hpre_19
  · have hn := dr_b2 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    exact (fg_stop hcap hptr hn.1 rfl rfl hs).2
  · have hn := dr_b2 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (fg_err (r' := r4) (by omega) rfl hn.1 rfl rfl hret4_16 hc).2
  · have hn := dr_b2 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact .inl (fg_err (r' := r4) (by omega) rfl hn.1 rfl rfl hret4_16 hc).1
  · exact hw1
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret4_17]) hw1 (by decide)
  · exact hw2
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret4_17]) hw2 (by decide)
  · rw [Tactic.rf_get_x1, slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret4_14 (by omega) (by omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret4_14 (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret4_14 (by omega) (by omega),
        MachineState.getMem_setMem_eq]
  · have hn := dr_b2 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r4) (r'' := r4)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret4_14 hret4_16 hc hn.1).2
  · exact ha1
  · exact ha2
  · have hn := dr_b2 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r4) (r'' := r4)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret4_14 hret4_16 hc hn.1).1
  · exact hw2
  · exact hM.2.1
  · exact hM.2.2.1
  · exact hM.2.2.2.1
  · exact hM.2.2.2.2.1
  · exact hM.2.2.2.2.2.1
  · exact hM.2.2.2.2.2.2
  · exact ⟨1, rfl⟩
  · have hn := dr_b3 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    rw [hcap]; exact hn.2
  · rw [hcap, hptr]; exact hpre_19
  · have hn := dr_b3 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    exact (fg_stop hcap hptr hn.1 rfl rfl hs).2
  · have hn := dr_b3 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (fg_err (r' := r6) (by omega) rfl hn.1 rfl rfl hret6_16 hc).2
  · have hn := dr_b3 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact .inl (fg_err (r' := r6) (by omega) rfl hn.1 rfl rfl hret6_16 hc).1
  · exact hw1
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret6_17]) hw1 (by decide)
  · exact hw2
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret6_17]) hw2 (by decide)
  · rw [Tactic.rf_get_x1, slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret6_14 (by omega) (by omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret6_14 (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret6_14 (by omega) (by omega),
        MachineState.getMem_setMem_eq]
  · have hn := dr_b3 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r6) (r'' := r6)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret6_14 hret6_16 hc hn.1).2
  · exact ha1
  · exact ha2
  · have hn := dr_b3 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r6) (r'' := r6)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret6_14 hret6_16 hc hn.1).1
  · exact hw2
  · exact hM.2.1
  · exact hM.2.2.1
  · exact hM.2.2.2.1
  · exact hM.2.2.2.2.1
  · exact hM.2.2.2.2.2.1
  · exact hM.2.2.2.2.2.2
  · exact ⟨1, rfl⟩
  · have hn := dr_b4 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    rw [hcap]; exact hn.2
  · rw [hcap, hptr]; exact hpre_19
  · have hn := dr_b4 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc
    exact (fg_stop hcap hptr hn.1 rfl rfl hs).2
  · have hn := dr_b4 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (fg_err (r' := r8) (by omega) rfl hn.1 rfl rfl hret8_16 hc).2
  · have hn := dr_b4 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact .inl (fg_err (r' := r8) (by omega) rfl hn.1 rfl rfl hret8_16 hc).1
  · exact hw1
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret8_17]) hw1 (by decide)
  · exact hw2
  · exact WindowsH.noCodeAt_of_code hpre_21 (by simp only [MachineState.code_setMem, hret8_17]) hw2 (by decide)
  · rw [Tactic.rf_get_x1, slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret8_14 (by omega) (by omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret8_14 (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [slot_keep hA hpre_21 hpre_2 (by omega) hHd rfl rfl hret8_14 (by omega) (by omega),
        MachineState.getMem_setMem_eq]
  · have hn := dr_b4 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r8) (r'' := r8)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret8_14 hret8_16 hc hn.1).2
  · exact ha1
  · exact ha2
  · have hn := dr_b4 hcap hszc hpre_16 (sum_toNat hc_1) hc_2 hc_3
    exact (grow_post (r' := r8) (r'' := r8)
      hA hpre_21 hpre_2 (by omega) hargs (by have := hn.2; rw [hn.1] at this; exact this) h0 rfl rfl hcap hptr
      hn.1 rfl rfl hret8_14 hret8_16 hc hn.1).1

open MachineChecked.RiscV.Lift GenF.Alloc.RawVec.RawVecInnerAny.Reserve in
/-- **`do_reserve_and_handle` of the faithful image is total**, from `finish_grow`'s and `handle_error`'s
contracts. -/
theorem total_image (env : EnvH) {need needF needH : Nat} (hnF : 48 + needF ≤ need) (hnH : 48 + needH ≤ need)
    (hF : FinishGrowSpecT env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecInner.FinishGrow needF)
    (hH : HandleErrH env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.HandleError needH) :
    DoReserveSpecT env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal
      need :=
  total DoReserveAndHandleGlobal.tmpl_eq DoReserveAndHandleGlobal.wf hnF hnH hF hH

end Rv64mc.ProofF.Alloc.DoReserve

/-- info: 'Rv64mc.ProofF.Alloc.DoReserve.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.DoReserve.total_image
