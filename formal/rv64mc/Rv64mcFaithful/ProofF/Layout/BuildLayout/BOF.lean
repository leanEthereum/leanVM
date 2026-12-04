/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BOF

  **OF of `build_layout`** (`GOF`, labels 1059 to 1075): block `i`'s column, `stacked[i]`, read (its bound check
  against `158` passed, so the panic at 1420 is not reached), and `stack_offsets`' offset `i` stored as `Some` into
  the offsets' buffer at that column; the next block, or `FR`.

  ## Main results

  * `gOF`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

set_option maxHeartbeats 280000 in
set_option rv_sym.heap true in
theorem gOF : GOF := by
  intro V L need hO D i k1 k2 r M g lv hC
  obtain ⟨hi, bI, bB, bS, bO, hP, h8, hI, h18, h25, hBB, h24, ⟨cs, hcs, h9, hS⟩, h0e0, h0d0, h23, h0d8, hO', h0e8,
    h11, h13, h15, h12⟩ := hC
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP
  obtain ⟨hd, hin⟩ := post0_blocks hP0
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, -⟩ := id hP0
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.sp M := hCx.winSp hB.code
  -- the Model's values
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have hn94 := nbk_val
  have hiS : i < (stackedBlocksRust 158).length := sb_length ▸ hi
  set idx := (stackedBlocksRust 158)[i] with hidx
  have hidx158 : idx < 158 := tab_facts.2 _ (List.getElem_mem _)
  have hpc : nbk ≤ pcap nbk := (pcap_succ nbk (by omega)).1
  have hsl : (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1.length = nbk := by
    rw [stackOffsetsRust_length, bks_length hKl]
  have hv1 : M.getMem (r .x27 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 idx := bufU_get hI hiS
  have hiO : i < (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1.length := lt_of_lt_of_eq hi hsl.symm
  have hv2 : M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i)) =
      (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1[i] := by
    obtain ⟨eb, he, -⟩ := bufW_get hS hiO; exact he.1
  have hsh : BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (16 * idx) := shl4 _ (by omega)
  -- the accesses
  have hinI : ∀ c ∈ bI, c ∈ lv := fun c hc => (hin c (by simp [hc])).1
  have hinS : ∀ c ∈ bS, c ∈ lv := fun c hc => (hin c (by simp [hc])).1
  have hinO : ∀ c ∈ bO, c ∈ lv := fun c hc => (hin c (by simp [hc])).1
  obtain ⟨-, a1w, a1a, -⟩ := buf_acc hWs hI hA hinI (t := 8 * i) (by omega)
  obtain ⟨-, a2w, a2a, -⟩ := buf_acc hWs hS hA hinS (t := 8 * i) (by omega)
  obtain ⟨e3, a3w, a3a, a3c, b3, hb3, -, hbm3⟩ := buf_acc hWs hO' hA hinO (t := 16 * idx) (by omega)
  obtain ⟨e4, a4w, a4a, a4c, b4, hb4, -, hbm4⟩ := buf_acc hWs hO' hA hinO (t := 16 * idx + 8) (by omega)
  -- the two stores, for both exits
  have hadr : r .x27 + BitVec.ofNat 64 (8 + 8 * i) + 18446744073709551608#64 = r .x27 + BitVec.ofNat 64 (8 * i) := by
    rw [show (18446744073709551608#64) = BitVec.ofNat 64 18446744073709551608 from rfl, addN]
    refine congrArg (r .x27 + ·) (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_ofNat]; omega
  have hadr2 : r .x19 + BitVec.ofNat 64 (16 * idx) + 8#64 = r .x19 + BitVec.ofNat 64 (16 * idx + 8) := addN _ _ 8
  have hne : (r .x19 + BitVec.ofNat 64 (16 * idx + 8)) ≠ (r .x19 + BitVec.ofNat 64 (16 * idx)) := fun h => by
    have := congrArg BitVec.toNat h; omega
  have hf1 : FrameW (fun x => b3.Mem x.toNat) M (M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64) :=
    (FrameW.refl _ _).setMem hbm3
  have hf2 : FrameW (fun x => b4.Mem x.toNat) (M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64)
      ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64).setMem (r .x19 + BitVec.ofNat 64 (16 * idx + 8))
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i)))) := (FrameW.refl _ _).setMem hbm4
  have hd' : (bI ++ bB ++ bS ++ bO).Pairwise Disj := (List.pairwise_append.1 hd).2.1
  have hbkX : ∀ X, (∀ c ∈ X, c ∈ bI ++ bB ++ bS) → Multilinear.ExtendClaims.BK M
      ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64).setMem (r .x19 + BitVec.ofNat 64 (16 * idx + 8))
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i)))) X :=
    fun X hX y ⟨c, hc, hm⟩ => (bk_of_disj hd' hb4 hf2 y ⟨c, hX c hc, hm⟩).trans
      (bk_of_disj hd' hb3 hf1 y ⟨c, hX c hc, hm⟩)
  have hsk : ∀ o, o < 0x240 →
      ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64).setMem (r .x19 + BitVec.ofNat 64 (16 * idx + 8))
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i)))).getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o ho => (slot_keepB hCx hA (hinO _ hb4) hf2 ho).trans (slot_keepB hCx hA (hinO _ hb3) hf1 ho)
  have hI' := bufW_keep uEl_keep hI (hbkX bI fun c hc => by simp [hc])
  have hBB' := bufW_keep uEl_keep hBB (hbkX bB fun c hc => by simp [hc])
  have hS' : BufW 8 (fun M a w eb => M.getMem a = w ∧ eb = [])
      ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64).setMem (r .x19 + BitVec.ofNat 64 (16 * idx + 8))
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i))))
      (((M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64).setMem (r .x19 + BitVec.ofNat 64 (16 * idx + 8))
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i)))).getMem (sl V.sp 200))
      cs (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1 bS := by
    rw [hsk 200 (by decide)]; exact bufW_keep wEl_keep hS (hbkX bS fun c hc => by simp [hc])
  have hol : (ofs (kapE V.R0 V.m0 V.rows 6) i).length = 158 := by rw [ofs_length, hKl]
  have hO2 : BufW 16 OEl
      ((M.setMem (r .x19 + BitVec.ofNat 64 (16 * idx)) 1#64).setMem (r .x19 + BitVec.ofNat 64 (16 * idx + 8))
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i))))
      (r .x19) 158 (ofs (kapE V.R0 V.m0 V.rows 6) (i + 1)) bO := by
    rw [ofs_succ hKl hi, ← hv2]
    refine bufW_set hO' (by omega) (fun j hj eb hji he => ?_) (fun eb he => ⟨he.1, ?_, ?_⟩)
    · obtain ⟨ej, -⟩ := buf_acc hWs hO' hA hinO (t := 16 * j) (by omega)
      obtain ⟨-, -, -, -, hw19, -⟩ := hO'
      refine oEl_keep _ _ _ _ _ he (by omega) (fun y h1 h2 => ?_)
        (fun y ⟨c, hc, _⟩ => by rw [he.1] at hc; simp at hc)
      have n1 : y ≠ (r .x19 + BitVec.ofNat 64 (16 * idx)) := fun h => by subst h; omega
      have n2 : y ≠ (r .x19 + BitVec.ofNat 64 (16 * idx + 8)) := fun h => by subst h; omega
      rw [MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n1]
    · rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    · rw [hadr2, MachineState.getMem_setMem_eq]
  have hP' := fun (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = r .x20) (h21' : r' .x21 = r .x21)
      (h22' : r' .x22 = r .x22) => post1_store hCx (post1_store hCx hP (List.mem_append_right _ hb3) hbm3 1#64
      h2 rfl rfl rfl) (List.mem_append_right _ hb4) hbm4
      (M.getMem (M.getMem (sl V.sp 200) + BitVec.ofNat 64 (8 * i))) h2' h20' h21' h22'
  have hR := And.intro h2 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h15 h22))))
  unfold At Frame.At
  rv_introT hR
  rv_symTH hp stop [2840, 2152, 2118]
  all_goals try rw [hadr]
  all_goals try exact a1w
  all_goals try exact a1a (by omega)
  all_goals try exact a2w
  all_goals try exact a2a (by omega)
  all_goals try rw [hv1, hsh]
  all_goals try rw [hadr2]
  all_goals try exact a3w
  all_goals try exact a3a (by omega)
  all_goals try exact a3c
  all_goals try exact a4w
  all_goals try exact a4a (by omega)
  all_goals try exact a4c
  · -- the bound check fails: no panic
    rw [hadr, hv1, hKl] at hc
    exact absurd (ofNat_le_ofNat (by decide) (by omega) hc) (by omega)
  · -- the last block, at the cursors' end
    have hi1 : i + 1 = nbk := by
      rw [h18] at hc; have := add_ofNat_inj (by omega) (by omega) hc; omega
    exact k2 hi1 _ _ g lv ⟨bI, bB, bS, bO, hP' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm), (Tactic.rf_get_x8 ..).trans h8, hI', (Tactic.rf_get_x25 ..).trans h25,
      hBB', (Tactic.rf_get_x24 ..).trans h24, ⟨cs, hcs, (Tactic.rf_get_x9 ..).trans h9, hS'⟩,
      (hsk 224 (by decide)).trans h0e0, (hsk 208 (by decide)).trans h0d0, (Tactic.rf_get_x23 ..).trans h23,
      (hsk 216 (by decide)).trans (h0d8.trans (Tactic.rf_get_x23 ..).symm), hi1 ▸ hO2, (hsk 232 (by decide)).trans h0e8⟩
  · -- the next block
    have hi1 : i + 1 < nbk := by
      rcases Nat.lt_or_ge (i + 1) nbk with h | h
      · exact h
      · exact absurd (by rw [h18, show 8 * nbk = 8 + 8 * i by omega]) hc_2
    refine k1 hi1 _ _ g lv ⟨hi1, bI, bB, bS, bO, hP' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans h22.symm), (Tactic.rf_get_x8 ..).trans h8, hI',
      (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x25 ..).trans h25, hBB', (Tactic.rf_get_x24 ..).trans h24,
      ⟨cs, hcs, (Tactic.rf_get_x9 ..).trans h9, hS'⟩, (hsk 224 (by decide)).trans h0e0,
      (hsk 208 (by decide)).trans h0d0, (Tactic.rf_get_x23 ..).trans h23,
      (hsk 216 (by decide)).trans (h0d8.trans (Tactic.rf_get_x23 ..).symm), hO2, (hsk 232 (by decide)).trans h0e8,
      ?_, ?_, ?_, Tactic.rf_get_x12 ..⟩
    · rw [Tactic.rf_get_x11 .., addN]; rfl
    · rw [Tactic.rf_get_x13 .., hsk 200 (by decide), addN]; rfl
    · rw [Tactic.rf_get_x15 .., sub8_ofNat (by omega) (by omega),
        show 8 * (nbk - i) - 8 - 8 = 8 * (nbk - (i + 1)) - 8 by omega]
  · -- the last block, by the count
    have hi1 : i + 1 = nbk := by have := ofNat_eq_zero (by omega) hc; omega
    exact k2 hi1 _ _ g lv ⟨bI, bB, bS, bO, hP' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm), (Tactic.rf_get_x8 ..).trans h8, hI', (Tactic.rf_get_x25 ..).trans h25,
      hBB', (Tactic.rf_get_x24 ..).trans h24, ⟨cs, hcs, (Tactic.rf_get_x9 ..).trans h9, hS'⟩,
      (hsk 224 (by decide)).trans h0e0, (hsk 208 (by decide)).trans h0d0, (Tactic.rf_get_x23 ..).trans h23,
      (hsk 216 (by decide)).trans (h0d8.trans (Tactic.rf_get_x23 ..).symm), hi1 ▸ hO2, (hsk 232 (by decide)).trans h0e8⟩

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gOF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gOF
