/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BBK

  **BK of `build_layout`** (`GBK`, labels 983 to 992): block `i`'s kappa, `kappas[stacked[i]]`, read (its bound
  check against `158` passed, so the panic at 1415 is not reached) and stored into the blocks' kappas' buffer; the
  next block, or `SO`.

  ## Main results

  * `gBK`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

set_option rv_sym.heap true in
theorem gBK : GBK := by
  intro V L need hO D i k1 k2 r M g lv hC
  obtain ⟨hi, bI, bB, hP, h8, hI, h18, h25, hBB, h11, h12, h13, h24, h19⟩ := hC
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
  have hnb : (stackedBlocksRust 158).length = nbk := rfl
  have hiS : i < (stackedBlocksRust 158).length := hnb ▸ hi
  set idx := (stackedBlocksRust 158)[i] with hidx
  have hidx158 : idx < 158 := tab_facts.2 _ (List.getElem_mem _)
  have hpc : nbk ≤ pcap nbk := (pcap_succ nbk (by omega)).1
  have hbl : (bks (kapE V.R0 V.m0 V.rows 6)).length = nbk := bks_length hKl
  have hkle := kapE_le hF
  have hv1 : M.getMem (r .x27 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 idx := bufU_get hI hiS
  have hv2 : M.getMem (r .x21 + BitVec.ofNat 64 (8 * idx)) =
      BitVec.ofNat 64 ((kapE V.R0 V.m0 V.rows 6)[idx]'(by omega)) := bufU_get hK (by omega)
  have hsh : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := shl3 _ (by omega)
  -- the accesses
  have hinI : ∀ c ∈ bI, c ∈ lv := fun c hc => (hin c (by simp [hc])).1
  have hinB : ∀ c ∈ bB, c ∈ lv := fun c hc => (hin c (by simp [hc])).1
  have hinK : ∀ c ∈ bK, c ∈ lv := fun c hc => (hin c (by simp [hc])).1
  have hcK : 158 ≤ capAfter 5 5 (List.map (fun x ↦ x.width) tablesRust) := by
    obtain ⟨_, _, h, -⟩ := hK; omega
  obtain ⟨-, a1w, a1a, -⟩ := buf_acc hWs hI hA hinI (t := 8 * i) (by omega)
  obtain ⟨-, a2w, a2a, -⟩ := buf_acc hWs hK hA hinK (t := 8 * idx) (by omega)
  obtain ⟨-, a3w, a3a, a3c, b, hbB, -, hbm⟩ := buf_acc hWs hBB hA hinB (t := 8 * i) (by omega)
  -- the state after the store, for both exits
  obtain ⟨v, hv⟩ : ∃ v, v = (kapE V.R0 V.m0 V.rows 6)[idx]'(by omega) := ⟨_, rfl⟩
  rw [← hv] at hv2
  have hvl : v < 2 ^ 64 := by have := hkle _ (List.getElem_mem (by omega : idx < _)); omega
  obtain ⟨e2, -⟩ := buf_acc hWs hBB hA hinB (t := 8 * i) (by omega)
  have hf : FrameW (fun x => b.Mem x.toNat) M (M.setMem (r .x26 + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) :=
    (FrameW.refl _ _).setMem hbm
  have hd' : (bI ++ bB).Pairwise Disj := (List.pairwise_append.1 hd).2.1
  have hI' := bufW_keep uEl_keep hI (bk_of_disj hd' hbB hf)
  have htk : List.take (i + 1) (bks (kapE V.R0 V.m0 V.rows 6)) =
      List.take i (bks (kapE V.R0 V.m0 V.rows 6)) ++ [v] := by
    rw [List.take_succ_eq_append_getElem (by omega), bks_get hKl, hv,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hBB' : BufW 8 UEl (M.setMem (r .x26 + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) (r .x26) nbk
      (List.take (i + 1) (bks (kapE V.R0 V.m0 V.rows 6))) bB := by
    rw [htk]
    refine bufW_push hBB (by simp; omega) (fun k hk eb he => ?_) ?_
    · have hk' : k < i := by simp at hk; omega
      obtain ⟨e1, -⟩ := buf_acc hWs hBB hA hinB (t := 8 * k) (by omega)
      refine ⟨he.1, ?_, he.2.2⟩
      rw [MachineState.getMem_setMem_ne (fun h => by have := congrArg BitVec.toNat h; omega)]
      exact he.2.1
    · refine ⟨hvl, ?_, rfl⟩
      rw [show (List.take i (bks (kapE V.R0 V.m0 V.rows 6))).length = i by simp; omega]
      exact MachineState.getMem_setMem_eq ..
  have hP' := fun (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = r .x20) (h21' : r' .x21 = r .x21)
      (h22' : r' .x22 = r .x22) => post1_store hCx hP (List.mem_append_right _ hbB) hbm (BitVec.ofNat 64 v) h2'
      h20' h21' h22'
  have hdec : BitVec.ofNat 64 (nbk - i) + 18446744073709551615#64 = BitVec.ofNat 64 (nbk - (i + 1)) := by
    rw [dec_ofNat (by omega) (by omega)]; congr 1
  have hR := And.intro h2 (And.intro h11 (And.intro h12 (And.intro h13 h22)))
  unfold At Frame.At
  rv_introT hR
  rv_symTH hp stop [2830, 1966, 1986]
  all_goals try exact a1w
  all_goals try exact a1a (by omega)
  all_goals try (rw [hv1, hsh]; first | exact a2w | exact a2a (by omega))
  all_goals try exact a3w
  all_goals try exact a3a (by omega)
  all_goals try exact a3c
  · -- the bound check fails: no panic
    rw [hv1, hKl] at hc
    exact absurd (ofNat_le_ofNat (by decide) (by omega) hc) (by omega)
  all_goals rw [hv1, hsh, hv2]
  · -- the next block
    have hi1 : i + 1 < nbk := by
      rcases Nat.lt_or_ge (i + 1) nbk with h | h
      · exact h
      · exact absurd (by rw [hdec, show nbk - (i + 1) = 0 by omega]) hc
    refine k1 hi1 _ _ g lv ⟨hi1, bI, bB, hP' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm), (Tactic.rf_get_x8 ..).trans h8, hI', (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x25 ..).trans h25, hBB', ?_, ?_, (Tactic.rf_get_x13 ..).trans hdec,
      (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x19 ..).trans h19⟩
    · rw [Tactic.rf_get_x11 .., Tactic.rf_get_x27 .., addN]; rfl
    · rw [Tactic.rf_get_x12 .., Tactic.rf_get_x26 .., addN]; rfl
  · -- the last block
    have hi1 : i + 1 = nbk := by
      rw [hdec] at hc; have := ofNat_eq_zero (by omega) hc; omega
    have hfull : List.take (i + 1) (bks (kapE V.R0 V.m0 V.rows 6)) = bks (kapE V.R0 V.m0 V.rows 6) :=
      List.take_of_length_le (by omega)
    rw [hfull] at hBB'
    exact k2 hi1 _ _ g lv ⟨bI, bB, hP' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm), (Tactic.rf_get_x8 ..).trans h8, hI', (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x25 ..).trans h25, hBB', (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x19 ..).trans h19⟩

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gBK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gBK
