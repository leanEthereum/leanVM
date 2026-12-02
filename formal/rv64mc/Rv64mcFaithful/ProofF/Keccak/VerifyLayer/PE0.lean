/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE0

  **V-E0 of `verify_layer`, the product's check failed** (`GE0`, labels 1193 to 1214): `Err(KeccakProduct)` written
  to the result's slot, the segments' buffer freed where it has a block, then the product's free (the ladder's last
  step, 1561) or, for an empty product, the epilogue (1572).

  ## Main results

  * `gE0_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PErr
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PEpi

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- The result's slot after `Err(KeccakProduct)`'s two stores. -/
abbrev errSlot (M : MachineState) (res : Word) : MachineState :=
  (M.setMem res 18446744073709551615#64).setMem (res + 8#64) 22#64

/-- **The two stores keep `Base`** and leave the niche in the slot's first word, the frame's words as they were. -/
theorem errSlot_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M : MachineState} (hB : Base V bs spent r M)
    (h2 : r' .x2 = V.sp) :
    Base V bs spent r' (errSlot M V.res) ∧ (errSlot M V.res).getMem V.res = 0xffffffffffffffff#64 ∧
      ∀ off, off < 0x4e0 → (errSlot M V.res).getMem (V.sl off) = M.getMem (V.sl off) := by
  obtain ⟨-, ⟨-, hle, hhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  have hle' : V.top.toNat ≤ V.res.toNat := hle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hhi
  have hfrm := hO.frame
  have e8 : (V.res + 8#64).toNat = V.res.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨base_slot hO (base_slot hO hB le_rfl (by omega) h2) (by omega) (by omega) h2, ?_, fun off ho => ?_⟩
  · rw [MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [e8] at this; omega, MachineState.getMem_setMem_eq]
  · have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
    rw [MachineState.getMem_setMem_ne fun e => by
        have := congrArg BitVec.toNat e; rw [e8] at this; omega,
      MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; omega]

/-- The segments' buffer at capacity zero owns nothing. -/
theorem bs_nil {V : Ent} {M : MachineState} {scap : Nat} {sptr : Word} {bS : List Hole}
    (h2b0 : M.getMem (V.sl 688) = BitVec.ofNat 64 scap) (hbuf : BufH sptr (16 * scap) bS)
    (hc : M.getMem (V.sp + 688#64) = 0#64) (hlt : scap < 2 ^ 64 := by omega) : bS = [] := by
  have e := congrArg BitVec.toNat ((show M.getMem (V.sp + 688#64) = _ from h2b0).symm.trans hc)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at e
  rcases hbuf with ⟨-, h⟩ | ⟨hpos, -⟩
  · exact h
  · simp only [show scap = 0 by simpa using e] at hpos; omega

/-- The segments' buffer at a capacity other than zero owns its one block. -/
theorem bs_one {V : Ent} {M : MachineState} {scap : Nat} {sptr : Word} {bS : List Hole}
    (h2b0 : M.getMem (V.sl 688) = BitVec.ofNat 64 scap) (hbuf : BufH sptr (16 * scap) bS)
    (hc : ¬ M.getMem (V.sp + 688#64) = 0#64) :
    ∃ blk, bS = [blk] ∧ blk.addr = sptr.toNat ∧ blk.size = alignSize (16 * scap) := by
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
  · exact absurd (by rw [show M.getMem (V.sp + 688#64) = _ from h2b0, show scap = 0 by omega]) hc
  · exact ⟨b, h1, h2, h3⟩

set_option rv_sym.heap true in
theorem gE0_proof : GE0 := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hB, -, hIo, hne⟩ := hC
  obtain ⟨hPr, hS1, hck, ⟨scap, h2b0, hEB⟩, h210, -⟩ := id hIo
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ bS) ++ V.live)
    ⟨sptr.toNat, alignSize (16 * scap)⟩
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hAl : L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo = 0xa0002008#64 := hL.d_ALLOCATOR_2.trans hO.hDA2
  obtain ⟨-, ⟨hra, hrle, hrhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hrle
  simp only [GenF.Layouts.ResultKeccakClaim.byteSize] at hrhi
  have h48 : M.getMem (V.sp + 72#64) = V.res := hS1.2.1
  have hMod := errSt_check1 hPr hck hne
  obtain ⟨hB1, hres1, hsl1⟩ := errSlot_facts hO hB (r' := fun _ => V.sp) rfl
  have hra' : V.res.toNat % 8 = 0 := hra
  have hle' : V.top.toNat ≤ V.res.toNat := hrle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hrhi
  have e8 : (V.res + 8#64).toNat = V.res.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwin0 : inWindow V.res 8 = true := by rw [inWindow_iff]; omega
  have hwin8 : inWindow (V.res + 8#64) 8 = true := by rw [inWindow_iff, e8]; omega
  -- the slot's words, as the stores leave them, read below the frame's top
  have hlow : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → (errSlot M V.res).getMem a = M.getMem a :=
    fun a ha => by
      rw [MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; rw [e8] at this; omega,
        MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; omega]
  have hat1 : AllocAt V.env.alloc (errSlot M V.res) g ((bP ++ bS) ++ V.live) :=
    Drop.VecVecForm.allocAt_above hat hlow
  obtain ⟨hbufP, hleP, hltP, -⟩ := hPr.2.2
  simp only [GenF.Layouts.E.byteSize] at hltP
  obtain ⟨hbuf, hle, hlt, -⟩ := hEB
  simp only [GenF.Layouts.E.byteSize] at hlt
  have hp0 : ∀ x : Word, x = BitVec.ofNat 64 pcap → x = 0#64 → bP = [] := fun x hx h0 => by
    rw [hx] at h0
    have e := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pcap < 2 ^ 64 by omega)] at e
    rcases hbufP with ⟨-, h⟩ | ⟨hpos, -⟩
    · exact h
    · simp only [GenF.Layouts.E.byteSize, show pcap = 0 by simpa using e] at hpos; omega
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [3122, 3144] with [hL, hnD] using [hFree]
  all_goals simp only [h48] at *
  -- `segments` empty: nothing to free, then the product's test
  · have hb0 : bS = [] := bs_nil h2b0 hbuf hc_1
    subst hb0
    rw [List.append_nil] at hB1
    exact hk1 _ _ ⟨bP, _, ⟨hMod.1, hMod.2, ⟨rfl, hB1.2⟩, hres1⟩, fun h => absurd rfl h, pcap, bP,
      hS1.2.2.2.2.2.1, by rw [show M.getMem (V.sp + 88#64) = pptr from hS1.2.2.2.2.2.2.1]; exact hbufP,
      rfl, fun e => hc (by rw [show M.getMem (V.sp + 80#64) = _ from hS1.2.2.2.2.2.1, e])⟩
  · have hb0 : bS = [] := bs_nil h2b0 hbuf hc_1
    have hp00 : bP = [] := hp0 _ hS1.2.2.2.2.2.1 hc
    subst hb0 hp00
    exact hk2 _ _ (c1572_of_err ⟨hMod.1, hMod.2, ⟨rfl, hB1.2⟩, hres1⟩)
  · exact hB1.2.2.2.1
  -- the free's precondition
  · obtain ⟨blk, rfl, hba, hbsz⟩ := bs_one h2b0 hbuf hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    refine Drop.VecVecForm.freePre_intro hat1 (by simp) ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hAl]; rfl
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [show M.getMem (V.sp + 528#64) = sptr from h210]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show M.getMem (V.sp + 688#64) = _ from h2b0,
        BitVec.toNat_ofNat]; exact congrArg alignSize (by omega)
  -- the segments freed: the product's test
  all_goals
    obtain ⟨blk, rfl, hba, hbsz⟩ := bs_one h2b0 hbuf hc_1
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat1
      (b := ⟨sptr.toNat, alignSize (16 * scap)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hAl, hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
          rw [show M.getMem (V.sp + 528#64) = sptr from h210])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show M.getMem (V.sp + 688#64) = _ from h2b0,
            BitVec.toNat_ofNat]; exact congrArg alignSize (by omega))
      hret1_14 hret1_16 (a := L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo) (by rw [hAl, hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo)
        (m1.getMem (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo) - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      rw [hAl]; show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    have hB2 := base_free hO hB1 (List.mem_append_right _ (List.mem_singleton_self _)) hat1 hhi hd hA4 hF4 hS2
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
    rw [List.erase_append_right _ (fun h => by
        simp [List.nodup_append] at hnd; exact hnd.2 _ h rfl), List.erase_cons_head, List.append_nil] at hB2
    have hss := V.env.stat_le_stack
    rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
    have hkeep : ∀ a : Word, V.top.toNat ≤ a.toNat → (m1.setMem (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo)
        (m1.getMem (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo) - r1 .x11)).getMem a =
        (errSlot M V.res).getMem a := fun a ha => hF4 a fun hw => by
      rcases stepW_img hO hw with h | h | h <;> omega
    have hres2 := (hkeep V.res hle').trans hres1
    have hfs : ∀ off, off < 0x4e0 → (m1.setMem (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo)
        (m1.getMem (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo) - r1 .x11)).getMem (V.sl off) = M.getMem (V.sl off) :=
      fun off ho => by
        have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
        rw [hF4 _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega]
        exact hsl1 off ho
    have hm1 : m1.getMem (V.sp + 80#64) = BitVec.ofNat 64 pcap := by
      have t : (V.sl 0x50).toNat = V.top.toNat - 0x4e0 + 0x50 := sl_toNat hO (by decide)
      have h := hfs 0x50 (by decide)
      rw [MachineState.getMem_setMem_ne fun e => by
        have e' := congrArg BitVec.toNat e
        rw [hAl, show (0xa0002008#64 : Word).toNat = 2684362760 from rfl] at e'
        omega] at h
      exact h.trans hS1.2.2.2.2.2.1
  · exact hk1 _ _ ⟨bP, _, ⟨hMod.1, hMod.2, ⟨rfl, hB2.2⟩, hres2⟩, fun h => absurd rfl h, pcap, bP, hm1,
      by rw [show M.getMem (V.sp + 88#64) = pptr from hS1.2.2.2.2.2.2.1]; exact hbufP,
      rfl, fun e => hc (by rw [hm1, e])⟩
  · have hp00 : bP = [] := hp0 _ hm1 hc
    subst hp00
    exact hk2 _ _ (c1572_of_err ⟨hMod.1, hMod.2, ⟨rfl, hB2.2⟩, hres2⟩)

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gE0_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gE0_proof
