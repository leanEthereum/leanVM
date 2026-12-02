/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PLadder

  **The error paths' shared ladder** (`GL3`, `GL2`, `GL1`, labels 1519 to 1560): `local`, the point, `equalities`
  and `mu` freed in turn, each where it has a block (`errSt_free`), down to the product's free or the epilogue.

  ## Main results

  * `gL3_proof`, `gL2_proof`, `gL1_mu`, `gL1_proof`, `gL0_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PErr
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PEpi

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- A buffer of `16 x` bytes: none where `x` is zero, else its one block. -/
theorem buf16 {p x : Word} {bl : List Hole} (h : BufH p (16 * x.toNat) bl) :
    (x = 0#64 ∧ bl = []) ∨ (x ≠ 0#64 ∧ ∃ blk : Hole, bl = [blk] ∧ blk.addr = p.toNat ∧
      blk.size = alignSize (16 * x.toNat)) := by
  rcases h with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, ha, hs⟩
  · exact .inl ⟨BitVec.eq_of_toNat_eq (by simp; omega), rfl⟩
  · exact .inr ⟨fun e => by rw [e] at hpos; simp at hpos, b, rfl, ha, hs⟩

/-- `x << 4` is `16 x` where the block of `alignSize (16 x)` bytes is in the image's heap. -/
theorem shl4_blk {x : Word} {sz : Nat} (hs : sz = alignSize (16 * x.toNat)) (hb : sz ≤ 0x78000000) :
    (x <<< 4).toNat = 16 * x.toNat := by
  have := le_alignSize (16 * x.toNat)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

set_option rv_sym.heap true in
theorem gL3_proof : GL3 := by
  intro V L need r M hO hC hk
  obtain ⟨bs, spent, hE, h89, pcap, bP, h18, hbP, bM, bE, bPt, bL, hmu, heq, h19, hbPt, hbL, rfl⟩ := hC
  obtain ⟨h8, h9⟩ := h89 (by decide)
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hE.2.2.1.2.2.2.2.2
  have hB := hE.2.2.1
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ bM ++ bE ++ bPt ++ bL) ++ V.live)
    ⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (r .x20).toNat)⟩
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3058] with [hL, hnD] using [hFree]
  -- `local` empty: nothing to free
  · rcases buf16 hbL with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [List.append_nil] at hE
      exact hk _ _ ⟨bP ++ bM ++ bE ++ bPt, spent, ⟨hE.1, hE.2.1, ⟨rfl, hE.2.2.1.2⟩, hE.2.2.2⟩,
        fun _ => ⟨rfl, rfl⟩, pcap, bP, h18, hbP, bM, bE, bPt, hmu, heq, h19, hbPt, rfl⟩
    · exact absurd hc h0
  · exact hB.2.2.2.1
  -- the free's precondition
  · rcases buf16 hbL with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
    refine Drop.VecVecForm.freePre_intro hat (by simp) ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [shl4_blk rfl (by omega)]
  -- `local` freed
  · rcases buf16 hbL with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hmem : (⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (r .x20).toNat)⟩ : Hole) ∈
        bP ++ bM ++ bE ++ bPt ++ [⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (r .x20).toNat)⟩] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ hmem)
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat
      (b := ⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (r .x20).toNat)⟩) (List.mem_append_left _ hmem)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [shl4_blk rfl (by omega)])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    obtain ⟨hE2, hsl2⟩ := errSt_free hO hE hmem hat hhi hd hA4 hF4 hS2
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
    rw [List.erase_append_right _ (fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl),
      List.erase_cons_head, List.append_nil] at hE2
    obtain ⟨mptr, hm38, hbM⟩ := hmu
    obtain ⟨eptr, he210, hbE⟩ := heq
    exact hk _ _ ⟨bP ++ bM ++ bE ++ bPt, spent, ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩,
      fun _ => ⟨rfl, rfl⟩, pcap, bP, h18, hbP, bM, bE, bPt,
      ⟨mptr, (hsl2 0x38 (by decide)).trans hm38, hbM⟩, ⟨eptr, (hsl2 0x210 (by decide)).trans he210, hbE⟩,
      h19, hbPt, rfl⟩

set_option rv_sym.heap true in
theorem gL2_proof : GL2 := by
  intro V L need r M hO hC hk
  obtain ⟨bs, spent, hE, h89, pcap, bP, h18, hbP, bM, bE, bPt, hmu, heq, h19, hbPt, rfl⟩ := hC
  obtain ⟨h8, h9⟩ := h89 (by decide)
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hE.2.2.1.2.2.2.2.2
  have hB := hE.2.2.1
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ bM ++ bE ++ bPt) ++ V.live)
    ⟨(r .x24).toNat, alignSize (16 * (r .x23).toNat)⟩
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3078] with [hL, hnD] using [hFree]
  -- the point empty: nothing to free
  · rcases buf16 hbPt with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [List.append_nil] at hE
      exact hk _ _ ⟨bP ++ bM ++ bE, spent, ⟨hE.1, hE.2.1, ⟨rfl, hE.2.2.1.2⟩, hE.2.2.2⟩,
        fun _ => ⟨rfl, rfl⟩, pcap, bP, h18, hbP, bM, bE, hmu, heq, h19, rfl⟩
    · exact absurd hc h0
  · exact hB.2.2.2.1
  -- the free's precondition
  · rcases buf16 hbPt with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
    refine Drop.VecVecForm.freePre_intro hat (by simp) ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [shl4_blk rfl (by omega)]
  -- the point freed
  · rcases buf16 hbPt with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hmem : (⟨(r .x24).toNat, alignSize (16 * (r .x23).toNat)⟩ : Hole) ∈
        bP ++ bM ++ bE ++ [⟨(r .x24).toNat, alignSize (16 * (r .x23).toNat)⟩] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ hmem)
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat
      (b := ⟨(r .x24).toNat, alignSize (16 * (r .x23).toNat)⟩) (List.mem_append_left _ hmem)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [shl4_blk rfl (by omega)])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    obtain ⟨hE2, hsl2⟩ := errSt_free hO hE hmem hat hhi hd hA4 hF4 hS2
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
    rw [List.erase_append_right _ (fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl),
      List.erase_cons_head, List.append_nil] at hE2
    obtain ⟨mptr, hm38, hbM⟩ := hmu
    obtain ⟨eptr, he210, hbE⟩ := heq
    exact hk _ _ ⟨bP ++ bM ++ bE, spent, ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩,
      fun _ => ⟨rfl, rfl⟩, pcap, bP, h18, hbP, bM, bE,
      ⟨mptr, (hsl2 0x38 (by decide)).trans hm38, hbM⟩, ⟨eptr, (hsl2 0x210 (by decide)).trans he210, hbE⟩,
      h19, rfl⟩

set_option rv_sym.heap true in
theorem gL0_proof : GL0 := by
  intro V L need r M hO hC hk
  obtain ⟨bs, spent, hE, -, pcap, bP, h18, hbP, hbsP, hp0⟩ := hC
  rw [hbsP] at hE
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hE.2.2.1.2.2.2.2.2
  have hB := hE.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hAl : L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo = 0xa0002008#64 := hL.d_ALLOCATOR_3.trans hO.hDA3
  rcases hbP with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · omega
  obtain ⟨ba, bsz⟩ := blk
  simp only at hba hbsz
  subst hba hbsz
  have hk' := hat.1.2.2.1.block ⟨(r .x22).toNat, alignSize (16 * pcap)⟩ (by simp)
  have htp := hat.1.2.1
  rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
  have hl16 := le_alignSize (16 * pcap)
  have h18n : (r .x18).toNat = pcap := by rw [h18, BitVec.toNat_ofNat]; omega
  have hsz : alignSize ((r .x18 <<< 4).toNat) = alignSize (16 * pcap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h18n, show pcap * 2 ^ 4 % 2 ^ 64 = 16 * pcap by omega]
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ([⟨(r .x22).toNat, alignSize (16 * pcap)⟩] ++ V.live)
    ⟨(r .x22).toNat, alignSize (16 * pcap)⟩
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [3144] with [hL, hnD] using [hFree]
  · exact hB.2.2.2.1
  · refine Drop.VecVecForm.freePre_intro (b := ⟨(r .x22).toNat, alignSize (16 * pcap)⟩) hat (by simp) ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hAl]; rfl
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hsz
  · have hmem : (⟨(r .x22).toNat, alignSize (16 * pcap)⟩ : Hole) ∈ [⟨(r .x22).toNat, alignSize (16 * pcap)⟩] :=
      List.mem_singleton_self _
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat
      (b := ⟨(r .x22).toNat, alignSize (16 * pcap)⟩) (List.mem_append_left _ hmem)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hAl, hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hsz)
      hret1_14 hret1_16 (a := L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo) (by rw [hAl, hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem (L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo)
        (m1.getMem (L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo) - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      rw [hAl]; show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    obtain ⟨hE2, -⟩ := errSt_free hO hE hmem hat hhi hd hA4 hF4 hS2
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
    rw [List.erase_cons_head] at hE2
    exact hk _ _ (c1572_of_err ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩)

set_option rv_sym.heap true in
/-- **`mu`'s free and the product's test** (labels 1551 to 1560): from the error state with the product and `mu`
left, to the product's free (1561) or the epilogue (1572). -/
theorem gL1_mu {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {r : Reg → Word} {M : MachineState} {bP bM : List Hole} {spent pcap : Nat}
    (hE : ErrSt V (bP ++ bM) spent r M) (h8 : r .x8 = 0xa0002008#64) (h9 : r .x9 = 0xa0002010#64)
    (h18 : r .x18 = BitVec.ofNat 64 pcap) (hbP : BufH (r .x22) (16 * pcap) bP)
    (hmu : ∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM)
    (hk1 : ∀ r' M', C1561 V r' M' → At V 3122 r' M') (hk2 : ∀ r' M', C1572 V r' M' → At V 3144 r' M') :
    At V 3102 r M := by
  obtain ⟨mptr, hm38, hbM⟩ := hmu
  rcases hbM with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · omega
  obtain ⟨ba, bsz⟩ := blk
  simp only at hba hbsz
  subst hba hbsz
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hE.2.2.1.2.2.2.2.2
  have hB := hE.2.2.1
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ [⟨mptr.toNat, alignSize 256⟩]) ++ V.live)
    ⟨mptr.toNat, alignSize 256⟩
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hmem : (⟨mptr.toNat, alignSize 256⟩ : Hole) ∈ bP ++ [⟨mptr.toNat, alignSize 256⟩] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3122, 3144] with [hL, hnD] using [hFree]
  · exact hB.2.2.2.1
  · refine Drop.VecVecForm.freePre_intro (b := ⟨mptr.toNat, alignSize 256⟩) hat (by simp) ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [show M.getMem (V.sp + 56#64) = mptr from hm38]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  all_goals
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat
      (b := ⟨mptr.toNat, alignSize 256⟩) (List.mem_append_left _ hmem)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
          rw [show M.getMem (V.sp + 56#64) = mptr from hm38])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    obtain ⟨hE2, -⟩ := errSt_free hO hE hmem hat hhi hd hA4 hF4 hS2
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
    rw [List.erase_append_right _ (fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl),
      List.erase_cons_head, List.append_nil] at hE2
  · have hp0 : bP = [] := by
      rcases hbP with ⟨-, h⟩ | ⟨hpos, blk, rfl, hba, hbsz⟩
      · exact h
      · obtain ⟨ba, bsz⟩ := blk
        simp only at hba hbsz
        subst hbsz
        have hk' := hat.1.2.2.1.block ⟨ba, alignSize (16 * pcap)⟩ (by simp)
        have htp := hat.1.2.1
        rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
        have := le_alignSize (16 * pcap)
        rw [h18] at hc
        have e := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat] at e; simp at e; omega
    subst hp0
    exact hk2 _ _ (c1572_of_err ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩)
  · exact hk1 _ _ ⟨bP, spent, ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩, fun h => absurd rfl h, pcap, bP,
      h18, hbP, rfl, fun e => hc (by rw [h18, e])⟩

set_option rv_sym.heap true in
theorem gL1_proof : GL1 := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨bs, spent, hE, h89, pcap, bP, h18, hbP, bM, bE, hmu, ⟨eptr, he210, hbE⟩, h19, hbs0⟩ := hC
  rw [hbs0] at hE
  obtain ⟨h8, h9⟩ := h89 (by decide)
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, hpl, -⟩⟩ := hO.vl
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hE.2.2.1.2.2.2.2.2
  have hB := hE.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have h19n : (r .x19).toNat = V.c.point.length := by rw [h19, BitVec.toNat_ofNat]; omega
  have hsz : ((r .x19 <<< 4) + (r .x19 <<< 3)).toNat = 24 * V.c.point.length := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h19n]
    omega
  rcases hbE with ⟨h0, rfl⟩ | ⟨hpos, blk, rfl, hba, hbsz⟩
  · -- `equalities` empty: no free, to `mu`'s
    rw [List.append_nil] at hE
    have hz : r .x19 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h19n, BitVec.toNat_zero]; omega)
    have hR := And.intro hB.1 (And.intro h8 (And.intro h9 hz))
    unfold At
    rv_introT hR
    rv_symTH hp stop [3102] with [hL]
    exact gL1_mu hO ⟨hE.1, hE.2.1, ⟨rfl, hE.2.2.1.2⟩, hE.2.2.2⟩ rfl rfl h18 hbP hmu hk1 hk2
  obtain ⟨ba, bsz⟩ := blk
  simp only at hba hbsz
  subst hba hbsz
  have hmem : (⟨eptr.toNat, alignSize (24 * V.c.point.length)⟩ : Hole) ∈
      bP ++ bM ++ [⟨eptr.toNat, alignSize (24 * V.c.point.length)⟩] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ bM ++ [⟨eptr.toNat, alignSize (24 *
    V.c.point.length)⟩]) ++ V.live) ⟨eptr.toNat, alignSize (24 * V.c.point.length)⟩
  have hnz : ¬ r .x19 = 0#64 := fun e => by rw [e] at h19n; simp at h19n; omega
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3102] with [hL, hnD] using [hFree]
  · exact absurd hc hnz
  · exact hB.2.2.2.1
  · refine Drop.VecVecForm.freePre_intro (b := ⟨eptr.toNat, alignSize (24 * V.c.point.length)⟩) hat (by simp)
      ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [show M.getMem (V.sp + 528#64) = eptr from he210]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]
  · obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat
      (b := ⟨eptr.toNat, alignSize (24 * V.c.point.length)⟩) (List.mem_append_left _ hmem)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
          rw [show M.getMem (V.sp + 528#64) = eptr from he210])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    obtain ⟨hE2, hsl2⟩ := errSt_free hO hE hmem hat hhi hd hA4 hF4 hS2
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
    rw [List.erase_append_right _ (fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl),
      List.erase_cons_head, List.append_nil] at hE2
    obtain ⟨mptr, hm38, hbM⟩ := hmu
    exact gL1_mu hO ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩ rfl rfl h18 hbP
      ⟨mptr, (hsl2 0x38 (by decide)).trans hm38, hbM⟩ hk1 hk2

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gL3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gL3_proof

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gL2_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gL2_proof

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gL1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gL1_proof

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gL0_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gL0_proof
