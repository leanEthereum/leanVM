/-
  Rv64mcFaithful.ProofF.Walk.P11E

  **P11's `Err` tail** (labels 1274 to 1291, 1059 to 1067): the `Err` code stored at the slot's offset and the niche
  in its first word, the stack claims dropped (`p1274`); `s2 = 0` (the OOD point went with the stack claims), the late
  ladder's registers loaded from the frame, `verify_keccak`'s slices' buffer freed where its capacity is not zero
  (through label 1059, inside `E1053`'s block), to `E1068` (`p1282`).

  ## Main results

  * `p1274`, `p1282`
-/

import Rv64mcFaithful.ProofF.Walk.P11Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1282 to 1291, 1059 to 1067**: from `S1282`, the slices' buffer freed, to `E1068`. -/
theorem p1282 (hO : Ok V L need) (hK : KE1068 V) : k1282 V := by
  intro k lv r M hS
  obtain ⟨hlate, hbO, hpt, ⟨cK, e19, hcK, hbK⟩, j, oc, hh⟩ := hS
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := hlate.fin
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have eF0 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by rw [← hO.sl_eq, hlate.alloc.2, hAW]; rfl
  have eE8 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by rw [← hO.sl_eq, hlate.alloc.1, hAW]
  have hsh : alignSize (BitVec.ofNat 64 cK <<< 4).toNat = alignSize (16 * cK) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x22).toNat, alignSize (16 * cK)⟩
  have hR : r .x2 = V.sp ∧ r .x19 = BitVec.ofNat 64 cK := ⟨hfin.fr.sp.trans hO.sp_eq, e19⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cK ≠ 0 → k.bK = [⟨(r .x22).toNat, alignSize (16 * cK)⟩] := fun hc => buf_blk hbK (by decide) hc
  have hc0' : BitVec.ofNat 64 cK ≠ 0#64 → cK ≠ 0 := fun hc e => hc (by rw [e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2136] through [2118] with [hL, hnD, eF0, eE8] using [hFree]
  · have hb := hpos (hc0' hc)
    rw [hb] at hh
    refine freePre_intro hA (pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · exact eF0
    · exact hsh
  · have hb := hpos (hc0' hc)
    rw [hb] at hh
    obtain ⟨f1, ⟨lv', hh'⟩, hk, hbk⟩ := pe_free hO hfin hh (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact eF0)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hsh) hret1_14 hret1_16 hret1_15
      hret1_17
    simp only [eE8]
    refine hK k lv' _ _ ⟨pl_late hO hlate (f1 _ (Tactic.rf_get_x2 ..)) hk hbk.left,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inr ⟨Tactic.rf_get_x18 .., hbO⟩, ?_, j, oc, hh'⟩
    · rw [Tactic.rf_get_x20, eF0, hAW]; rfl
    · rw [Tactic.rf_get_x25, hAW]
    · rw [Tactic.rf_get_x21, pe_sl hO hk (o := 0x58) (by decide), hO.sl_eq]
    · rw [Tactic.rf_get_x24, pe_sl hO hk (o := 0x88) (by decide), hO.sl_eq]
    · rw [Tactic.rf_get_x26, pe_sl hO hk (o := 0x50) (by decide), hO.sl_eq]
    · rw [Tactic.rf_get_x27, pe_sl hO hk (o := 0x48) (by decide), hO.sl_eq]
    · rw [Tactic.rf_get_x8, hO.sl_eq]
    · obtain ⟨cP, p1, p2, p3⟩ := hpt
      exact ⟨cP, (pe_sl hO hk (o := 0x340) (by decide)).trans p1, p2,
        by rw [pe_sl hO hk (o := 0xc0) (by decide)]; exact p3⟩

  · -- the capacity zero: nothing freed
    have hc' : cK = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : k.bK = [] := BufH.zero (by simpa using hbK)
    rw [hb] at hh
    refine hK k lv _ M ⟨pl_late hO hlate (pe_fin hO hfin (Tactic.rf_get_x2 ..)) (fun _ _ => rfl) (fun _ _ => rfl),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inr ⟨Tactic.rf_get_x18 .., hbO⟩, hpt, j, oc, by simpa using hh⟩
    · rw [Tactic.rf_get_x20, ← hO.sl_eq]; exact hlate.alloc.2
    · rw [Tactic.rf_get_x25, ← hO.sl_eq]; exact hlate.alloc.1
    · rw [Tactic.rf_get_x21, hO.sl_eq]
    · rw [Tactic.rf_get_x24, hO.sl_eq]
    · rw [Tactic.rf_get_x26, hO.sl_eq]
    · rw [Tactic.rf_get_x27, hO.sl_eq]
    · rw [Tactic.rf_get_x8, hO.sl_eq]

set_option rv_sym.heap true in
/-- **Labels 1274 to 1281**: from `S1274`, the `Err` code at the slot's offset and the niche in its first word, the
stack claims dropped, to `S1282`. -/
theorem p1274 (hO : Ok V L need) (hK : k1282 V) : k1274 V := by
  intro v k lv r M hS
  obtain ⟨⟨M0, r0, hmd, hpt, hcl, hstk, kk⟩, hfr, hmod, hsl, hoff, j, oc, hh⟩ := hS
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have ks : ∀ o, o < 0x620 → M.getMem (Cut.sl V.R0 o) = M0.getMem (Cut.sl V.R0 o) := fun o ho => by
    rw [hO.sl_eq]; exact kk _ (by rw [hO.sl_toNat ho]; omega)
  have hslot : M.getMem (V.sp + 176#64) = V.R0 .x10 := by
    rw [← hO.sl_eq, ks 0xb0 (by decide)]; exact hmd.slot
  obtain ⟨o, ho, e10⟩ : ∃ o, (o = 8 ∨ o = 16) ∧ r .x10 = BitVec.ofNat 64 o := by
    rcases hoff with e | e
    · exact ⟨8, .inl rfl, e⟩
    · exact ⟨16, .inr rfl, e⟩
  have ho80 : o < 80 := by omega
  -- the slot's two words stored: the frame, the heap and the tag there, the words below the top kept
  let M2 := (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) (r .x11)).setMem (V.R0 .x10) 18446744073709551615#64
  have hfr2 : ∀ r' : Reg → Word, r' .x2 = r .x2 → Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M2 :=
    fun r' e => by
      have f0 := hO.fr_out (hO.fr_out hfr rfl ho80 (r .x11)) e (o := 0) (by decide) 18446744073709551615#64
      rwa [BitVec.add_zero] at f0
  have hh2 : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M2
      (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++ k.bS) j oc := by
    have h0 := hO.heapAt_out (hO.heapAt_out hh ho80 (r .x11)) (o := 0) (by decide) 18446744073709551615#64
    rwa [BitVec.add_zero] at h0
  have ht2 : M2.getMem (V.R0 .x10) = 18446744073709551615#64 := MachineState.getMem_setMem_eq ..
  have kk2 : ∀ y : Word, y.toNat < V.top.toNat → M2.getMem y = M0.getMem y := fun y hy => by
    have k0 := hO.out_keep11 (M := M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) (r .x11)) (o := 0) (by decide)
      18446744073709551615#64 hy
    rw [BitVec.add_zero] at k0
    rw [k0, hO.out_keep11 ho80 _ hy, kk y hy]
  have hfin2 : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M2 := ⟨hfr2 r rfl, ht2, hmod⟩
  -- the stack claims at the drop
  have hstk2 : StackClaimsAtH M2 (V.sp + 856#64) v.scs k.bS := by
    rw [← hO.sl_eq]
    refine Rv64mc.ProofF.Multilinear.ExtendClaims.StackClaimsAtH.keep hstk (fun o' h1 _ => ?_)
      (fun y hy => kk2 y (heapAt_lt_top hO hh (fun b hb => by simp [hb]) y hy))
    rw [Rv64mc.ProofF.Layout.addN]
    exact kk2 _ (by rw [show Cut.spOf V.R0 + BitVec.ofNat 64 (856 + o') = Cut.sl V.R0 (856 + o') from rfl,
      hO.sl_eq, hO.sl_toNat (by omega)]; omega)
  have e856 : (V.sp + 856#64).toNat = V.sp.toNat + 856 := hO.sl_toNat (o := 856) (by decide)
  obtain ⟨hnd, hsub⟩ := pe_sub
    (rest := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK) hh2
    (List.Perm.refl _) (List.Perm.refl k.bS)
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh2.budget
  obtain ⟨nS, hDS, hnS⟩ := hO.callees.dropSC
  have hDrop := (hDS v.scs k.bS lv k.bS τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 856#64 ∧ regs .x2 = V.sp ∧ m = M2) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.StackClaims.StackClaimsDropPre Drop.Claim.HdrAtN
      rw [h10, h2']
      refine ⟨⟨hstk2, ⟨?_, .inl ⟨?_, ?_⟩⟩, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [e856] <;> omega
  clear hDS
  have hbud := Cut.budget_own (own := oc) (a := 0) hbu (by have := hh2.charged; omega)
  -- the facts only the closers read wait here, out of the executor's context
  have stash : True → _ := fun _ => And.intro hfin2 (And.intro hh2 (And.intro hbud (And.intro kk2
    (And.intro hmd (And.intro hpt (And.intro hcl (And.intro hsl hfr2)))))))
  clear hfin2 hh2 hbud kk2 hmd hpt hcl hsl hfr2 hstk hstk2 kk ks hh
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have h10 := hO.fx.pre.2.2.1
  rw [hO.fx.r0sp] at h10
  unfold OnCallerStack at h10
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  obtain ⟨eo, -, -⟩ := hO.out_toNat ho80
  rw [← hslot] at e0 ht hb h10 eo
  unfold At Layout.Frame.At
  have hR : r .x2 = V.sp ∧ r .x10 = BitVec.ofNat 64 o := ⟨h2, e10⟩
  rv_introT hR
  rv_symTH hp stop [2564] with [hL, hnS, hslot] using [hDrop]
  all_goals obtain ⟨hfin2, hh2, hbud, kk2, hmd, hpt, hcl, hsl, hfr2⟩ := stash trivial
  · simp only [hslot]; exact hfin2.fr.static
  · simp only [hslot]; rfl
  · -- Budget note: the drop's `HeapStop` at peak `0` (no `Room` for nothing above `τ`) is `¬ Room` for `walkP`
    -- above the entry's `τ`, by `Cut.budget_own` with no allocation.
    rintro fr st r' m' ⟨h10', hnr⟩ hacc
    exact hO.hstop fr st r' m' ⟨h10', .inl fun hR => hnr (by unfold Room at hR ⊢; omega)⟩ hacc
  · obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
    simp only [hslot] at hret1_14 hret1_17
    obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_drop
      (rest := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK) hO hfin2 hh2
      (List.Perm.refl _) (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    have ks3 : ∀ o, o < 0x620 → m1.getMem (Cut.sl V.R0 o) = M0.getMem (Cut.sl V.R0 o) := fun o ho =>
      (pe_sl hO hk ho).trans (by rw [hO.sl_eq]; exact kk2 _ (by rw [hO.sl_toNat ho]; omega))
    have hmd' : Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r0 M0 v
        ⟨k.bA, k.bR, k.bL, k.bH, [], k.bB, k.bX, k.bE, k.bC, k.bP, k.bK, k.bS⟩ := { hmd with }
    have hown : ∀ b ∈ (⟨k.bA, k.bR, k.bL, k.bH, [], k.bB, k.bX, k.bE, k.bC, k.bP, k.bK, k.bS⟩ : Cut.Bk).toM ++ k.bC,
        b ∈ k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK := by
      intro b hb
      simp only [Cut.Bk.toM, Cut.Bk.toB, List.append_nil] at hb
      exact List.mem_append_left _ (List.mem_append_left _ hb)
    have hlate2 := late_of11 hO hmd' hcl hh2 (fun b hb => List.mem_append_left _ (hown b hb)) hfin2 kk2
    obtain ⟨c, e19, hc, hK22⟩ := hsl
    refine hK _ lv' _ _ ⟨pl_late hO hlate2 (f1 _ (Tactic.rf_get_x2 ..)) hk (pl_bk hb hown),
      rfl, point_of11 hpt ks3, ⟨c, (Tactic.rf_get_x19 ..).trans e19, hc, by rw [Tactic.rf_get_x22]; exact hK22⟩,
      j, oc, heapAt_perm6 hh' (pe_perm fun a => by
        simp only [Cut.Bk.toM, Cut.Bk.toB, List.count_append, List.count_nil]; omega)⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.p1282' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1282

/-- info: 'Rv64mc.ProofF.Walk.p1274' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1274

end Rv64mc.ProofF.Walk
