/-
  Rv64mcFaithful.ProofF.Walk.P10E

  **P10's two `Err` exits to `E1053`**: `ring_switch`'s (labels 908 to 912, 1049 to 1052), from `C9` where the
  Model's `ring_switch` returns `none`, the callee's `Err` read from the slot at `sp + 0x418` and forwarded into the
  result's slot; `committed(QKECCAK)`'s `None` (labels 1033 to 1041), the code `0x1c` stored and the ring weight
  dropped. Both reach `E1053` with the slices' buffer, the public point and the OOD point held.

  ## Main results

  * `seg10E`, `seg10Q`
-/

import Rv64mcFaithful.ProofF.Walk.P10Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 908 to 912, 1049 to 1052**: `ring_switch`'s `Err` forwarded into the slot, to `E1053`. -/
theorem seg10E (hO : Ok V L need) (hE : KE1053 V) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C9 lv r M v k)
    (hn : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 = none) : At V 1816 r M := by
  have hres := hC.result
  rw [hn] at hres
  obtain ⟨h1048, hheap⟩ := hres
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hC.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hslot : M.getMem (V.sp + 176#64) = V.R0 .x10 := by rw [← hO.sl_eq]; exact hC.md.slot
  have e1064 : M.getMem (V.sp + 1064#64) = BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.tag := by
    rw [← h1048, hO.sl_eq]; rfl
  simp only [GenF.Layouts.ResultERingWeight.Err.tag] at e1064
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have h10 := hO.fx.pre.2.2.1
  rw [hO.fx.r0sp] at h10
  unfold OnCallerStack at h10
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  rw [← hslot] at e0 ht hb h10
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [2106] with [e1064]
  simp only [hslot]
  have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) => hO.err3 hfr hheap h2' 18446744073709551615#64
    (M.getMem (V.sp + 1048#64)) (M.getMem (V.sp + 1056#64))
  have kk : ∀ y : Word, y.toNat < V.top.toNat → (((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) (M.getMem (V.sp + 1048#64))).setMem (V.R0 .x10 + 16#64)
      (M.getMem (V.sp + 1056#64))).getMem y = M.getMem y := fun y hy => hO.out_keep3 _ _ _ hy
  have ks : ∀ o, o < 0x620 → (((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) (M.getMem (V.sp + 1048#64))).setMem (V.R0 .x10 + 16#64)
      (M.getMem (V.sp + 1056#64))).getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o ho => kk _ (by rw [hO.sl_eq, hO.sl_toNat ho]; omega)
  obtain ⟨c, e19, -, hc, -, hK⟩ := hC.slices
  obtain ⟨eo, ep, esl, e25, e26, e27⟩ := e1053_of10 hC.ood hC.point ⟨c, e19, hc, hK⟩ hC.rg.1 hC.rg.2.1
    hC.rg.2.2 ks (r' := r) rfl rfl rfl rfl rfl
  refine hE k _ _ _ ⟨late_of9 hO ⟨hC.md, hC.root, hC.ood⟩ hC.claims.1 hheap
      (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb))
      ⟨(H _ ?_).1, (H r rfl).2.2.trans rfl, hC.model.errFin_ring10 hC.ringF hn⟩ kk,
    eo, ep, ?_, ?_, ?_, 10, _, (H r rfl).2.1⟩
  · exact (Tactic.rf_get_x2 ..).trans h2.symm
  · simpa only [Tactic.rf_get_x19, Tactic.rf_get_x22] using esl
  · rw [Tactic.rf_get_x25]; exact e25
  · rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact ⟨e26, e27⟩
  all_goals exact absurd e1064 hc_1

set_option rv_sym.heap true in
/-- **Labels 1033 to 1041**: `committed(QKECCAK)`'s `None`: the `Err` code `0x1c` in the slot, the ring weight at
`sp + 0x3c0` dropped, to `E1053`. -/
theorem seg10Q (hO : Ok V L need) (hE : KE1053 V) {v : Cut.V} {k : Cut.Bk} {bW lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S1033 V v k bW lv r M) : At V 2066 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  obtain ⟨h2, g25, g26, g27⟩ := hS.rg
  obtain ⟨oc, hheap⟩ := hS.heap
  obtain ⟨w, bp, bc, rfl, hRW⟩ := hS.rw
  have hslot : M.getMem (V.sp + 176#64) = V.R0 .x10 := by rw [← hO.sl_eq]; exact hS.fix.md.slot
  -- the slot's two words stored, `ErrFin` there
  obtain ⟨hfr1, hh1, ht1⟩ := hO.err2 hfr hheap (r' := r) rfl 18446744073709551615#64 28#64
  have kk : ∀ y : Word, y.toNat < V.top.toNat → ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
      (V.R0 .x10 + 8#64) 28#64).getMem y = M.getMem y := fun y hy => hO.out_keep2 _ _ hy
  have hfin1 : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r
      ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64) 28#64) :=
    ⟨hfr1, ht1.trans rfl, hS.model.errFin_q10 hS.ringF hS.q⟩
  have hlate := late_of9 hO hS.fix hS.claims hheap (fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hfin1 kk
  -- the drop's precondition at this call, proved once
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have e960 : (V.sp + 960#64).toNat = V.sp.toNat + 960 := hO.sl_toNat (o := 960) (by decide)
  have hRW1 : Pending.RingWeightAtH ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64)
      28#64) (V.sp + 960#64) (w.point.map Model.limbs) (w.coefficients.map Model.limbs) bp bc := by
    rw [← hO.sl_eq]
    obtain ⟨h1, h3⟩ := hRW
    have bk : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ (bp ++ bc)) →
        Rv64mc.ProofF.Multilinear.ExtendClaims.BK M ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem
          (V.R0 .x10 + 8#64) 28#64) bs :=
      fun bs hs y hy => kk y (heapAt_lt_top hO hheap hs y hy)
    have wk : ∀ o, o < 0x200 → Rv64mc.ProofF.Multilinear.ExtendClaims.WK M
        ((M.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64) 28#64)
        (Cut.sl V.R0 0x3c0 + BitVec.ofNat 64 o) (Cut.sl V.R0 0x3c0 + BitVec.ofNat 64 o) 24 := fun o ho o' h1 _ => by
      rw [Rv64mc.ProofF.Layout.addN]
      refine kk _ ?_
      rw [hO.sl_eq]
      have := hfrn.1
      have := hfrn.2.2.2.1
      bv_omega
    exact ⟨Rv64mc.ProofF.Multilinear.ExtendClaims.evec_move h1 (wk 0 (by decide))
        (bk _ fun b hb => by simp [hb]),
      Rv64mc.ProofF.Multilinear.ExtendClaims.evec_move h3 (wk 24 (by decide)) (bk _ fun b hb => by simp [hb])⟩
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := k.toM ++ k.bC ++ k.bP ++ k.bK) hh1 (List.Perm.refl _)
    (List.Perm.refl (bp ++ bc))
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh1.budget
  obtain ⟨nD, hDR, hnD⟩ := hO.callees.dropRW
  have hDrop := (hDR (w.point.map Model.limbs) (w.coefficients.map Model.limbs) bp bc lv (bp ++ bc) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 960#64 ∧ regs .x2 = V.sp ∧
      m = (M.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64) 28#64)
    fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      beta_reduce
      unfold Drop.Claim.HdrAtN
      rw [h10, h2']
      refine ⟨⟨hRW1, ⟨?_, .inl ⟨?_, ?_⟩⟩, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.RingWeight.byteSize]) <;> rw [e960] <;> omega
  clear hDR
  have hbud := Cut.budget_own (own := oc) (a := 0) hbu (by have := hh1.charged; omega)
  -- the facts only the closers read wait here, out of the executor's context
  have stash : True → _ := fun _ => And.intro hlate (And.intro hfin1 (And.intro hh1 (And.intro hS
    (And.intro hbud (And.intro g25 (And.intro g26 g27))))))
  clear hlate hfin1 hh1 hbud g25 g26 g27 hRW hRW1
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have h10 := hO.fx.pre.2.2.1
  rw [hO.fx.r0sp] at h10
  unfold OnCallerStack at h10
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  rw [← hslot] at e0 ht hb h10
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [2106] with [hL, hnD, hslot] using [hDrop]
  all_goals obtain ⟨hlate, hfin1, hh1, hS, hbud, g25, g26, g27⟩ := stash trivial
  all_goals try simp only [hslot]
  all_goals try exact hfr1.static
  · -- Budget note: the drop's `HeapStop` at peak `0` (no `Room` for nothing above `τ`) is `¬ Room` for `walkP`
    -- above the entry's `τ`, by `Cut.budget_own` with no allocation.
    rintro fr st r' m' ⟨h10, hnr⟩ hacc
    exact hO.hstop fr st r' m' ⟨h10, .inl fun hR => hnr (by unfold Room at hR ⊢; omega)⟩ hacc
  · obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
    simp only [hslot] at hret1_14 hret1_17
    obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_drop (rest := k.toM ++ k.bC ++ k.bP ++ k.bK) hO hfin1 hh1
      (List.Perm.refl _) (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    have ks : ∀ o, o < 0x620 → m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho =>
      (pe_sl hO hk ho).trans (kk _ (by rw [hO.sl_eq, hO.sl_toNat ho]; omega))
    obtain ⟨eo, ep, esl, e25, e26, e27⟩ := e1053_of10 hS.fix.ood hS.point hS.slices g25 g26 g27 ks
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)
    exact hE k _ _ _ ⟨pl_late hO hlate (f1 _ (Tactic.rf_get_x2 ..)) hk (pl_bk hb fun b hb =>
      List.mem_append_left _ (List.mem_append_left _ hb)), eo, ep, esl, e25, ⟨e26, e27⟩, 10, oc, hh'⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.seg10E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg10E

/-- info: 'Rv64mc.ProofF.Walk.seg10Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg10Q

end Rv64mc.ProofF.Walk
