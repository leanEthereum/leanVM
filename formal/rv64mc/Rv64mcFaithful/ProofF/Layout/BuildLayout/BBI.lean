/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BBI

  **BI of `build_layout`** (`GBI`, labels 961 to 982): the blocks' kappas' buffer (`8 nbk` bytes,
  `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`, the part's stop), `used` raised, the index list's cursors,
  to `BK` at block `0`.

  ## Main results

  * `gBI`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)

-- The heap steps' symbolic execution exceeds the default budget under synchronous elaboration.
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
theorem gBI : GBI := by
  intro V L need hO D hS k r M g lv hC
  obtain ⟨bI, hP, h1c0, hBI, h25, h19, h26⟩ := hC
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have hn94 := nbk_val
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have h25' : r .x25 = 94#64 := by rw [h25, hn94]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h25' h26)
  rv_introT hR
  rv_symTH hp stop [1966] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · -- `Err`: the part's stop
    intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show cBI = alignSize 752 by rw [cBI, bufCost, hn94]; rfl] at hr
    rw [show (752#64 : Word).toNat = 752 from rfl]
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code hret1_17 (by decide) (by decide)
  -- `Ok`: the block, `used` raised, to `BK 0`
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
  have hq := hN.ptr (V.sp + 352#64) rfl
  have hD := hN.done (V.sp + 368#64) e16
  simp only [show (752#64 : Word).toNat = 752 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
  subst hq
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
    (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) (by rw [eA]; omega)
  have hcBI : cBI = alignSize 752 := by rw [cBI, bufCost, hn94]; rfl
  rw [hcBI] at k
  have hK' := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 (r' := r) h2
    trivial).2
  obtain ⟨-, hin⟩ := post0_blocks hP0
  have hbk : ∀ X, (∀ c ∈ X, c ∈ bK ++ bI) → Multilinear.ExtendClaims.BK M
      (MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
        MachineState.getMem m1 (V.sp + 368#64))) X :=
    fun X hX y ⟨c, hc, hm⟩ => hK'.2 c (hin c (hX c hc)).1 y hm
  have hal := le_alignSize 752
  have hhi := hD.hi
  refine k _ _ g' (⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 752⟩ :: lv) ⟨by omega, bI,
    [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 752⟩],
    ⟨bK, ?_, ?_, (Tactic.rf_get_x22 ..).trans h22, (Tactic.rf_get_x20 ..).trans h20⟩,
    (Tactic.rf_get_x8 ..).trans h1c0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Tactic.rf_get_x24 ..,
    (Tactic.rf_get_x19 ..).trans h19⟩
  · rw [← List.append_assoc]
    refine post0_trans hP0 (fun B _ hB0 => (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB0 hret1_14 hD
      hst hret1_17 (Tactic.rf_get_x2 ..) trivial).1) (fun o ho => hK'.1 o ?_ (.inl ?_))
      fun c hc _ y hm => hK'.2 c hc y hm
    · simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega
    · simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · rw [Tactic.rf_get_x21]; exact bufW_keep uEl_keep hK (hbk bK fun c hc => by simp [hc])
  · rw [Tactic.rf_get_x27]; exact bufW_keep uEl_keep hBI (hbk bI fun c hc => by simp [hc])
  · rw [Tactic.rf_get_x18, Tactic.rf_get_x27, hn94]
  · rw [Tactic.rf_get_x25, hn94]
  · rw [Tactic.rf_get_x26, List.take_zero, hn94]
    exact ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 752⟩], [], by simp, by omega, by omega,
      .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
  · rw [Tactic.rf_get_x11, Tactic.rf_get_x27]; simp
  · rw [Tactic.rf_get_x12, Tactic.rf_get_x26]; simp
  · rw [Tactic.rf_get_x13, hn94]

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gBI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gBI
