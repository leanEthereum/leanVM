/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BKD

  **KD of `build_layout`** (`GKD`, labels 1003, 1004, 904 to 928): the kappas done, the index list (`32` bytes,
  `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`, the part's stop) with column `0` pushed, `used` raised,
  to `FP` at column `1`.

  ## Main results

  * `gKD`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BMem
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)

set_option rv_sym.heap true in
theorem gKD : GKD := by
  intro V L need hO D hS k r M g lv hC
  obtain ⟨bK, hP0, h1c0, hK, h22, h20, h26⟩ := hC
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22' h26)
  rv_introT hR
  rv_symTH hp stop [1858, 2010] with [hL, hAl] using [ha, hH]
  rv_symTH hp stop [1858] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · -- `Err`: the part's stop
    intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show cKD = alignSize 32 from rfl] at hr
    rw [show (32#64 : Word).toNat = 32 from rfl]
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals try rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret1_17]) (by decide) (by decide)
  -- `Ok`: the block, the slots, `used` raised, column `0` stored, to `FP 1`
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by first | exact hc_2 | exact hc)
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [show (32#64 : Word).toNat = 32 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) (by rw [eA]; omega)
    have hBu := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 (r' := r) h2
      trivial).1
    have hal := le_alignSize 32
    have hhi := hD.hi
    have hE : BufW 8 UEl (MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
        MachineState.getMem m1 (V.sp + 368#64))) (MachineState.getMem m1 (V.sp + 352#64)) 4 ([] : List Nat)
        [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 32⟩] :=
      ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 32⟩], [], by simp, by omega, by omega,
        .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
    obtain ⟨ea, wa, aa, -, -⟩ := buf_acc hWs hE hBu.heap.1 (fun b hb => by simp at hb; simp [hb]) (t := 0)
      (by omega)
    simp only [BitVec.add_zero] at ea wa aa
  all_goals try exact wa
  all_goals try exact aa trivial
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret1_17]) wa (by decide)
  -- the stores reordered: `used` first, next to the allocation
  have hsp : 2684362760 + 48 ≤ V.sp.toNat := by
    have := (imgFacts hae).1; have := (imgFacts hae).2.1; omega
  have hus : ∀ o, o < 0x240 → V.sp + BitVec.ofNat 64 o ≠ 2684362760#64 := fun o ho =>
    Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
  have hpb := hWs.top_le
  have htop : V.env.alloc.top = 0x78000000 := (imgFacts hae).2.2.2.2.2.2.2.2.2.2.2
  have hps : ∀ o, o < 0x240 → V.sp + BitVec.ofNat 64 o ≠ MachineState.getMem m1 (V.sp + 352#64) := fun o ho =>
    Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [setMem_comm _ (hus 464 (by decide)), setMem_comm _ (hus 456 (by decide)), setMem_comm _ (hus 448 (by decide))]
  rw [show cKD = alignSize 32 from rfl] at k
  have hK' := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 (r' := r) h2
    trivial).2
  obtain ⟨-, hin⟩ := post0_blocks hP0
  have hP1 : Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows (D + alignSize 32)
      [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 32⟩] (Tactic.rf (r1 Reg.x0) (r1 Reg.x1) V.sp
        (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (66#64) (1#64)
        (MachineState.getMem m1 (V.sp + 352#64)) (158#64) (MachineState.getMem m1 (V.sp + 368#64)) (4#64)
        (2684362760#64) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (r Reg.x18) (M.getMem (V.sp + 448#64)) (r Reg.x20)
        (r Reg.x21) (158#64) (r Reg.x23) (r Reg.x24) (1#64) (2684362768#64) (r Reg.x27) (r1 Reg.x28) (r1 Reg.x29)
        (r1 Reg.x30) (r1 Reg.x31))
      (MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
        MachineState.getMem m1 (V.sp + 368#64))) g'
      (⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 32⟩ :: lv) := by
    refine ⟨bK, ?_, ?_, (Tactic.rf_get_x22 ..).trans (h22'.symm.trans h22), (Tactic.rf_get_x20 ..).trans h20⟩
    · refine post0_trans hP0 (fun B _ hB0 => (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB0 hret1_14
        hD hst hret1_17 (Tactic.rf_get_x2 ..) trivial).1) (fun o ho => hK'.1 o ?_ (.inl ?_))
        fun c hc _ y hm => hK'.2 c hc y hm
      · simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega
      · simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · rw [Tactic.rf_get_x21]
      exact bufW_keep uEl_keep hK fun y ⟨c, hc, hm⟩ => hK'.2 c (hin c hc).1 y hm
  have hP2 := post1_slot hCx hP1 (o := 0x1c0) (by decide) (by decide) (by decide) 4#64 (Tactic.rf_get_x2 ..) rfl
    rfl rfl
  have hP3 := post1_slot hCx hP2 (o := 0x1c8) (by decide) (by decide) (by decide)
    (MachineState.getMem m1 (V.sp + 352#64)) (Tactic.rf_get_x2 ..) rfl rfl rfl
  have hP4 := post1_slot hCx hP3 (o := 0x1d0) (by decide) (by decide) (by decide) 1#64 (Tactic.rf_get_x2 ..) rfl
    rfl rfl
  have hP5 := post1_store hCx hP4 (b := ⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 32⟩) (by simp)
    (a := MachineState.getMem m1 (V.sp + 352#64)) (by simp only [Hole.Mem, Hole.stop]; omega) 0#64
    (Tactic.rf_get_x2 ..) rfl rfl rfl
  have hpc : pcap (stackedBlocksRust 1).length = 4 := by decide +kernel
  have hsb : stackedBlocksRust 1 = [] ++ [0] := by decide +kernel
  refine k _ _ g' _ ⟨by decide, by decide, _, hP5, ?_, ?_, ?_, ?_, Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..,
    Tactic.rf_get_x11 .., (Tactic.rf_get_x19 ..).trans h1c0, Tactic.rf_get_x26 ..⟩
  · rw [hpc, MachineState.getMem_setMem_ne (hps 448 (by decide))]
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  · rw [Tactic.rf_get_x10, MachineState.getMem_setMem_ne (hps 456 (by decide))]
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  · rw [Tactic.rf_get_x10, hpc, hsb]
    exact bufW_push hE (by simp) (fun k hk => absurd hk (by simp)) ⟨by decide, by simp, rfl⟩
  · rw [Tactic.rf_get_x25, hsb]; rfl

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gKD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gKD
