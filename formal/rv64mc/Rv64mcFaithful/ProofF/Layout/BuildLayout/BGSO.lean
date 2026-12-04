/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BGSO

  **SO of `build_layout`** (`GSO`, labels 993 to 1000, 1020 to 1058): `stack_offsets` on the blocks' kappas (its
  result at `sp + 0x160`), the offsets' buffer (`16 * 158` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on
  `Err`, the part's stop) zeroed by `memset`, `used` raised, the offsets' loop registers, to `OF` at block `0`.

  ## Main results

  * `gSO`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BMemset
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace BGSO

variable {V : Ent} {L : Link} {need : Nat}

/-- **After `stack_offsets`** (label 999): `SO`'s facts at the bound raised by its peak, its result at `sp + 0x160`
(owning `bS`) and its total log at `sp + 0x178`, the flag `0` at `sp + 0xe8`. -/
def S999 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bI bB bS, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bI ++ bB ++ bS) r M g lv ∧
    r .x8 = BitVec.ofNat 64 (pcap nbk) ∧ BufW 8 UEl M (r .x27) (pcap nbk) (stackedBlocksRust 158) bI ∧
    r .x18 = r .x27 + BitVec.ofNat 64 (8 * nbk) ∧ r .x25 = BitVec.ofNat 64 nbk ∧
    BufW 8 UEl M (r .x26) nbk (bks (kapE V.R0 V.m0 V.rows 6)) bB ∧ r .x24 = 0xa0002010#64 ∧
    r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    U64VecAtH M (sl V.sp 0x160) (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1 bS ∧
    M.getMem (sl V.sp 0x178) = BitVec.ofNat 64 (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).2 ∧
    M.getMem (sl V.sp 0xe8) = 0#64

set_option rv_sym.heap true in
/-- **Labels 993 to 998**: the flag, `stack_offsets` on the blocks' kappas into `sp + 0x160`. -/
theorem seg0 (hO : Ok V L need) {D : Nat} (hS : Stops V (D + stackOffsetsP nbk))
    (k : ∀ r M g lv, S999 V (D + stackOffsetsP nbk) r M g lv → At V 1998 r M) : From V (V.on SO D) 1986 := by
  intro r M g lv ⟨bI, bB, hP1, h8, hI, h18, h25, hBB, h24, h19⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, -⟩ := id hP0
  have h2 := hB.hsp
  unfold At Frame.At
  rv_introT h2
  rv_symTH hp stop [1997] with [hL]
  · exact Frame.sl_nc hCx hB.code (o := 0xe8) (by decide)
  generalize hR1 : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R1
  have r2 : R1 .x2 = V.sp := by rw [← hR1]; exact Tactic.rf_get_x2 ..
  have r10 : R1 .x10 = sl V.sp 0x160 := by rw [← hR1]; exact Tactic.rf_get_x10 ..
  have r11 : R1 .x11 = r .x26 := by rw [← hR1]; exact Tactic.rf_get_x11 ..
  have r12 : R1 .x12 = r .x25 := by rw [← hR1]; exact Tactic.rf_get_x12 ..
  have r1 : R1 .x1 = L.s31.hi := by rw [← hR1]; exact Tactic.rf_get_x1 ..
  have r8 : R1 .x8 = r .x8 := by rw [← hR1]; exact Tactic.rf_get_x8 ..
  have r18 : R1 .x18 = r .x18 := by rw [← hR1]; exact Tactic.rf_get_x18 ..
  have r19 : R1 .x19 = r .x19 := by rw [← hR1]; exact Tactic.rf_get_x19 ..
  have r20 : R1 .x20 = r .x20 := by rw [← hR1]; exact Tactic.rf_get_x20 ..
  have r21 : R1 .x21 = r .x21 := by rw [← hR1]; exact Tactic.rf_get_x21 ..
  have r22 : R1 .x22 = r .x22 := by rw [← hR1]; exact Tactic.rf_get_x22 ..
  have r24 : R1 .x24 = r .x24 := by rw [← hR1]; exact Tactic.rf_get_x24 ..
  have r25 : R1 .x25 = r .x25 := by rw [← hR1]; exact Tactic.rf_get_x25 ..
  have r26 : R1 .x26 = r .x26 := by rw [← hR1]; exact Tactic.rf_get_x26 ..
  have r27 : R1 .x27 = r .x27 := by rw [← hR1]; exact Tactic.rf_get_x27 ..
  clear hR1
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have hbl : (bks (kapE V.R0 V.m0 V.rows 6)).length = nbk := bks_length hKl
  have hA := hB.heap.1
  have hin : ∀ c ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bK ++ (bI ++ bB))), c ∈ lv := fun c hc =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hc)
  have hsl := Frame.sl_toNat hCx (Λ := lay) (o := 0xe8) (by decide)
  -- the store at `sp + 0xe8` misses every block in use
  have hst : ∀ c ∈ lv, ∀ y : Word, c.Mem y.toNat → (M.setMem (V.sp + 232#64) 0#64).getMem y = M.getMem y :=
    fun c hc y hy => by
      have := Frame.blk_heap hCx hA hc
      exact MachineState.getMem_setMem_ne fun h => by
        subst h; simp only [Hole.Mem, Hole.stop] at hy; simp only [sl] at hsl; omega
  have hP1' := post1_slot hCx hP1 (o := 0xe8) (by decide) (by decide) (by decide) 0#64 r2 r20 r21 r22
  have hBB1 := bufW_keep uEl_keep hBB fun y ⟨c, hc, hm⟩ => hst c (hin c (by simp [hc])) y hm
  have hI1 := bufW_keep uEl_keep hI fun y ⟨c, hc, hm⟩ => hst c (hin c (by simp [hc])) y hm
  obtain ⟨bK', hP0', -⟩ := id hP1'
  obtain ⟨bh', bT', bu', bl', bc', ⟨hB', -⟩, -⟩ := id hP0'
  have hinB : ∀ c ∈ bB, c ∈ lv := fun c hc => hin c (by simp [hc])
  obtain ⟨hns, hkept⟩ := slice_of_bufW (sp := V.sp) hCx.hae hB'.heap.1 hBB1 hinB hfr.2.2.2.2
  have hBBb : ∀ c ∈ bB, c.addr + c.size ≤ 0x78000000 := fun c hc => Frame.blk_heap hCx hA (hinB c hc)
  obtain ⟨nS, hSO, hnS⟩ := hO.callees.stackOffsets
  refine so_call hCx hSO (by show 0x240 + nS ≤ need; omega) (ns := bks (kapE V.R0 V.m0 V.rows 6))
    (by rw [hbl]; exact hS) hB' (pc := 1997) (by body_at) (callee_site hL.stackOffsets hL.s31 r1)
    (o := 0x160) (by decide) (by decide) (by decide) r10
    (by rw [r11, r12, h25, ← hbl]; exact hns) (by rw [r11]; exact hkept)
    ?_ fun r' M' g' lv' bS hB2 hU hlog _ habi hKp => k r' M' g' lv' ⟨bI, bB, bS, ?_⟩
  · refine .inr (.inr ?_)
    rw [r11, hbl]
    obtain ⟨buf, ebs, -, -, hw, hbuf, -, -, hbs⟩ := hBB
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
    · rw [nbk_val] at h0; omega
    have := hBBb b (by rw [hbs]; simp)
    have := le_alignSize (8 * nbk)
    omega
  rw [hbl] at hB2
  obtain ⟨-, e8, -, e18, e19, e20, e21, e22, -, e24, e25, e26, e27⟩ := habi
  have hkp : ∀ c ∈ lv, ∀ y : Word, c.Mem y.toNat → M'.getMem y = (M.setMem (V.sp + 232#64) 0#64).getMem y :=
    hKp.2
  have hBp : ∀ B, Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B R1 (M.setMem (sl V.sp 232) 0#64) g lv →
      B.Perm (bh' ++ (bT' ++ bu' ++ bl' ++ bc' ++ (bK' ++ (bI ++ bB)))) := fun B hB0 =>
    (List.perm_append_right_iff _).1 (hB0.heap.2.1.symm.trans hB'.heap.2.1)
  refine ⟨post1_trans hP1' (fun B _ hB0 => Frame.base_perm hB2 ((hBp B hB0).symm.append_right _))
      (fun o ho => by
        simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho
        exact hKp.1 o (by show o < 0x240; omega) (.inl (by omega)))
      (fun c hc _ y hy => hKp.2 c hc y hy) e20 e21 e22,
    e8.trans (r8.trans h8), ?_, by rw [e18, e27, r18, r27, h18], e25.trans (r25.trans h25), ?_,
    e24.trans (r24.trans h24), e19.trans (r19.trans h19), hU, ?_, ?_⟩
  · rw [e27, r27]; exact bufW_keep uEl_keep hI1 fun y ⟨c, hc, hm⟩ => hkp c (hin c (by simp [hc])) y hm
  · rw [e26, r26]; exact bufW_keep uEl_keep hBB1 fun y ⟨c, hc, hm⟩ => hkp c (hin c (by simp [hc])) y hm
  · rw [← hlog]; simp only [sl, BitVec.add_assoc]; rfl
  · rw [hKp.1 0xe8 (by decide) (.inl (by decide))]; exact MachineState.getMem_setMem_eq ..

set_option maxHeartbeats 310000 in
set_option rv_sym.heap true in
/-- **Labels 999 to 1058**: the offsets' buffer allocated and zeroed, `used` raised, to `OF` at block `0`. -/
theorem seg1 (hO : Ok V L need) {D : Nat} (hS : Stops V (D + alignSize (16 * 158)))
    (k : From V (V.on OF (D + alignSize (16 * 158)) 0) 2118) :
    ∀ r M g lv, S999 V D r M g lv → At V 1998 r M := by
  intro r M g lv ⟨bI, bB, bS, hP1, h8, hI, h18, h25, hBB, h24, h19, hU, hlog, he8⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hO.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  obtain ⟨nM, hms, hnM⟩ := hO.callees.memset
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22' h24)
  rv_introT hR
  -- the four slot stores before the allocation (labels 1022 to 1028)
  have hW4 : FrameW (Frame.FW V.toEnt 0xc8 0xe8) M ((((M.setMem (V.sp + 200#64) (M.getMem (V.sp + 360#64))).setMem
      (V.sp + 224#64) (M.getMem (V.sp + 376#64))).setMem (V.sp + 208#64) (r Reg.x19)).setMem
      (V.sp + 216#64) 2528#64) := by
    repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact Frame.fw_sl hCx (by decide) (by decide) (by decide)
  have hB4 := Frame.base_keep hCx hB hW4 (by decide) (by decide) (by simp only [MachineState.code_setMem]) h2 trivial
  have hP4 := post1_slot hCx (post1_slot hCx (post1_slot hCx (post1_slot hCx hP1 (o := 0xc8) (by decide)
    (by decide) (by decide) (M.getMem (V.sp + 360#64)) h2 rfl rfl rfl) (o := 0xe0) (by decide) (by decide)
    (by decide) (M.getMem (V.sp + 376#64)) h2 rfl rfl rfl) (o := 0xd0) (by decide) (by decide) (by decide)
    (r Reg.x19) h2 rfl rfl rfl) (o := 0xd8) (by decide) (by decide) (by decide) 2528#64 h2 rfl rfl rfl
  have hsl94 : M.getMem (V.sp + 368#64) = 94#64 := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := hU
    rw [stackOffsetsRust_length, bks_length hKl, nbk_val] at hl
    rw [← hl]; simp only [sl, BitVec.add_assoc]; rfl
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have e4 : ((((M.setMem (V.sp + 200#64) (M.getMem (V.sp + 360#64))).setMem (V.sp + 224#64)
      (M.getMem (V.sp + 376#64))).setMem (V.sp + 208#64) (r Reg.x19)).setMem (V.sp + 216#64) 2528#64).getMem
      (V.sp + 248#64) = 2684362760#64 := by
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne]; exact hf8
  rv_symTH hp stop [2118, 2002, 2060, 2150] with [hL, hAl] using [ha, hH, hms]
  all_goals try exact absurd he8 ‹_›
  all_goals try exact absurd hsl94 (by rw [‹M.getMem (V.sp + 368#64) = 0#64›]; decide)
  · exact hB4.static
  · -- `Err`: the part's stop
    intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB4.heap.1.1 hB4.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show (2528#64 : Word).toNat = 2528 from rfl]
    rw [show alignSize (16 * 158) = alignSize 2528 from rfl] at hr
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans e4
  all_goals try rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret1_17]) (by decide) (by decide)
  all_goals try (have hwf := hWs.winFacts; unfold WinFacts at hwf; rw [eA]; omega)
  -- `Ok`: the block
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by first | exact hc_3 | exact hc)
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [show (2528#64 : Word).toNat = 2528 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    subst hq
    have hal := le_alignSize 2528
    have hhi := hD.hi
    have hlo := hD.lo
    have ha8 := hD.al8
  · refine .inr (.inr ⟨?_, ?_⟩) <;> (try rw [show (2528#64 : Word).toNat = 2528 from rfl]) <;> omega
  -- `memset`'s writes, the base with the block, the slots and words kept
  rw [e1] at hret3_14 hret3_18
  simp only [show (2528#64 : Word).toNat = 2528 from rfl] at hret3_14 hret3_16
  have hf2 := memset_w (env := V.env) (s := 2528) (P := Frame.FW V.toEnt 0x160 0x160) ha8 hal hret3_14
  have hc3 : m3.code = ((((M.setMem (V.sp + 200#64) (M.getMem (V.sp + 360#64))).setMem (V.sp + 224#64)
      (M.getMem (V.sp + 376#64))).setMem (V.sp + 208#64) (r Reg.x19)).setMem (V.sp + 216#64) 2528#64).code := by
    rw [hret3_18, MachineState.code_setMem, hret1_17]
  have hG := fun B (hB0 : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r
      ((((M.setMem (V.sp + 200#64) (M.getMem (V.sp + 360#64))).setMem (V.sp + 224#64)
      (M.getMem (V.sp + 376#64))).setMem (V.sp + 208#64) (r Reg.x19)).setMem (V.sp + 216#64) 2528#64) g lv) =>
    Frame.allocG hCx (lo := 0x20) (hi := 0x1d8) (o := 0x160) (w0 := 0x160) (w1 := 0x160) (r' := Tactic.rf
      (r3 Reg.x0) (r3 Reg.x1) V.sp (r3 Reg.x3) (r3 Reg.x4) (r3 Reg.x5) (r3 Reg.x6) (r3 Reg.x7) (r Reg.x8)
      (M.getMem (V.sp + 352#64)) (r3 Reg.x10) (r Reg.x27 + 8#64) (1#64) (MachineState.getMem m3 (V.sp + 200#64))
      (r3 Reg.x14) (M.getMem (V.sp + 368#64) <<< 3 + 18446744073709551608#64) (r3 Reg.x16) (r3 Reg.x17) (r Reg.x18)
      (MachineState.getMem m1 (V.sp + 352#64)) (MachineState.getMem m3 (V.sp + 72#64)) (r Reg.x21) (158#64)
      (2528#64) (2684362768#64) (r Reg.x25) (r Reg.x26) (r Reg.x27) (r3 Reg.x28) (r3 Reg.x29) (r3 Reg.x30)
      (r3 Reg.x31)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB0 hret1_14 hD hf2
      hret3_15 hc3 (Tactic.rf_get_x2 ..) trivial
  have hK := (hG _ hB4).2
  have hm3 : ∀ c ∈ lv, ∀ y : Word, c.Mem y.toNat → MachineState.getMem m3 y = M.getMem y := fun c hc y hy =>
    (hK.2 c hc y hy).trans (hW4 y (Frame.fw_blk hCx hB.heap.1 hc y (by
      simp only [Hole.Mem, Hole.stop] at hy; omega)))
  have hs3 : ∀ o, o < 0x240 → ¬ (0x160 ≤ o ∧ o < 0x178) → MachineState.getMem m3 (sl V.sp o) =
      ((((M.setMem (V.sp + 200#64) (M.getMem (V.sp + 360#64))).setMem (V.sp + 224#64)
      (M.getMem (V.sp + 376#64))).setMem (V.sp + 208#64) (r Reg.x19)).setMem (V.sp + 216#64) 2528#64).getMem
      (sl V.sp o) := fun o ho hn => hK.1 o ho fun h => by rcases h with h | h <;> omega
  obtain ⟨-, hin⟩ := post0_blocks hP0
  have hinT : ∀ c, c ∈ bI ++ bB ++ bS → c ∈ lv := fun c hc => (hin c (List.mem_append_right _ hc)).1
  have hP5 := post1_trans hP4 (Bn := [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 2528⟩])
    (fun B _ hB0 => (hG B hB0).1)
    (fun o ho => by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho
      exact hs3 o (by omega) (by omega))
    (fun c hc _ y hy => hK.2 c hc y hy) ?_ (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans h22'.symm)
  rotate_left
  · rw [Tactic.rf_get_x20, h20, show V.sp + 72#64 = sl V.sp 72 from rfl, hs3 72 (by decide) (by decide),
      show sl V.sp 72 = V.sp + 72#64 from rfl]
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne]
    exact hF.2.2.2.2.2.1
  have sl3 : ∀ o, o < 0x240 → ¬ (0x160 ≤ o ∧ o < 0x178) → ∀ v : Word,
      ((((M.setMem (V.sp + 200#64) (M.getMem (V.sp + 360#64))).setMem (V.sp + 224#64)
      (M.getMem (V.sp + 376#64))).setMem (V.sp + 208#64) (r Reg.x19)).setMem (V.sp + 216#64) 2528#64).getMem
      (sl V.sp o) = v → MachineState.getMem m3 (sl V.sp o) = v := fun o ho hn v h => (hs3 o ho hn).trans h
  have sc8 := sl3 0xc8 (by decide) (by decide) (M.getMem (V.sp + 360#64)) (by
    show MachineState.getMem _ (V.sp + 200#64) = _
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq])
  have se0 := sl3 0xe0 (by decide) (by decide) (M.getMem (V.sp + 376#64)) (by
    show MachineState.getMem _ (V.sp + 224#64) = _
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq])
  have sd0 := sl3 0xd0 (by decide) (by decide) (r Reg.x19) (by
    show MachineState.getMem _ (V.sp + 208#64) = _
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq])
  have sd8 := sl3 0xd8 (by decide) (by decide) 2528#64 (by
    show MachineState.getMem _ (V.sp + 216#64) = _
    simp (config := { decide := true }) (disch := decide) only [MachineState.getMem_setMem_eq])
  have se8 := sl3 0xe8 (by decide) (by decide) 0#64 (by
    show MachineState.getMem _ (V.sp + 232#64) = _
    simp (config := { decide := true }) (disch := decide) only [getMem_sl_ne]; exact he8)
  have hbk : ∀ bs : List Hole, (∀ c ∈ bs, c ∈ lv) → Multilinear.ExtendClaims.BK M m3 bs :=
    fun bs hs y ⟨c, hc, hm⟩ => hm3 c (hs c hc) y hm
  obtain ⟨cs, ptr, buf, ebs, hcap, hptr, -, hle, hcs, hpw, hbuf, hE, hel, rfl⟩ := hU
  have hlen : (stackOffsetsRust (bks (kapE V.R0 V.m0 V.rows 6))).1.length = nbk := by
    rw [stackOffsetsRust_length, bks_length hKl]
  have hq64 : (MachineState.getMem m1 (V.sp + 352#64)).toNat + 16 * 158 < 2 ^ 64 := by omega
  refine k _ _ g' _ ⟨by rw [nbk_val]; decide, bI, bB, buf ++ ebs.flatten,
    [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 2528⟩], hP5, (Tactic.rf_get_x8 ..).trans h8,
    bufW_keep uEl_keep hI (hbk _ fun c hc => hinT c (by simp [hc])), (Tactic.rf_get_x18 ..).trans h18,
    (Tactic.rf_get_x25 ..).trans h25, bufW_keep uEl_keep hBB (hbk _ fun c hc => hinT c (by simp [hc])),
    Tactic.rf_get_x24 .., ⟨cs, by omega, Tactic.rf_get_x9 .. |>.trans ?_, ?_⟩, se0.trans hlog, sd0.trans h19,
    Tactic.rf_get_x23 .., sd8, ?_, se8, ?_, ?_, ?_, Tactic.rf_get_x12 ..⟩
  · rw [← hcap]; simp only [sl, BitVec.add_assoc]; rfl
  · have hp' : M.getMem (V.sp + 360#64) = ptr := by rw [← hptr]; simp only [sl, BitVec.add_assoc]; rfl
    rw [sc8, hp']
    exact bufW_keep wEl_keep ⟨buf, ebs, hle, hcs, hpw, hbuf, hE, hel, rfl⟩
      (hbk _ fun c hc => hinT c (by simp [hc]))
  · rw [Tactic.rf_get_x19, show ofs (kapE V.R0 V.m0 V.rows 6) 0 = List.replicate 158 none by
      simp only [ofs, List.take_zero, List.foldl_nil, hKl]]
    exact oel_zero ha8 hq64 (.inr ⟨by decide, _, rfl, rfl, rfl⟩) fun k hk => (hret3_16 k hk).trans (by decide)
  · rw [Tactic.rf_get_x11]; rfl
  · rw [Tactic.rf_get_x13, sc8]; exact (BitVec.add_zero _).symm
  · rw [Tactic.rf_get_x15, hsl94, nbk_val]; decide

end BGSO

/-- **SO** (labels 993 to 1058). -/
theorem gSO : GSO := fun _ _ _ hO D hS k =>
  BGSO.seg0 hO (Frame.stops_mono hS (by unfold cSO; omega))
    (BGSO.seg1 hO (by simpa only [cSO, Nat.add_assoc] using hS) (by simpa only [cSO, Nat.add_assoc] using k))

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gSO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gSO
