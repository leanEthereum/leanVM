/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.A2

  **A2 of `flushes_arith`** (`GA2`, labels 300 to 388): adding; lane 0's sum copied to `sp + 0x60`, `col(VA[1], 0)`
  into `sp + 0x120`, `col(VB[1], 0)` into `sp + 0xf0`, the second added to the first and dropped, then `result`'s two
  `Form`s moved to `sp + 0xf0` and `sp + 0x108`, to `J772`.

  ## Main definitions

  * `A2.S1`, `A2.S2`, `A2.S3`: the states after each `col` and after the drop

  ## Main results

  * `A2.runs`: the drop's three executor runs (labels 325 to 360)
  * `A2.seg0` to `A2.seg3`
  * `gA2`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.A1

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl asP getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

namespace A2

open A1 (alc_abi)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## The drop of `col(VB[1], 0)` at `sp + 0xf0` -/

set_option rv_sym.heap true in
/-- **Labels 325 to 333**: the `Form`'s length (one) and buffer read, the terms' loop entered. -/
theorem d0 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h8 : Ms.getMem (sl V.sp (0xf0 + 8)) = ptr)
    (h16 : Ms.getMem (sl V.sp (0xf0 + 16)) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (fun _ _ => True) B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms (fun _ _ => True) B .x18 .x19 .x20 ptr r M g lv → At V 672 r M) : At V 650 r M := by
  obtain ⟨hB, ⟨h22, h8'⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m8 : M.getMem (V.sp + 248#64) = ptr := (hK.1 _ (by decide)).trans h8
  have m16 : M.getMem (V.sp + 256#64) = 1#64 := (hK.1 _ (by decide)).trans h16
  have hR := And.intro h2 (And.intro h22 h8')
  unfold At
  rv_introT hR
  rv_symTH hp stop [672, 696]
  all_goals try exact Frame.sl_win hO.ctx (by decide)
  · exact absurd (m16.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨fa_base_keep hO hB (FrameW.refl _ _) (lo := 0) (hi := 0) (by decide) rfl rfl
      ((Tactic.rf_get_x9 ..).trans hB.sret), ⟨rfl, rfl⟩, hP, hK⟩, m8, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m8, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m8, m16, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 336 to 347**: the term's monomial freed where its capacity is not zero. -/
theorem d1 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (fun _ _ => True) (P ++ mb ++ Q) .x18 .x19 .x20 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms (fun _ _ => True) (P ++ Q) .x18 .x19 .x20 ptr r M g lv → At V 668 r M) :
    At V 672 r M := by
  obtain ⟨⟨hB, ⟨h22, h8'⟩, hP, hK⟩, hrp, h19, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x19 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h19]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x19 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x19 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x19) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h22 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [668] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨base_regs hO hB rfl hB.sret, ⟨rfl, rfl⟩, hP, hK⟩, hrp, h19, hre⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize (8 * tc)
    have hsh : (M.getMem (r .x19 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := fa_free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨fa_base_perm (hB2 _ rfl ((Tactic.rf_get_x9 ..).trans hB.sret)) erase_mid, ⟨rfl, rfl⟩, hP,
      hK2⟩, hrp, h19, hre⟩

set_option rv_sym.heap true in
/-- **Labels 334, 335, 348 to 360**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h0 : Ms.getMem (sl V.sp 0xf0) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (fun _ _ => True) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x18 .x19 .x20 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (fun _ _ => True) (X ++ bn) r M g lv → At V 722 r M) : At V 668 r M := by
  obtain ⟨⟨hB, ⟨h22, h8'⟩, hP, hK⟩, hrp, h19, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 240#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h0
  have he : (r .x19 + 40#64).toNat = (r .x20).toNat := by rw [toNat_add_ofNat (by omega), h19, hre]
  have hR := And.intro h2 (And.intro h22 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [672, 722] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize (40 * cap)
    have hsh : (M.getMem (V.sp + 240#64) <<< 5 + M.getMem (V.sp + 240#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := fa_free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨fa_base_perm (hB2 _ rfl ((Tactic.rf_get_x9 ..).trans hB.sret)) erase_mid, ⟨rfl, rfl⟩, hP, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

theorem runs (hO : Ok V L need) : Runs V 0xf0 (fun _ _ => True) (fun _ _ => True) .x18 .x19 .x20 650 672 668 722 :=
  ⟨d0 hO, d1 hO, d2 hO⟩

/-! ## The calls -/

/-- **After `col(VA[1], 0)`** (label 314): `aF3 opcode` at `sp + 0x18`, lane 0's sum at `sp + 0x60`, `col(6, 0)` at
`sp + 0x120`. -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF bA c1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bA ++ c1) r M g lv ∧ Alc r ∧
    FlushesAtH M (sl V.sp 0x18) (aF3 V.op) bF ∧ FormAtH M (sl V.sp 0x60) (aSum 0) bA ∧
    FormAtH M (sl V.sp 0x120) (colRust 6 0) c1

/-- **After `col(VB[1], 0)`** (label 319): also `col(8, 0)` at `sp + 0xf0`. -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF bA c1 c2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bA ++ c1 ++ c2) r M g lv ∧ Alc r ∧
    FlushesAtH M (sl V.sp 0x18) (aF3 V.op) bF ∧ FormAtH M (sl V.sp 0x60) (aSum 0) bA ∧
    FormAtH M (sl V.sp 0x120) (colRust 6 0) c1 ∧ FormAtH M (sl V.sp 0xf0) (colRust 8 0) c2

/-- **After the drop** (label 361): lane 1's sum at `sp + 0x120`. -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF bA b1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bA ++ b1) r M g lv ∧ Alc r ∧
    FlushesAtH M (sl V.sp 0x18) (aF3 V.op) bF ∧ FormAtH M (sl V.sp 0x60) (aSum 0) bA ∧
    FormAtH M (sl V.sp 0x120) (aSum 1) b1

/-- A frame word after a run of stores. -/
macro "fa_mem" : tactic =>
  `(tactic| simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
    getMem_sl_ne, MachineState.getMem_setMem_eq])

/-- A run of stores into frame slots between `lo` and `hi`. -/
macro "fa_fw" : tactic =>
  `(tactic| ((repeat refine FrameW.setMem ?_ ?_) <;> first
    | exact FrameW.refl _ _
    | exact fa_fw_sl ‹Ok _ _ _› (by decide) (by decide) (by decide)))

set_option rv_sym.heap true in
/-- **Labels 300 to 313**: lane 0's sum copied to `sp + 0xd8` and `sp + 0x60`, `col(VA[1], 0)` into `sp + 0x120`. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on C300 D r M g lv)
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V 628 r M) : At V 600 r M := by
  obtain ⟨-, bA, ⟨bF, hB, hA, hF⟩, hFA⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF ++ bA, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [627]
  refine fa_col_call hO hP hS (fa_base_keep hO hB ?hf (lo := 0x60) (hi := 0xf0) (by decide)
      (by simp only [MachineState.code_setMem])
      (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.col hL.s23 (Tactic.rf_get_x1 ..)) (o := 0x120) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bF, bA, bc, hB',
      alc_abi hA habi, hK.flushes (by decide) (by decide)
        (fa_flushes_keep hO hB.heap.1 ?hf (by decide) (by decide) hF fun b hb => hin b (List.mem_append_left _ hb))
        fun b hb => hin b (List.mem_append_left _ hb),
      hK.form (by decide) (by decide)
        (fa_form_move hO hB.heap.1 ?hf hFA (fun b hb => hin b (List.mem_append_right _ hb)) (a' := 0x60)
          (by fa_mem) (by fa_mem) (by fa_mem)) fun b hb => hin b (List.mem_append_right _ hb), ?_⟩
  case hf => fa_fw
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 314 to 318**: `col(VB[1], 0)` into `sp + 0xf0`. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + colP) r M g lv → At V 638 r M) : At V 628 r M := by
  obtain ⟨bF, bA, c1, hB, hA, hF, hFA, hF1⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF ++ bA ++ c1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [637]
  refine fa_col_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.col hL.s24 (Tactic.rf_get_x1 ..)) (o := 0xf0) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bF, bA, c1, bc, hB',
      alc_abi hA habi, hK.flushes (by decide) (by decide) hF fun b hb => hin b (by simp [hb]),
      hK.form (by decide) (by decide) hFA fun b hb => hin b (by simp [hb]),
      hK.form (by decide) (by decide) hF1 fun b hb => hin b (by simp [hb]), ?_⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 319 to 324, then the drop to 360**: `col(VB[1], 0)` added to `col(VA[1], 0)`, then dropped. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 1 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + asP 1 1) r M g lv → At V 722 r M) : At V 638 r M := by
  obtain ⟨bF, bA, c1, c2, hB, hA, hF, hFA, hF1, hF2⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hB0 : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bF ++ bA ++ c2) ++ c1) r M g lv :=
    fa_base_perm hB (by simp only [List.append_assoc]; exact List.Perm.append_left _ (List.Perm.append_left _
      List.perm_append_comm))
  unfold At
  rv_introT h2
  rv_symTH hp stop [649]
  refine fa_addScaled_call hO (f := colRust 6 0) (g := colRust 8 0) rfl rfl rfl hP hS
    (base_regs hO hB0 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret)) (by body_at)
    (callee_site hL.addScaled hL.s25 (Tactic.rf_get_x1 ..)) (o := 0x120) (o2 := 0xf0) (by decide) (by decide)
    (by decide) (by decide) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    (Tactic.rf_get_x13 ..) hF1 hF2 (fun b hb => List.mem_append_right _ hb)
    fun r1 M1 g1 lv1 bufs hB1 hF1' habi hK1 => ?_
  refine drop hO (runs hO) (X := bF ++ bA) (Y := bufs) hB1 (alc_abi hA habi) trivial
    (hK1.form (by decide) (by decide) hF2 fun b hb => List.mem_append_right _ hb) rfl
    fun r2 M2 g2 lv2 hD => ?_
  obtain ⟨hB2, hA2, -, hK2⟩ := hD
  have hin2 : ∀ b ∈ bF ++ bA ++ bufs, b ∈ lv2 := fun b hb => hB2.heap.2.1.symm.subset (List.mem_append_left _ hb)
  exact k r2 M2 g2 lv2 ⟨bF, bA, bufs, hB2, hA2,
    hK2.flushes (by decide) (hK1.flushes (by decide) (by decide) hF fun b hb => by simp [hb])
      fun b hb => hin2 b (by simp [hb]),
    hK2.form (by decide) (hK1.form (by decide) (by decide) hFA fun b hb => by simp [hb])
      fun b hb => hin2 b (by simp [hb]),
    hK2.form (by decide) hF1' fun b hb => hin2 b (by simp [hb])⟩

set_option rv_sym.heap true in
/-- **Labels 361 to 388**: `result`'s two `Form`s moved to `sp + 0xf0` (lane 0, from `sp + 0x60`) and `sp + 0x108`
(lane 1, from `sp + 0x120`), the first's pointer and length into `s3`, `s7`, to the join. -/
theorem seg3 {D : Nat} (hO : Ok V L need) (hm : V.R0 .x12 = 0#64) {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hC : S3 V D r M g lv) (k : ∀ r M g lv, V.on J772 D r M g lv → At V 1544 r M) :
    At V 722 r M := by
  obtain ⟨bF, bA, b1, hB, hA, hF, hFA, hF1⟩ := hC
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF ++ bA ++ b1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  have hd : decide (V.R0 .x12 ≠ 0#64) = false := by simp [hm]
  simp only [Ent.on, J772, hd, arithResult_false, List.getD_cons_zero, List.getD_cons_succ] at k
  unfold At
  rv_introT h2
  rv_symTH hp stop [1544]
  refine k _ _ g lv ⟨bA, b1, ⟨bF, fa_base_perm (fa_base_keep hO hB ?hf (lo := 0x78) (hi := 0x120) (by decide)
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
      (by simp only [List.append_assoc]; rfl), ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩,
    fa_flushes_keep hO hB.heap.1 ?hf (by decide) (by decide) hF fun b hb => hin b (by simp [hb])⟩,
    fa_form_move hO hB.heap.1 ?hf hFA (fun b hb => hin b (by simp [hb])) (a' := 0xf0) (by fa_mem) (by fa_mem)
      (by fa_mem),
    fa_form_move hO hB.heap.1 ?hf hF1 (fun b hb => hin b (by simp [hb])) (a' := 0x108) (by fa_mem) (by fa_mem)
      (by fa_mem), ?_, ?_⟩
  case hf => fa_fw
  · simp only [Tactic.rf]; fa_mem
  · simp only [Tactic.rf]; fa_mem

end A2

open A2 in
theorem gA2 : GA2 := by
  intro V L need hO D hS hk r M g lv hC
  have hm : V.R0 .x12 = 0#64 := hC.1
  have eD : D + colP + colP + asP 1 1 = D + cA := by
    have e4 : max (2 * 1) 4 = 4 := rfl
    simp only [cA, asP, e4]; omega
  refine seg0 hO (by omega) hS hC fun r M g lv h => ?_
  refine seg1 hO (by omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by omega) hS h fun r M g lv h => ?_
  refine seg3 hO hm h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.gA2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.gA2
