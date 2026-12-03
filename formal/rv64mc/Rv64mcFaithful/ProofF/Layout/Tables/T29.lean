/-
  Rv64mcFaithful.ProofF.Layout.Tables.T29

  **T29 of `tables`** (`GT29`, labels 2458 to 2537): `flushes_jump`'s `next_fp` built and `JUMP`'s `state_derived`.
  `col(FP, 0)` into `sp + 0x460` (`col_call`), added into the two-term sum at `sp + 0x580` (`addScaled_call`), then
  dropped (`T28.drop`); `state_derived(&mut sp[0x120], sp[0x568], sp[0x580])` on `Flushes::default()`
  (`stateDerived_call`); the operands' buffer (`0x78` bytes, the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the
  part's stop), its pointer in `s6`; then `col(O_C, 0)`, `col(O_D, 0)`, `col(O_F, 0)` into `sp + 0xf0`, `0x4c0`,
  `0x508`, from `CJ2` to `CJ3`.

  ## Main definitions

  * `T29.TJ`: the registers and the finished tables every state after `state_derived` keeps
  * `T29.Q1` to `T29.Q6`: the states after each call and after the drop

  ## Main results

  * in `T29`: `TJ.keep`, `d0C`, `d1C`, `d2C`, `runsC`, `tail0` to `tail5`, `tailA`, `seg0` to `seg5`, `segA`,
    `dropC`
  * `gT29`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T17
import Rv64mcFaithful.ProofF.Layout.Tables.T28

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T29

open T27 T28

/-- `next_fp`'s third summand. -/
abbrev c2 : Form := colRust JumpCol.fp 0

/-- **What every state after `state_derived` keeps from `CJ2`**: the allocator's registers, the result's buffer and
`KECCAK`'s table, `XOR`, `MUL`, `SET` and `DEREF` built. -/
def TJ (V : Ent) (r : Reg → Word) (M : MachineState) (bK bT b3 : List Hole) : Prop :=
  Alc r ∧ Kept V.sp r M bK ∧ Fin3 V.sp M bT ∧ TabAt M (sl V.sp 0x538) (r .x18) (tab 3) b3

/-- **After `col(FP, 0)`** (label 2463). -/
def Q1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn bf bc, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ bf ++ bc) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn ∧ FormAtH M (sl V.sp 0x580) (addRust v1 v2) bf ∧
    FormAtH M (sl V.sp 0x460) c2 bc

/-- **After `add_scaled`** (label 2469): `next_fp` at `sp + 0x580`, `col(FP, 0)` still at `sp + 0x460`. -/
def Q2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn bc bf, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ bc ++ bf) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn ∧ FormAtH M (sl V.sp 0x460) c2 bc ∧
    FormAtH M (sl V.sp 0x580) jNfp bf

/-- **After the drop** (label 2505). -/
def Q3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn bf, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ bf) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn ∧ FormAtH M (sl V.sp 0x580) jNfp bf

/-- **After `state_derived`** (label 2510): `jF0` at `sp + 0x120`. -/
def Q4 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF) r M g lv ∧ TJ V r M bK bT b3 ∧
    FlushesAtH M (sl V.sp 0x120) jF0 bF

/-- **After the operands' buffer and `col(O_C, 0)`** (label 2528). -/
def Q5 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ob c0, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0) r M g lv ∧
    TJ V r M bK bT b3 ∧ FlushesAtH M (sl V.sp 0x120) jF0 bF ∧ OpBuf (r .x22) ob ∧
    FormAtH M (sl V.sp 0xf0) (jOps.getD 0 {}) c0

/-- **After `col(O_D, 0)`** (label 2533). -/
def Q6 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ob c0 c1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1) r M g lv ∧
    TJ V r M bK bT b3 ∧ FlushesAtH M (sl V.sp 0x120) jF0 bF ∧ OpBuf (r .x22) ob ∧
    FormAtH M (sl V.sp 0xf0) (jOps.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0x4c0) (jOps.getD 1 {}) c1

variable {V : Ent} {L : Link} {need : Nat}

/-- **`TJ` kept** by a call or an allocation that keeps the frame slots below `0xf0` and in `[0x538, 0x568)`, and
the tables' blocks. -/
theorem TJ.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK bT b3 : List Hole}
    (h : TJ V r Ms bK bT b3) (hK : KpO V lk o n Ms M) (hw : 0xf0 ≤ o) (hw' : 0x568 ≤ o ∨ o + n ≤ 0x538)
    (hbs : ∀ b ∈ bK ++ bT ++ b3, b ∈ lk) (hr : RegK r r') : TJ V r' M bK bT b3 := by
  obtain ⟨⟨h9, h8⟩, hKe, hF3, hT3⟩ := h
  obtain ⟨r8, r9, r18, r19, r21⟩ := hr
  refine ⟨⟨r9.trans h9, r8.trans h8⟩, hK.kept (by omega) hKe (fun b hb => hbs b (by simp [hb])) r21 r19,
    hK.fin3 (by omega) hF3 (fun b hb => hbs b (by simp [hb])), ?_⟩
  rw [r18]
  exact hK.tabAt (by decide) (by omega) hT3 fun b hb => hbs b (by simp [hb])

/-! ## The drop of `col(FP, 0)` at `sp + 0x460` -/

set_option rv_sym.heap true in
/-- **Labels 2469 to 2477**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0C (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h468 : Ms.getMem (sl V.sp 0x468) = ptr) (h470 : Ms.getMem (sl V.sp 0x470) = 1#64)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : SD V D Ms Rk B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms Rk B ptr r M g lv → At V 4960 r M) : At V 4938 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, h18, h19, h21, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m468 : M.getMem (V.sp + 1128#64) = ptr := (hK.1 _ (by decide)).trans h468
  have m470 : M.getMem (V.sp + 1136#64) = 1#64 := (hK.1 _ (by decide)).trans h470
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4960, 4984]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m470.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, m468, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m468, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m468, m470, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 2480 to 2491**: the term's monomial freed where its capacity is not zero. -/
theorem d1C (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : DJ V D Ms Rk (P ++ mb ++ Q) ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms Rk (P ++ Q) ptr r M g lv → At V 4956 r M) : At V 4960 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x22 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h22]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x22 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x22 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x22) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4956] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩, h20, h22,
      h23⟩

set_option rv_sym.heap true in
/-- **Labels 2478 to 2504**: the loop's exit, the terms' buffer freed (its capacity is not zero), to label 2505. -/
theorem d2C (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h460 : Ms.getMem (sl V.sp 0x460) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms Rk (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms Rk (X ++ bn) r M g lv → At V 5010 r M) : At V 4956 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1120#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h460
  have he : (r .x22 + 40#64).toNat = (r .x23).toNat := by rw [toNat_add_ofNat (by omega), h22, h23]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4960, 5010] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1120#64) <<< 5 + M.getMem (V.sp + 1120#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc


theorem runsC (hO : Ok V L need) : Runs V 4938 4960 4956 5010 :=
  ⟨d0C hO, d1C hO, d2C hO⟩

/-! ## The tails, from each call -/

/-- **Label 2462**: `col(FP, 0)` into `sp + 0x460`, to `Q1`. -/
theorem tail0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK bT b3 bn bf : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ bf) r M g lv) (hT : Tabs V r M bK bT b3)
    (hFn : FormAtH M (sl V.sp 0x568) jNpc bn) (hFf : FormAtH M (sl V.sp 0x580) (addRust v1 v2) bf)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x460)
    (h11 : r1 .x11 = 1#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q1 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bn ++ bf, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bn, bf, bc, hB',
      hT.keep hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
        (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hFn (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
      hK.form (by decide) (by decide) hFf (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 2468**: `col(FP, 0)` added into `prod(B, V_FP, 0) + prod(B, FP, 0)`, to `Q2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 1 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x580) (h11 : r1 .x11 = sl V.sp 0x460) (h12 : r1 .x12 = 1#64)
    (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, Q2 V (D + asP 2 1) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bn, bf, bc, hB, hT, hFn, hFf, hFc⟩ := hC
  have hB1 : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b3 ++ bn ++ bc) ++ bf) r1 M g lv :=
    { base_perm hB (by
        simp only [List.append_assoc]
        exact (((List.perm_append_comm.append_left _).append_left _).append_left _).append_left _) with hsp := h2 }
  refine addScaled_call hO (f := addRust v1 v2) (g := c2) (lf := 2) (deg := 1)
    (t := ([JumpCol.fp], gpowRust (BitVec.ofNat 64 0))) (by decide +kernel) rfl rfl hP hS hB1
    hi hc (o := 0x580) (o2 := 0x460) (by decide) (by decide) (by decide) (by decide) (by decide) h10 h11 h12 h13 hFf
    hFc (fun b hb => List.mem_append_right _ hb)
    fun r' M' g' lv' bufs hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bn, bc, bufs, hB',
      hT.keep hK (by decide) (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb))
        (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hFn (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)),
      hK.form (by decide) (by decide) hFc (fun b hb => List.mem_append_right _ hb), hF'⟩

/-- **Labels 2469 to 2504**: `col(FP, 0)` dropped, to `Q3`. -/
theorem dropC (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : Q2 V D r M g lv) (k : ∀ r M g lv, Q3 V D r M g lv → At V 5010 r M) : At V 4938 r M := by
  obtain ⟨bK, bT, b3, bn, bc, bf, hB, hT, hFn, hFc, hFf⟩ := hC
  refine drop hO (runsC hO) (X := bK ++ bT ++ b3 ++ bn) (Y := bf) hB hT.1 hFc rfl fun r' M' g' lv' hD => ?_
  exact k r' M' g' lv' ⟨bK, bT, b3, bn, bf, hD.1,
    SD.tabs hT hD fun b hb => by simp only [List.mem_append] at hb ⊢; tauto,
    SD.form hD (by decide) hFn (fun b hb => by simp only [List.mem_append]; tauto),
    SD.form hD (by decide) hFf (fun b hb => List.mem_append_right _ hb)⟩

/-- **Label 2509**: `state_derived(&mut sp[0x120], sp[0x568], sp[0x580])` on `Flushes::default()`, to `Q4`. -/
theorem tail2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q3 V D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x120) (h11 : r1 .x11 = sl V.sp 0x568)
    (h12 : r1 .x12 = sl V.sp 0x580) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.stateDerived.idx)
    (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q4 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bn, bf, hB, ⟨hA, hKe, hF3, hT3, hFl⟩, hFn, hFf⟩ := hC
  refine stateDerived_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ bT ++ b3) (bF := [])
    (List.Perm.of_eq (by simp)) hi hc (o := 0x120) (o1 := 0x568) (o2 := 0x580) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h10 h11 h12 hFl hFn hFf
    fun r' M' g' lv' bs hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bs, hB',
      TJ.keep ⟨hA, hKe, hF3, hT3⟩ hK (by decide) (by decide) (fun b hb => hb) (hr.trans (RegK.of_abi habi)), hF'⟩

/-- **Label 2527**: after the operands' buffer, `col(O_C, 0)` into `sp + 0xf0`, to `Q5`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK bT b3 bF : List Hole}
    {ob : Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ [ob]) r M g lv)
    (hT : TJ V r M bK bT b3) (hFl : FlushesAtH M (sl V.sp 0x120) jF0 bF) (hob : OpBuf (r .x22) ob)
    (h10 : r .x10 = sl V.sp 0xf0) (h11 : r .x11 = 2#64) (h12 : r .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q5 V (D + colP) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS hB hi hc (o := 0xf0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, a22, -, -, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, b3, bF, ob, bc, hB',
    hT.keep hK (by decide) (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (RegK.of_abi habi),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [a22]; exact hob, ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 2532**: `col(O_D, 0)` into `sp + 0x4c0`, to `Q6`. -/
theorem tail4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q5 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RegK r r1) (h22 : r1 .x22 = r .x22) (h10 : r1 .x10 = sl V.sp 0x4c0) (h11 : r1 .x11 = 3#64)
    (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, Q6 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bF, ob, c0, hB, hT, hFl, hob, hc0⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x4c0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, a22, -, -, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, b3, bF, ob, c0, bc, hB',
    hT.keep hK (by decide) (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (hr.trans (RegK.of_abi habi)),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [a22, h22]; exact hob,
    hK.form (by decide) (by decide) hc0 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 2537**: `col(O_F, 0)` into `sp + 0x508`, to `CJ3`. -/
theorem tail5 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q6 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RegK r r1) (h22 : r1 .x22 = r .x22) (h10 : r1 .x10 = sl V.sp 0x508) (h11 : r1 .x11 = 4#64)
    (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : From V (V.on CJ3 (D + colP)) pc') : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bF, ob, c0, c1, hB, hT, hFl, hob, hc0, hc1⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x508) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, a22, -, -, -, -, -⟩ := id habi
  obtain ⟨hA, hKe, hF3, hT3⟩ := hT.keep hK (by decide) (by decide)
    (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) (hr.trans (RegK.of_abi habi))
  refine k r' M' g' lv' ⟨bK, bT, b3, bF, ob, c0, c1, bc, hB', hA, hKe, hF3, hT3,
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [a22, h22]; exact hob,
    hK.form (by decide) (by decide) hc0 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) hc1 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 2458 to 2461**: `col(FP, 0)`'s arguments. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CJ2 D r M g lv)
    (k : ∀ r M g lv, Q1 V (D + colP) r M g lv → At V 4926 r M) : At V 4916 r M := by
  obtain ⟨bK, bT, b3, bn, bf, hB, hAlc, hKe, hF3, hT3, hFl, hFn, hFf⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4925]
  exact tail0 hO hP hS hB ⟨hAlc, hKe, hF3, hT3, hFl⟩ hFn hFf (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s161 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2463 to 2467**: `add_scaled`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 1 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv)
    (k : ∀ r M g lv, Q2 V (D + asP 2 1) r M g lv → At V 4938 r M) : At V 4926 r M := by
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4937]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s162 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2505 to 2508**: `state_derived`'s arguments. -/
theorem seg2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q3 V D r M g lv)
    (k : ∀ r M g lv, Q4 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V 5020 r M) : At V 5010 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5019]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.stateDerived hL.s165 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2510 to 2526**: the operands' buffer allocated (halting on `Err`, the part's stop), its pointer in
`s6`, `used` updated, `col(O_C, 0)`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0x78 + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q4 V D r M g lv)
    (k : ∀ r M g lv, Q5 V (D + alignSize 0x78 + colP) r M g lv → At V 5056 r M) : At V 5020 r M := by
  obtain ⟨bK, bT, b3, bF, hB, hT, hFl⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1128#64).toNat = (V.sp + 1120#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1136#64).toNat = (V.sp + 1120#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hT.1.1 hT.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [5055] with [hL] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show (120#64 : Word).toNat = 120 from rfl]
    omega
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1120#64) rfl
    have hD := hN.done (V.sp + 1136#64) e16
    simp only [show (120#64 : Word).toNat = 120 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hal8 := hD.al8
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 1136#64)) (by rw [eA]; omega)
    obtain ⟨hB', hK⟩ := T17.alloc460 hO hB hret1_14 hD hst hret1_17 (Tactic.rf_get_x2 ..)
    have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF, b ∈ lv := fun b hb =>
      hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
    exact tailA hO hP hS hB' (hT.keep hK (by decide) (by decide) (fun b hb => hin b (List.mem_append_left _ hb))
        ⟨(Tactic.rf_get_x8 ..).trans hT.1.2.symm, (Tactic.rf_get_x9 ..).trans hT.1.1.symm, Tactic.rf_get_x18 ..,
          Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩)
      (hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (List.mem_append_right _ hb)))
      ⟨by rw [Tactic.rf_get_x22 ..], rfl, by rw [Tactic.rf_get_x22 ..]; exact hal8⟩
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
      (callee_site hL.col hL.s167 (Tactic.rf_get_x1 ..)) rfl k

/-! ## The last two `col`s -/

set_option rv_sym.heap true in
/-- **Labels 2528 to 2531**: `col(O_D, 0)`'s arguments. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q5 V D r M g lv)
    (k : ∀ r M g lv, Q6 V (D + colP) r M g lv → At V 5066 r M) : At V 5056 r M := by
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5065]
  exact tail4 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s168 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2533 to 2536**: `col(O_F, 0)`'s arguments. -/
theorem seg5 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q6 V D r M g lv)
    (k : From V (V.on CJ3 (D + colP)) 5076) : At V 5066 r M := by
  obtain ⟨_, _, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5075]
  exact tail5 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x22 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s169 (Tactic.rf_get_x1 ..)) rfl k

end T29

open T29 in
theorem gT29 : GT29 cT29 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + colP + asP 2 1 + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length +
      (alignSize 0x78 + colP) + colP + colP = D + cT29 := by unfold cT29; omega
  refine seg0 hO' (by unfold cT29; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO' (by unfold cT29; omega) hS h fun r M g lv h => ?_
  refine dropC hO' h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT29; omega) hS h fun r M g lv h => ?_
  refine segA hO' (by unfold cT29; omega) hS h fun r M g lv h => ?_
  rw [Nat.add_assoc _ (alignSize 0x78) colP] at h
  refine seg4 hO' (by unfold cT29; omega) hS h fun r M g lv h => ?_
  refine seg5 hO' (by omega) hS h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT29
