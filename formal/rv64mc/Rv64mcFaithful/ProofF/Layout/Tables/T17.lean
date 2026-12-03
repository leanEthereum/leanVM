/-
  Rv64mcFaithful.ProofF.Layout.Tables.T17

  **T17 of `tables`** (`GT17`, labels 1386 to 1429): `SET`'s `state_step`, inlined: `col(PC, 1)` into `sp + 0x538`
  and `col(FP, 0)` into `sp + 0x460` (`col_call`), then `state_derived` on `Flushes::default()` at `sp + 0x120`
  (`stateDerived_call`); the operands' buffer (`0x78` bytes, the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the
  part's stop), its pointer in `s4`; then `col(O, 0)`, `col(K[0], 0)`, `col(K[1], 0)` into `sp + 0x4c0`, `0x508`,
  `0x538`, from `CF` to `CS1`.

  ## Main definitions

  * `T17.TK`: the registers and the finished tables every state of the part keeps from `CF`
  * `T17.RK`: the callee-saved registers `TK` reads
  * `T17.S1` to `T17.S5`: the states after each call (the allocation's with the call after it)

  ## Main results

  * in `T17`: `RK.of_abi`, `RK.trans`, `TK.keep`, `alloc460`, `tail0` to `tail5`, `tailA`, `seg0` to `seg5`,
    `segA`
  * `gT17`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallSD
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T17

/-- The callee-saved registers `TK` reads: the allocator's, `s3`, `s5`, `s7`, `s8`, `s9`. -/
def RK (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x19 = r .x19 ∧ r' .x21 = r .x21 ∧ r' .x23 = r .x23 ∧ r' .x24 = r .x24 ∧
    r' .x25 = r .x25

/-- **What every state of the part keeps from `CF`**: the allocator's registers, `s7 = sp + 0x520`, the result's
buffer and `KECCAK`'s table, `XOR`'s and `MUL`'s tables. -/
def TK (V : Ent) (r : Reg → Word) (M : MachineState) (bK b0 b1 : List Hole) : Prop :=
  Alc r ∧ r .x23 = sl V.sp 0x520 ∧ Kept V.sp r M bK ∧ TabAt M (sl V.sp 0x60) (r .x24) (tab 0) b0 ∧
    TabAt M (sl V.sp 0x90) (r .x25) (tab 1) b1

/-- **After `col(PC, 1)`** (label 1391). -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 n1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ n1) r M g lv ∧ TK V r M bK b0 b1 ∧
    FlushesAtH M (sl V.sp 0x120) {} [] ∧ FormAtH M (sl V.sp 0x538) (colRust 0 1) n1

/-- **After `col(FP, 0)`** (label 1396). -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 n1 n2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ n1 ++ n2) r M g lv ∧
    TK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) {} [] ∧ FormAtH M (sl V.sp 0x538) (colRust 0 1) n1 ∧
    FormAtH M (sl V.sp 0x460) (colRust 1 0) n2

/-- **After `state_derived`** (label 1401): `sF0` at `sp + 0x120`. -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF) r M g lv ∧ TK V r M bK b0 b1 ∧
    FlushesAtH M (sl V.sp 0x120) sF0 bF

/-- **After the operands' buffer and `col(O, 0)`** (label 1420). -/
def S4 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ob c0, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0) r M g lv ∧
    TK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) sF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0x4c0) (sOps.getD 0 {}) c0

/-- **After `col(K[0], 0)`** (label 1425). -/
def S5 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ob c0 c1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1) r M g lv ∧
    TK V r M bK b0 b1 ∧ FlushesAtH M (sl V.sp 0x120) sF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0x4c0) (sOps.getD 0 {}) c0 ∧ FormAtH M (sl V.sp 0x508) (sOps.getD 1 {}) c1

variable {V : Ent} {L : Link} {need : Nat}

theorem RK.of_abi {sp : Word} {r r' : Reg → Word} (h : AbiRegs sp r r') : RK r r' := by
  obtain ⟨-, a8, a9, -, a19, -, a21, -, a23, a24, a25, -, -⟩ := h
  exact ⟨a8, a9, a19, a21, a23, a24, a25⟩

theorem RK.trans {r r' r'' : Reg → Word} (h : RK r r') (h' : RK r' r'') : RK r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.1.trans h.2.2.2.2.2.1, h'.2.2.2.2.2.2.trans h.2.2.2.2.2.2⟩

/-- **`TK` kept** by a call or an allocation that keeps the frame slots below `0xc0` and the tables' blocks. -/
theorem TK.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK b0 b1 : List Hole}
    (h : TK V r Ms bK b0 b1) (hK : KpO V lk o n Ms M) (hw : 0xc0 ≤ o) (hbs : ∀ b ∈ bK ++ b0 ++ b1, b ∈ lk)
    (hr : RK r r') : TK V r' M bK b0 b1 := by
  obtain ⟨⟨h9, h8⟩, h23, hKe, hT0, hT1⟩ := h
  obtain ⟨r8, r9, r19, r21, r23, r24, r25⟩ := hr
  refine ⟨⟨r9.trans h9, r8.trans h8⟩, r23.trans h23,
    hK.kept (by omega) hKe (fun b hb => hbs b (by simp [hb])) r21 r19, ?_, ?_⟩
  · rw [r24]; exact hK.tabAt (by decide) (by omega) hT0 fun b hb => hbs b (by simp [hb])
  · rw [r25]; exact hK.tabAt (by decide) (by omega) hT1 fun b hb => hbs b (by simp [hb])

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + 0x460`**, `used` updated after it: `Base` at
`D + alignSize s` with the block added, and `KpO` for the blocks in use before. -/
theorem alloc460 (hO : Ok V L need) {D s : Nat} {B : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1120#64 ∨ a = V.sp + 1120#64 + 8 ∨
      a = V.sp + 1120#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v)) (hc : m1.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' (m1.setMem 2684362760#64 v)
      g' (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv 0x460 24 M (m1.setMem 2684362760#64 v) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have e0 : (V.sp + 1120#64).toNat = V.sp.toNat + 0x460 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1120#64 + 8).toNat = V.sp.toNat + 0x468 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + 1120#64 + 16).toNat = V.sp.toNat + 0x470 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x460 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x460 + 24) r M) M (m1.setMem 2684362760#64 v) := by
    refine (hf1.mono fun a ha => ?_).setMem ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
  exact base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) (by decide) (by decide)
    hD.mem (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst
    (by simp only [MachineState.code_setMem, hc]) h2

/-! ## The tails, from each call -/

/-- **Label 1390**: `col(PC, 1)` into `sp + 0x538`, to `S1`. -/
theorem tail0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK b0 b1 : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1) r M g lv) (hT : TK V r M bK b0 b1)
    (hFl : FlushesAtH M (sl V.sp 0x120) {} []) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RK r r1)
    (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = 0#64) (h12 : r1 .x12 = 1#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ b0 ++ b1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x538) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, b0, b1, bc, hB',
      hT.keep hK (by decide) hin (hr.trans (RK.of_abi habi)),
      hK.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 1395**: `col(FP, 0)` into `sp + 0x460`, to `S2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h10 : r1 .x10 = sl V.sp 0x460) (h11 : r1 .x11 = 1#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S2 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, b0, b1, n1, hB, hT, hFl, hN⟩ := hC
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ n1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, b0, b1, n1, bc, hB',
      hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) (hr.trans (RK.of_abi habi)),
      hK.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil),
      hK.form (by decide) (by decide) hN (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 1400**: `state_derived(&mut sp[0x120], sp[0x538], sp[0x460])` on `Flushes::default()`, to `S3`. -/
theorem tail2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RK r r1) (h10 : r1 .x10 = sl V.sp 0x120) (h11 : r1 .x11 = sl V.sp 0x538)
    (h12 : r1 .x12 = sl V.sp 0x460) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.stateDerived.idx)
    (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S3 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, b0, b1, n1, n2, hB, hT, hFl, hN, hFp⟩ := hC
  refine stateDerived_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ b0 ++ b1) (bF := [])
    (List.Perm.of_eq (by simp)) hi hc (o := 0x120) (o1 := 0x538) (o2 := 0x460) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h10 h11 h12 hFl hN hFp
    fun r' M' g' lv' bs hB' hF' habi hK => k r' M' g' lv' ⟨bK, b0, b1, bs, hB',
      hT.keep hK (by decide) (fun b hb => hb) (hr.trans (RK.of_abi habi)), hF'⟩

/-- **Label 1419**: after the operands' buffer, `col(O, 0)` into `sp + 0x4c0`, to `S4`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK b0 b1 bF : List Hole}
    {ob : Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ b0 ++ b1 ++ bF ++ [ob]) r M g lv)
    (hT : TK V r M bK b0 b1) (hFl : FlushesAtH M (sl V.sp 0x120) sF0 bF) (hob : OpBuf (r .x20) ob)
    (h10 : r .x10 = sl V.sp 0x4c0) (h11 : r .x11 = 2#64) (h12 : r .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S4 V (D + colP) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS hB hi hc (o := 0x4c0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, -, -, -, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, b0, b1, bF, ob, bc, hB',
    hT.keep hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) (RK.of_abi habi),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [a20]; exact hob, ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 1424**: `col(K[0], 0)` into `sp + 0x508`, to `S5`. -/
theorem tail4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S4 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h20 : r1 .x20 = r .x20) (h10 : r1 .x10 = sl V.sp 0x508) (h11 : r1 .x11 = 3#64)
    (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, S5 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, b0, b1, bF, ob, c0, hB, hT, hFl, hob, hc0⟩ := hC
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x508) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, -, -, -, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, b0, b1, bF, ob, c0, bc, hB',
    hT.keep hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
      (hr.trans (RK.of_abi habi)),
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [a20, h20]; exact hob,
    hK.form (by decide) (by decide) hc0 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 1429**: `col(K[1], 0)` into `sp + 0x538`, to `CS1`. -/
theorem tail5 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S5 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h20 : r1 .x20 = r .x20) (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = 4#64)
    (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : From V (V.on CS1 (D + colP)) pc') : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, b0, b1, bF, ob, c0, c1, hB, hT, hFl, hob, hc0, hc1⟩ := hC
  have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x538) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, -, -, -, -, -, -⟩ := id habi
  obtain ⟨hA, h23, hKe, hT0, hT1⟩ := hT.keep hK (by decide)
    (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) (hr.trans (RK.of_abi habi))
  refine k r' M' g' lv' ⟨bK, b0, b1, bF, ob, c0, c1, bc, hB', hA, h23, hKe, hT0, hT1,
    hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    by rw [a20, h20]; exact hob,
    hK.form (by decide) (by decide) hc0 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
    hK.form (by decide) (by decide) hc1 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 1386 to 1389**: `col(PC, 1)`'s arguments. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CF D r M g lv)
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V 2782 r M) : At V 2772 r M := by
  obtain ⟨bK, b0, b1, hB, hAlc, h23, hKe, hT0, hT1, hFl⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [2781]
  exact tail0 hO hP hS hB ⟨hAlc, h23, hKe, hT0, hT1⟩ hFl (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s79 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1391 to 1394**: `col(FP, 0)`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + colP) r M g lv → At V 2792 r M) : At V 2782 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [2791]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s80 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1396 to 1399**: `state_derived`'s arguments. -/
theorem seg2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V 2802 r M) : At V 2792 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [2801]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.stateDerived hL.s81 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1401 to 1418**: the operands' buffer allocated (halting on `Err`, the part's stop), its pointer in
`s4`, `used` updated, `col(O, 0)`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0x78 + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv)
    (k : ∀ r M g lv, S4 V (D + alignSize 0x78 + colP) r M g lv → At V 2840 r M) : At V 2802 r M := by
  obtain ⟨bK, b0, b1, bF, hB, hT, hFl⟩ := hC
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
  rv_symTH hp stop [2839] with [hL] using [ha, hH]
  · exact hB.static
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
    obtain ⟨hB', hK⟩ := alloc460 hO hB hret1_14 hD hst hret1_17 (Tactic.rf_get_x2 ..)
    have hin : ∀ b ∈ bK ++ b0 ++ b1 ++ bF, b ∈ lv := fun b hb =>
      hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
    exact tailA hO hP hS hB' (hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb))
        ⟨(Tactic.rf_get_x8 ..).trans hT.1.2.symm, (Tactic.rf_get_x9 ..).trans hT.1.1.symm, Tactic.rf_get_x19 ..,
          Tactic.rf_get_x21 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩)
      (hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (List.mem_append_right _ hb)))
      ⟨by rw [Tactic.rf_get_x20 ..], rfl, by rw [Tactic.rf_get_x20 ..]; exact hal8⟩
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
      (callee_site hL.col hL.s83 (Tactic.rf_get_x1 ..)) rfl k
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show (120#64 : Word).toNat = 120 from rfl]
    omega

/-! ## The last two `col`s -/

set_option rv_sym.heap true in
/-- **Labels 1420 to 1423**: `col(K[0], 0)`'s arguments. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S4 V D r M g lv)
    (k : ∀ r M g lv, S5 V (D + colP) r M g lv → At V 2850 r M) : At V 2840 r M := by
  obtain ⟨_, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [2849]
  exact tail4 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x20 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s84 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1425 to 1428**: `col(K[1], 0)`'s arguments. -/
theorem seg5 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S5 V D r M g lv)
    (k : From V (V.on CS1 (D + colP)) 2860) : At V 2850 r M := by
  obtain ⟨_, _, _, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [2859]
  exact tail5 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x20 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s85 (Tactic.rf_get_x1 ..)) rfl k

end T17

open T17 in
theorem gT17 : GT17 cT17 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + colP + colP + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length +
      (alignSize 0x78 + colP) + colP + colP = D + cT17 := by unfold cT17; omega
  refine seg0 hO' (by unfold cT17; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO' (by unfold cT17; omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT17; omega) hS h fun r M g lv h => ?_
  refine segA hO' (by unfold cT17; omega) hS h fun r M g lv h => ?_
  rw [Nat.add_assoc _ (alignSize 0x78) colP] at h
  refine seg4 hO' (by unfold cT17; omega) hS h fun r M g lv h => ?_
  refine seg5 hO' (by omega) hS h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT17
