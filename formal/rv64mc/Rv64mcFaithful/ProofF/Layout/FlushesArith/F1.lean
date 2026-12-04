/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.F1

  **F1 of `flushes_arith`** (`GF1`, labels 0 to 69): the prologue and `col(PC, 1)` (`F1Seg0.seg0`), `col(FP, 0)` into
  `sp + 0xf0`, `state_derived` on `Flushes::default()` at `sp + 0x18` (`state_step`), the operands' buffer (`0x78`
  bytes, the inlined allocation into `sp + 0xf0`, `halt` on `Err`, the part's stop), its pointer in `s4`, then
  `col(O_A, 0)`, `col(O_B, 0)`, `col(O_C, 0)` into `sp + 0xc0`, `0xd8`, `0x120`, to `C70`.

  ## Main definitions

  * `F1.S2` to `F1.S5`: the states after each call from the second on

  ## Main results

  * `F1.seg1` to `F1.seg5`: each segment up to its call, and the call
  * `gF1`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Drop
import Rv64mcFaithful.ProofF.Layout.FlushesArith.F1Seg0

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl OpBuf)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)

namespace F1

variable {V : Ent} {L : Link} {need : Nat}

/-- **After `col(FP, 0)`** (label 34): also `col(1, 0)` at `sp + 0xf0`. -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ n1 n2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (n1 ++ n2) r M g lv ∧ r .x18 = V.R0 .x12 ∧
    r .x19 = V.R0 .x11 ∧ FlushesAtH M (sl V.sp 0x18) {} [] ∧ FormAtH M (sl V.sp 0x120) (colRust 0 1) n1 ∧
    FormAtH M (sl V.sp 0xf0) (colRust 1 0) n2

/-- **After `state_derived`** (label 39): `aF0` at `sp + 0x18`. -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D bF r M g lv ∧ r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧
    FlushesAtH M (sl V.sp 0x18) aF0 bF

/-- **After `col(O_A, 0)`** (label 60): the operands' buffer at `s4`, `col(2, 0)` at `sp + 0xc0`. -/
def S4 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob c0, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ c0) r M g lv ∧ Alc r ∧
    r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧ FlushesAtH M (sl V.sp 0x18) aF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0xc0) (colRust 2 0) c0

/-- **After `col(O_B, 0)`** (label 65): also `col(3, 0)` at `sp + 0xd8`. -/
def S5 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob c0 c1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ c0 ++ c1) r M g lv ∧ Alc r ∧
    r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧ FlushesAtH M (sl V.sp 0x18) aF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl V.sp 0xc0) (colRust 2 0) c0 ∧ FormAtH M (sl V.sp 0xd8) (colRust 3 0) c1

/-- The allocator's registers after a call. -/
theorem alc_abi {r r' : Reg → Word} (hA : Alc r) (habi : AbiRegs V.sp r r') : Alc r' :=
  ⟨habi.2.2.2.2.2.2.2.1.trans hA.1, habi.2.1.trans hA.2⟩

/-- The operands' buffer after a call. -/
theorem opBuf_abi {r r' : Reg → Word} {ob : Hole} (h : OpBuf (r .x20) ob) (habi : AbiRegs V.sp r r') :
    OpBuf (r' .x20) ob := by
  rw [habi.2.2.2.2.2.1]; exact h

set_option rv_sym.heap true in
/-- **Labels 29 to 33**: `col(FP, 0)` into `sp + 0xf0`. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : F1Seg0.S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + colP) r M g lv → At V 68 r M) : At V 58 r M := by
  obtain ⟨n1, hB, h18, h19, hFl, hN⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ n1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [67]
  refine fa_col_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.col hL.s1 (Tactic.rf_get_x1 ..)) (o := 0xf0) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨n1, bc, hB',
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), habi.2.2.2.2.1.trans ((Tactic.rf_get_x19 ..).trans h19),
      hK.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil),
      hK.form (by decide) (by decide) hN hin, ?_⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 34 to 38**: `state_derived(&mut sp[0x18], sp[0x120], sp[0xf0])` on `Flushes::default()`. -/
theorem seg2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V 78 r M) : At V 68 r M := by
  obtain ⟨n1, n2, hB, h18, h19, hFl, hN, hFp⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [77]
  exact fa_stateDerived_call hO hP hS (base_regs hO' hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (Bo := []) (bF := []) (List.Perm.of_eq (by simp)) (by body_at)
    (callee_site hL.stateDerived hL.s2 (Tactic.rf_get_x1 ..)) (o := 0x18) (o1 := 0x120) (o2 := 0xf0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) hFl hN hFp fun r' M' g' lv' bs hB' hF' habi _ => k r' M' g' lv' ⟨bs, hB',
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), habi.2.2.2.2.1.trans ((Tactic.rf_get_x19 ..).trans h19),
      hF'⟩

set_option rv_sym.heap true in
/-- **Labels 39 to 59**: the allocator's registers, the operands' buffer allocated (halting on `Err`, the part's
stop), its pointer in `s4`, `used` updated, `col(O_A, 0)` into `sp + 0xc0`. -/
theorem seg3 (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0x78 + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv)
    (k : ∀ r M g lv, S4 V (D + alignSize 0x78 + colP) r M g lv → At V 120 r M) : At V 78 r M := by
  obtain ⟨bF, hB, h18, h19, hFl⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  unfold At
  rv_introT h2
  rv_symTH hp stop [119] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show (120#64 : Word).toNat = 120 from rfl]
    omega
  · simp only [hAl, BitVec.reduceAdd]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    simp only [show (120#64 : Word).toNat = 120 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hal8 := hD.al8
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 256#64)) (by rw [eA]; omega)
    obtain ⟨hB', hK⟩ := fa_allocS hO (o := 0xf0) (by decide) hB hret1_14 hD hst hret1_17 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x9 ..).trans hB.sret)
    have hin : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
    refine fa_col_call hO hP hS hB' (by body_at) (callee_site hL.col hL.s4 (Tactic.rf_get_x1 ..)) (o := 0xc0)
      (by decide) (by decide) (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB2 hF' habi hK2 => k r' M' g' lv'
        ⟨bF, _, bc, hB2, alc_abi ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x8 ..⟩ habi,
          habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18),
          habi.2.2.2.2.1.trans ((Tactic.rf_get_x19 ..).trans h19),
          hK2.flushes (by decide) (by decide) (hK.flushes (by decide) (by decide) hFl hin)
            (fun b hb => List.mem_cons_of_mem _ (hin b hb)), opBuf_abi ⟨by rw [Tactic.rf_get_x20 ..], rfl,
            by rw [Tactic.rf_get_x20 ..]; exact hal8⟩ habi, ?_⟩
    rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
    exact hF'

set_option rv_sym.heap true in
/-- **Labels 60 to 64**: `col(O_B, 0)` into `sp + 0xd8`. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S4 V D r M g lv)
    (k : ∀ r M g lv, S5 V (D + colP) r M g lv → At V 130 r M) : At V 120 r M := by
  obtain ⟨bF, ob, c0, hB, hA, h18, h19, hFl, hob, hc0⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF ++ [ob] ++ c0, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [129]
  refine fa_col_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.col hL.s5 (Tactic.rf_get_x1 ..)) (o := 0xd8) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bF, ob, c0, bc, hB',
      alc_abi ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), habi.2.2.2.2.1.trans ((Tactic.rf_get_x19 ..).trans h19),
      hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp [hb])),
      opBuf_abi (by rw [Tactic.rf_get_x20 ..]; exact hob) habi,
      hK.form (by decide) (by decide) hc0 (fun b hb => hin b (by simp [hb])), ?_⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 65 to 69**: `col(O_C, 0)` into `sp + 0x120`, to `C70`. -/
theorem seg5 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S5 V D r M g lv)
    (k : From V (V.on C70 (D + colP)) 140) : At V 130 r M := by
  obtain ⟨bF, ob, c0, c1, hB, hA, h18, h19, hFl, hob, hc0, hc1⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF ++ [ob] ++ c0 ++ c1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [139]
  refine fa_col_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.col hL.s6 (Tactic.rf_get_x1 ..)) (o := 0x120) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bF, ob, c0, c1, bc, hB',
      alc_abi ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      habi.2.2.2.1.trans ((Tactic.rf_get_x18 ..).trans h18), habi.2.2.2.2.1.trans ((Tactic.rf_get_x19 ..).trans h19),
      hK.flushes (by decide) (by decide) hFl (fun b hb => hin b (by simp [hb])),
      opBuf_abi (by rw [Tactic.rf_get_x20 ..]; exact hob) habi,
      hK.form (by decide) (by decide) hc0 (fun b hb => hin b (by simp [hb])),
      hK.form (by decide) (by decide) hc1 (fun b hb => hin b (by simp [hb])), ?_⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
  exact hF'

end F1

open F1 in
theorem gF1 : GF1 := by
  intro V L need hO hS hk
  have hO' := hO.toOk
  have eD : 0 + colP + colP + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length +
      alignSize 0x78 + colP + colP + colP = cF1 := by
    simp only [cF1, GenF.Layouts.Form.byteSize, Nat.reduceMul, List.length_nil]; omega
  refine F1Seg0.seg0 hO' (by omega) hS fun r M g lv h => ?_
  refine seg1 hO' (by omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by omega) hS h fun r M g lv h => ?_
  refine seg3 hO' (by omega) hS h fun r M g lv h => ?_
  refine seg4 hO' (by omega) hS h fun r M g lv h => ?_
  refine seg5 hO' (by omega) hS h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.gF1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.gF1
