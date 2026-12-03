/-
  Rv64mcFaithful.ProofF.Keccak.Open.PInner

  **`InnerGoal`: one position of `keccak::open`'s inner loop** (labels 1188 to 1801, 614 straight-line
  instructions): the weight's limbs loaded, `scale * weight` computed with `clmul` inlined (three carry-less products,
  each as `clmul_low` of the operands and of their bit reversals, against the scale's 24 pieces in the frame), reduced,
  and added into the row; then to the next position or the lane's latch.

  The position runs in four stages, cut where few registers are live (labels 1360, 1513 and 1702): `inner_proof` to
  1360, `inner_s1` to 1513, `inner_s2` to 1702, `inner_s3` to the latch's branch and the two exits. Each stage lemma
  starts from the executor's state at its cut: the stores so far (the dead ones as variables), and the live registers
  and slots named by their Model values, the partial masked-product sums by `clZ0` .. `clZ3` (`Open/ModelCl.lean`).
  Within a stage, the executor stops where a register's value is one whole `clmul_low` or a bit reversal, and names it
  (`total_upd`), so that no term grows past one product.

  ## Main results

  * `inner_s1`, `inner_s2`, `inner_s3`, `inner_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PInnerClose
import Rv64mcFaithful.ProofF.Keccak.Open.ModelProd
import Rv64mcFaithful.ProofF.Keccak.Open.ModelCl
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- A register named by `clmul_low`: the pieces and masks read, the operands generalized, the product unfolded. -/
macro "cl_name" q0:term:max q1:term:max q2:term:max q3:term:max a:term:max b:term:max : tactic => `(tactic| (
  rv_mem
  rw [$q0:term, $q1:term, $q2:term, $q3:term]
  (try rw [mm720]); (try rw [mm712]); (try rw [mm704])
  generalize $a = A
  generalize $b = B
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
  ac_rfl))

set_option hygiene false in
/-- A register or slot named by `clmul_low` or by class sums (`clZ0` .. `clZ3`): the pieces and masks read, the
operands generalized, the products and the sums unfolded. -/
macro "cz_name" a:term:max b:term:max : tactic => `(tactic| (
  rv_mem
  (try simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20,
    q21, q22, q23, mm704, mm712, mm720])
  generalize $a = A
  generalize $b = B
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, clZ0, clZ1, clZ2, clZ3]
  ac_rfl))

set_option hygiene false in
/-- A register named by a reversal (or its first three stages): the masks read, the network unfolded. -/
macro "rev_name" : tactic => `(tactic| (
  rv_mem
  (try rw [mm664]); (try rw [mm672]); (try rw [mm680]); (try rw [mm688]); (try rw [mm696])
  simp only [swapBits, bswap]
  try ac_rfl))

set_option hygiene false in
/-- A register named by the reversal of a `clmul_low` whose network started before the stage. -/
macro "rv_rev" : tactic => `(tactic| (
  rv_mem
  (try rw [mm664]); (try rw [mm672]); (try rw [mm680]); (try rw [mm688]); (try rw [mm696])
  rw [← reverse_net (Model.clmulLow _ _)]
  simp only [swapBits, bswap]))

set_option hygiene false in
/-- What every stage reads off `InnerAt` and `Fx`: the frame, the windows, the weights' pointer `P`. -/
macro "inner_pre1" : tactic => `(tactic| (
  have G : Geo X := Geo.of he F hE
  subst he
  have hI0 := hI
  obtain ⟨⟨⟨h2, hfr⟩, hal, hhd, hW, hmk, hmid, hWne⟩, hseg, hlane, hz, h88, h90, hpS, h168, h170, h178, h188, hpT,
    h13, h11, hrow⟩ := hI
  obtain ⟨m298, m2a0, m2a8, m2b0, m2b8, m2c0, m2c8, m2d0, m180, h7, h23, h24, h25⟩ := hmk
  obtain ⟨hWl, hWb, hWt, hWa⟩ := hW
  have hp := F.hp
  have hL := F.hL
  have hwin := F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  have hal16 := F.al
  have htop : 0x770 ≤ X.top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFW, hSt, hcode, -⟩ := hfr
  obtain ⟨hkW, hch⟩ := chunk_getD X.W hz
  set P := M.getMem (X.at_ 0x70) with hP
  have hPl := P.isLt))

set_option hygiene false in
/-- The masks and the scale's pieces as the code reads them; the entry's facts hidden from the executor. -/
macro "inner_pre2" : tactic => `(tactic| (
  have mm664 : M.getMem (X.sp + 664#64) = 0xff00#64 := m298
  have mm672 : M.getMem (X.sp + 672#64) = 0x0f0f0f0f0f0f0f0f#64 := m2a0
  have mm680 : M.getMem (X.sp + 680#64) = 0xff000000#64 := m2a8
  have mm688 : M.getMem (X.sp + 688#64) = 0x3333333333333333#64 := m2b0
  have mm696 : M.getMem (X.sp + 696#64) = 0x5555555555555555#64 := m2b8
  have mm704 : M.getMem (X.sp + 704#64) = 0x8888888888888888#64 := m2c0
  have mm712 : M.getMem (X.sp + 712#64) = 0x4444444444444444#64 := m2c8
  have mm720 : M.getMem (X.sp + 720#64) = 0x1111111111111111#64 := m2d0
  have q0 : M.getMem (X.sp + 584#64) = (pieces sc).getD 0 0#64 := hpT 0 (by decide)
  have q1 : M.getMem (X.sp + 576#64) = (pieces sc).getD 1 0#64 := hpT 1 (by decide)
  have q2 : M.getMem (X.sp + 568#64) = (pieces sc).getD 2 0#64 := hpT 2 (by decide)
  have q3 : M.getMem (X.sp + 560#64) = (pieces sc).getD 3 0#64 := hpT 3 (by decide)
  have q4 : M.getMem (X.sp + 552#64) = (pieces sc).getD 4 0#64 := hpT 4 (by decide)
  have q5 : M.getMem (X.sp + 544#64) = (pieces sc).getD 5 0#64 := hpT 5 (by decide)
  have q6 : M.getMem (X.sp + 536#64) = (pieces sc).getD 6 0#64 := hpT 6 (by decide)
  have q7 : M.getMem (X.sp + 528#64) = (pieces sc).getD 7 0#64 := hpT 7 (by decide)
  have q8 : M.getMem (X.sp + 520#64) = (pieces sc).getD 8 0#64 := hpT 8 (by decide)
  have q9 : M.getMem (X.sp + 512#64) = (pieces sc).getD 9 0#64 := hpT 9 (by decide)
  have q10 : M.getMem (X.sp + 504#64) = (pieces sc).getD 10 0#64 := hpT 10 (by decide)
  have q11 : M.getMem (X.sp + 496#64) = (pieces sc).getD 11 0#64 := hpT 11 (by decide)
  have q12 : M.getMem (X.sp + 488#64) = (pieces sc).getD 12 0#64 := hpT 12 (by decide)
  have q13 : M.getMem (X.sp + 480#64) = (pieces sc).getD 13 0#64 := hpT 13 (by decide)
  have q14 : M.getMem (X.sp + 472#64) = (pieces sc).getD 14 0#64 := hpT 14 (by decide)
  have q15 : M.getMem (X.sp + 464#64) = (pieces sc).getD 15 0#64 := hpT 15 (by decide)
  have q16 : M.getMem (X.sp + 456#64) = (pieces sc).getD 16 0#64 := hpT 16 (by decide)
  have q17 : M.getMem (X.sp + 448#64) = (pieces sc).getD 17 0#64 := hpT 17 (by decide)
  have q18 : M.getMem (X.sp + 440#64) = (pieces sc).getD 18 0#64 := hpT 18 (by decide)
  have q19 : M.getMem (X.sp + 432#64) = (pieces sc).getD 19 0#64 := hpT 19 (by decide)
  have q20 : M.getMem (X.sp + 424#64) = (pieces sc).getD 20 0#64 := hpT 20 (by decide)
  have q21 : M.getMem (X.sp + 416#64) = (pieces sc).getD 21 0#64 := hpT 21 (by decide)
  have q22 : M.getMem (X.sp + 408#64) = (pieces sc).getD 22 0#64 := hpT 22 (by decide)
  have q23 : M.getMem (X.sp + 400#64) = (pieces sc).getD 23 0#64 := hpT 23 (by decide)
  simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.getD_cons_succ, List.getD_cons_zero]
        at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
  have hz64 : z < 64 := lt_of_lt_of_le hz (chunk_length_le X.W lane)
  replace G : True → Geo X := fun _ => G
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE))

set_option hygiene false in
/-- The row's word pair `z` apart from the scratch slots, for the reads after the stores. -/
macro "inner_rowne" : tactic => `(tactic| (
  have hr1 : (X.at_ (760 + 16 * z)).toNat = X.top.toNat - 0x770 + (760 + 16 * z) :=
    fr_toNat htop (by omega)
  have hr0 : (X.at_ (760 + 16 * z) + 18446744073709551608#64).toNat = X.top.toNat - 0x770 + (752 + 16 * z) := by
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) rfl (by omega), hr1]; omega
  have nr592 : X.sp + 592#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 592) (by norm_num)]; omega)
  have ns592 : X.sp + 592#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 592) (by norm_num)]; omega)
  have nr600 : X.sp + 600#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 600) (by norm_num)]; omega)
  have ns600 : X.sp + 600#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 600) (by norm_num)]; omega)
  have nr608 : X.sp + 608#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 608) (by norm_num)]; omega)
  have ns608 : X.sp + 608#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 608) (by norm_num)]; omega)
  have nr616 : X.sp + 616#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 616) (by norm_num)]; omega)
  have ns616 : X.sp + 616#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 616) (by norm_num)]; omega)
  have nr624 : X.sp + 624#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 624) (by norm_num)]; omega)
  have ns624 : X.sp + 624#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 624) (by norm_num)]; omega)
  have nr632 : X.sp + 632#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 632) (by norm_num)]; omega)
  have ns632 : X.sp + 632#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 632) (by norm_num)]; omega)
  have nr640 : X.sp + 640#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 640) (by norm_num)]; omega)
  have ns640 : X.sp + 640#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 640) (by norm_num)]; omega)
  have nr648 : X.sp + 648#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 648) (by norm_num)]; omega)
  have ns648 : X.sp + 648#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 648) (by norm_num)]; omega)
  have nr656 : X.sp + 656#64 ≠ X.at_ (760 + 16 * z) + 18446744073709551608#64 :=
    ne_toNat (by rw [hr0, fr_toNat htop (o := 656) (by norm_num)]; omega)
  have ns656 : X.sp + 656#64 ≠ X.at_ (760 + 16 * z) :=
    ne_toNat (by rw [hr1, fr_toNat htop (o := 656) (by norm_num)]; omega)))

/-! ## From label 1702: the middle product's tail, the reduction, the row, the exits -/

-- four executor runs (100 instructions) and the two exits' closers, about 1.5 times the measured use
set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 1702 to the exits**: the middle product's classes in `x10`, `x12`, `x15`, its reversed product in `x14`,
the low product, the high product and its reversed one's first stages in the slots. -/
theorem inner_s3 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} {seg lane z : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hI : InnerAt X slot v' t' seg lane z r M)
    (hk1 : ∀ r' M', InnerAt X slot v' t' seg lane (z + 1) r' M' → AtO p i Q ret X.top rest 2376 r' M')
    (hk2 : ∀ r' M', LatchAt X slot v' t' seg lane r' M' → AtO p i Q ret X.top rest 3604 r' M')
    {w : Model.Limbs} {sc : E} (hw : w = Model.limbs (X.W.getD (64 * lane + z) 0))
    (hsc : sc = scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)
    {R : Reg → Word} {a1 a2 a3 a4 a5 a6 a7 a8 a9 v : Word}
    (hv : v = ((w.2 &&& M.getMem (X.sp + 704#64)) * M.getMem (X.sp + 520#64) ^^^
      (w.2 &&& M.getMem (X.sp + 712#64)) * M.getMem (X.sp + 512#64) ^^^
      ((w.2 &&& 0x2222222222222222#64) * M.getMem (X.sp + 504#64) ^^^
      (w.2 &&& M.getMem (X.sp + 720#64)) * M.getMem (X.sp + 496#64))) &&& M.getMem (X.sp + 704#64))
    (hR : R .x1 = M.getMem (X.sp + 664#64) ∧ R .x2 = X.sp ∧ R .x7 = M.getMem (X.sp + 704#64) ∧
      R .x10 = (clZ0 (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& M.getMem (X.sp + 720#64) |||
        clZ1 (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& 0x2222222222222222#64) ∧
      R .x12 = (clZ2 (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& M.getMem (X.sp + 712#64)) ∧
      R .x13 = X.at_ (760 + 16 * z) ∧
      R .x14 = Model.clmulLow (w.2 ^^^ w.1).reverse ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse ∧
      R .x15 = (clZ3 (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& M.getMem (X.sp + 704#64)) ∧
      R .x21 = M.getMem (X.sp + 688#64) ∧ R .x23 = M.getMem (X.sp + 712#64) ∧ R .x24 = 0x2222222222222222#64 ∧
      R .x25 = M.getMem (X.sp + 720#64) ∧ R .x27 = 0xff0000#64) :
    AtO p i Q ret X.top rest 3404 R
      ((((((((((((((((M.setMem (X.sp + 648#64) (X.at_ (760 + 16 * z))).setMem (X.sp + 656#64)
        (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8))).setMem (X.sp + 624#64) a1).setMem
        (X.sp + 632#64) a2).setMem (X.sp + 640#64) a3).setMem (X.sp + 640#64) a4).setMem (X.sp + 640#64)
        (Model.clmulLow w.1 (Model.limbs sc).1)).setMem (X.sp + 632#64)
        (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse).reverse).setMem (X.sp + 616#64) a5).setMem
        (X.sp + 624#64) a6).setMem (X.sp + 608#64) a7).setMem (X.sp + 624#64) v).setMem (X.sp + 616#64)
        (Model.clmulLow w.2 (Model.limbs sc).2)).setMem (X.sp + 608#64)
        (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
          (bswap (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse))))).setMem (X.sp + 600#64) a8).setMem
        (X.sp + 592#64) a9) := by
  inner_pre1
  rw [← hsc] at hpT
  inner_pre2
  inner_rowne
  have hw' : w = Model.limbs X.W[64 * lane + z] := by
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkW, Option.getD_some]
  unfold AtO
  subst hv
  rv_introT hR
  rv_symTH hp stop [3466] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x16 (v := (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse).reverse) ?_ ?_
  · rv_mem
    rw [mm696]
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  rv_symTH hp stop [3480] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x10 (v := Model.clmulLow (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)) ?_ ?_
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  rv_symTH hp stop [3504] with [hL]
  refine total_upd .x12 (v := (Model.clmulLow (w.2 ^^^ w.1).reverse ((Model.limbs sc).1 ^^^ (Model.limbs
      sc).2).reverse).reverse) ?_ ?_
  · rv_mem
    rw [mm664, mm672, mm680, mm688, mm696, ← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  subst hw' hsc
  rv_symTH hp stop [3604] with [hL]
  all_goals try fr_side htop hwin hcode
  all_goals first | refine hk1 _ _ ?_ | refine hk2 _ _ ?_
  all_goals have hspN := sp_toNat htop
  · refine inner_back (hE' trivial) (G trivial) hTK hI0 ?_ (by simp only [MachineState.code_setMem])
      ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ hc
      (inner_hv hrow htop hz64 hkW (row_c0 _ _ _ _ _)
        (row_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ mm704 mm712 mm720 mm696 q8 q9 q10 q11))
    · have hF0 : FrameW (ScratchZ X z) M M := FrameW.refl _ M
      rv_frameTH
    all_goals rv_mem
    · rfl
    · exact mm704
    · exact mm712
    · rfl
    · exact mm720
    · rfl
    · rfl
  · refine inner_latch (hE' trivial) (G trivial) hTK hI0 ?_ (by simp only [MachineState.code_setMem])
      ⟨?_, ?_, ?_, ?_, ?_⟩ hc
      (inner_hv hrow htop hz64 hkW (row_c0 _ _ _ _ _)
        (row_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ mm704 mm712 mm720 mm696 q8 q9 q10 q11))
    · have hF0 : FrameW (ScratchZ X z) M M := FrameW.refl _ M
      rv_frameTH
    all_goals rv_mem
    · rfl
    · exact mm704
    · exact mm712
    · rfl
    · exact mm720

/-! ## From label 1513: the high word's product, the middle product's operands -/

-- four executor runs (189 instructions), about 1.5 times the measured use
set_option maxHeartbeats 220000 in
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 1513 to 1702**: the high product's reversed one in `x12`, three of its classes in `x11`, `x14`, `x16` and
the fourth in slot `0x270`, the low product and its reversed one in the slots. -/
theorem inner_s2 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} {seg lane z : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hI : InnerAt X slot v' t' seg lane z r M)
    (hk1 : ∀ r' M', InnerAt X slot v' t' seg lane (z + 1) r' M' → AtO p i Q ret X.top rest 2376 r' M')
    (hk2 : ∀ r' M', LatchAt X slot v' t' seg lane r' M' → AtO p i Q ret X.top rest 3604 r' M')
    {w : Model.Limbs} {sc : E} (hw : w = Model.limbs (X.W.getD (64 * lane + z) 0))
    (hsc : sc = scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)
    {R : Reg → Word} {a1 a2 a3 a4 a5 a6 v : Word} (hv : v = clZ1 w.2 (Model.limbs sc).2)
    (hR : R .x2 = X.sp ∧ R .x8 = M.getMem (X.sp + 664#64) ∧ R .x11 = clZ2 w.2 (Model.limbs sc).2 ∧
      R .x12 = Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse ∧ R .x14 = clZ3 w.2 (Model.limbs sc).2 ∧
      R .x16 = (clZ0 w.2 (Model.limbs sc).2 &&& M.getMem (X.sp + 720#64)) ∧ R .x19 = M.getMem (X.sp + 672#64) ∧
      R .x21 = w.1 ∧ R .x26 = 0x2222222222222222#64 ∧ R .x31 = w.2) :
    AtO p i Q ret X.top rest 3026 R
      (((((((((((M.setMem (X.sp + 648#64) (X.at_ (760 + 16 * z))).setMem (X.sp + 656#64)
        (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8))).setMem (X.sp + 624#64) a1).setMem
        (X.sp + 632#64) a2).setMem (X.sp + 640#64) a3).setMem (X.sp + 640#64) a4).setMem (X.sp + 640#64)
        (Model.clmulLow w.1 (Model.limbs sc).1)).setMem (X.sp + 632#64)
        (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse).reverse).setMem (X.sp + 616#64) a5).setMem
        (X.sp + 624#64) v).setMem (X.sp + 608#64) a6) := by
  inner_pre1
  rw [← hsc] at hpT
  inner_pre2
  unfold AtO
  subst hv
  rv_introT hR
  rv_symTH hp stop [3148] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x10 (v := Model.clmulLow w.2 (Model.limbs sc).2) ?_ ?_
  · cz_name (w.2) ((Model.limbs sc).2)
  rv_symTH hp stop [3152] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x12 (v := swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
    (bswap (Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse)))) ?_ ?_
  · rev_name
  rv_symTH hp stop [3264] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x16 (v := (w.2 ^^^ w.1).reverse) ?_ ?_
  · rv_mem
    rw [mm664, mm672, mm680, mm688, mm696, ← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [3404] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x14 (v := Model.clmulLow (w.2 ^^^ w.1).reverse ((Model.limbs sc).1 ^^^ (Model.limbs
      sc).2).reverse) ?_ ?_
  · cl_name q20 q21 q22 q23 ((w.2 ^^^ w.1).reverse) (((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse)
  refine inner_s3 hTK rfl F (hE' trivial) hI0 hk1 hk2 hw hsc ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cz_name (w.2) ((Model.limbs sc).2)
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  · rv_mem; rfl
  · rv_mem; rfl
  · cz_name (w.2 ^^^ w.1) ((Model.limbs sc).1 ^^^ (Model.limbs sc).2)
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl

/-! ## From label 1360: the low product's reversed one, the high word's reversal and reversed product -/

-- four executor runs (153 instructions), about 1.5 times the measured use
set_option maxHeartbeats 210000 in
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
/-- **Label 1360 to 1513**: the low product's reversed one through its first network stages in `x12`, two of the low
product's classes in `x10`, `x15` and the other two in slot `0x280`, the weight's limbs in `x21`, `x31`. -/
theorem inner_s1 (hTK : TrKeepT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} {seg lane z : Nat} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hI : InnerAt X slot v' t' seg lane z r M)
    (hk1 : ∀ r' M', InnerAt X slot v' t' seg lane (z + 1) r' M' → AtO p i Q ret X.top rest 2376 r' M')
    (hk2 : ∀ r' M', LatchAt X slot v' t' seg lane r' M' → AtO p i Q ret X.top rest 3604 r' M')
    {w : Model.Limbs} {sc : E} (hw : w = Model.limbs (X.W.getD (64 * lane + z) 0))
    (hsc : sc = scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)
    {R : Reg → Word} {a1 a2 a3 v : Word}
    (hv : v = (clZ0 w.1 (Model.limbs sc).1 &&& M.getMem (X.sp + 720#64) |||
      clZ1 w.1 (Model.limbs sc).1 &&& 0x2222222222222222#64))
    (hR : R .x1 = M.getMem (X.sp + 680#64) ∧ R .x2 = X.sp ∧
      R .x10 = (clZ3 w.1 (Model.limbs sc).1 &&& M.getMem (X.sp + 704#64)) ∧
      R .x12 = swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse)) ∧
      R .x15 = (clZ2 w.1 (Model.limbs sc).1 &&& M.getMem (X.sp + 712#64)) ∧
      R .x21 = w.1 ∧ R .x26 = 0x2222222222222222#64 ∧ R .x31 = w.2) :
    AtO p i Q ret X.top rest 2720 R
      ((((((M.setMem (X.sp + 648#64) (X.at_ (760 + 16 * z))).setMem (X.sp + 656#64)
        (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8))).setMem (X.sp + 624#64) a1).setMem
        (X.sp + 632#64) a2).setMem (X.sp + 640#64) a3).setMem (X.sp + 640#64) v) := by
  inner_pre1
  rw [← hsc] at hpT
  inner_pre2
  unfold AtO
  subst hv
  rv_introT hR
  rv_symTH hp stop [2794] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x14 (v := Model.clmulLow w.1 (Model.limbs sc).1) ?_ ?_
  · cz_name (w.1) ((Model.limbs sc).1)
  rv_symTH hp stop [2798] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x14 (v := (Model.clmulLow w.1.reverse (Model.limbs sc).1.reverse).reverse) ?_ ?_
  · rv_rev
  rv_symTH hp stop [2916] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x12 (v := w.2.reverse) ?_ ?_
  · rv_mem
    rw [mm664, mm672, mm680, mm688, mm696, ← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [3026] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x12 (v := Model.clmulLow w.2.reverse (Model.limbs sc).2.reverse) ?_ ?_
  · cl_name q12 q13 q14 q15 (w.2.reverse) ((Model.limbs sc).2.reverse)
  refine inner_s2 hTK rfl F (hE' trivial) hI0 hk1 hk2 hw hsc ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cz_name (w.2) ((Model.limbs sc).2)
  · rv_mem; rfl
  · rv_mem; rfl
  · cz_name (w.2) ((Model.limbs sc).2)
  · rv_mem; rfl
  · cz_name (w.2) ((Model.limbs sc).2)
  · cz_name (w.2) ((Model.limbs sc).2)
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl

/-! ## Labels 1188 to 1360: the weight's limbs, the low word's product -/

-- three executor runs (172 instructions), about 1.5 times the measured use
set_option maxHeartbeats 500000 in
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
theorem inner_proof (hTK : TrKeepT) (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (nS nE nC need : Nat) : InnerGoal env p i L nS nE nC need := by
  intro X Q ret rest slot v' t' seg lane z r M he F hE hI hk1 hk2
  inner_pre1
  have ha1 : (P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8)).toNat = P.toNat + 16 * (64 * lane + z) + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha0 : (P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) + 18446744073709551608#64).toNat =
      P.toNat + 16 * (64 * lane + z) := by
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) rfl (by omega), ha1]; omega
  have hlo : P.toNat + 16 * (64 * lane + z) + 8 < X.top.toNat - 0x770 := by omega
  have n1 := fr_ne (X := X) (o := 648) (a := P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) +
    18446744073709551608#64) htop (by norm_num) (by rw [ha0]; omega)
  have n2 := fr_ne (X := X) (o := 656) (a := P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) +
    18446744073709551608#64) htop (by norm_num) (by rw [ha0]; omega)
  have n3 := fr_ne (X := X) (o := 648) (a := P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8)) htop (by norm_num)
    (by rw [ha1]; omega)
  have n4 := fr_ne (X := X) (o := 656) (a := P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8)) htop (by norm_num)
    (by rw [ha1]; omega)
  set sc := scaleOf X.S (Model.eqKernelRust slot) X.first seg lane with hsc
  inner_pre2
  have hR := And.intro h2 (And.intro h7 (And.intro h23 (And.intro h24 (And.intro h25 (And.intro h13 h11)))))
  unfold AtO
  rv_introT hR
  have hk0 := (hWl.2 (64 * lane + z) (by simp; omega))
  simp only [List.getElem_map] at hk0
  set wl := Model.limbs X.W[64 * lane + z] with hwl
  have hwg : wl = Model.limbs (X.W.getD (64 * lane + z) 0) := by
    rw [hwl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkW, Option.getD_some]
  have e0 : P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) + 18446744073709551608#64 =
      P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (64 * lane + z)) + BitVec.ofNat 64 GenF.Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq; rw [ha0]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) =
      P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (64 * lane + z)) + BitVec.ofNat 64 GenF.Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq; rw [ha1]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw0 : M.getMem (P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) + 18446744073709551608#64) =
      wl.1 := by rw [e0]; exact hk0.1
  have hw1 : M.getMem (P + BitVec.ofNat 64 (1024 * lane + 16 * z + 8)) = wl.2 := by
    rw [e1]; exact hk0.2
  rv_symTH hp stop [2384] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x21 (v := wl.1) ?_ ?_
  · rv_mem; exact hw0
  refine total_upd .x31 (v := wl.2) ?_ ?_
  · rv_mem; exact hw1
  rv_symTH hp stop [2544] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x12 (v := wl.1.reverse) ?_ ?_
  · rv_mem
    rw [mm664, mm672, mm680, mm688, mm696, ← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [2648] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x12 (v := Model.clmulLow wl.1.reverse (Model.limbs sc).1.reverse) ?_ ?_
  · cl_name q4 q5 q6 q7 (wl.1.reverse) ((Model.limbs sc).1.reverse)
  rv_symTH hp stop [2720] with [hL]
  all_goals try fr_side htop hwin hcode
  refine inner_s1 hTK rfl F (hE' trivial) hI0 hk1 hk2 hwg hsc ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cz_name (wl.1) ((Model.limbs sc).1)
  · rv_mem; rfl
  · rv_mem; rfl
  · cz_name (wl.1) ((Model.limbs sc).1)
  · rev_name
  · cz_name (wl.1) ((Model.limbs sc).1)
  · rv_mem; rfl
  · rv_mem; rfl
  · rv_mem; rfl

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.inner_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.inner_proof
