/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerTac

  **What every stage of the plain loop's step reads off `InAt`** (`InnerGoal`'s proof, `EqKernel/Inner*.lean`): the
  frame's facts the executor needs (`inner_pre`), the pieces of `r = point[k]` and the masks as the code reads them,
  the two cursors' entries as numbers (`cur_toNat`), and the tactics that name a register or slot by its Model value
  (`cz_name`, `rv_name`, `rev_of`).

  ## Main results

  * `cur_toNat`
  * the tactics `inner_pre`, `nm_mem`, `nm_mask`, `cz_name`, `rv_name`, `rev_of`, `h_name`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerModel
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.Spec.Field

/-- **The step's cursors as numbers**: the low entry `j` and the high entry `2^k + j`, each word's address (`+ 8`)
and the entry's (`+ 8 - 8`), inside the buffer. -/
theorem cur_toNat {X : Ctx} {bO : Hole} {M : MachineState} {k j : Nat} (hOb : Ob X bO M) (hk : k < X.n)
    (hj : j < 2 ^ k) (hb : X.env.alloc.top ≤ 0x78000000) :
    (pw bO + BitVec.ofNat 64 (8 + 16 * j)).toNat = bO.addr + 8 + 16 * j ∧
      (pw bO + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64).toNat = bO.addr + 16 * j ∧
      (pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j))).toNat = bO.addr + 8 + 16 * (2 ^ k + j) ∧
      (pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) + 18446744073709551608#64).toNat =
        bO.addr + 16 * (2 ^ k + j) ∧
      bO.addr + 16 * (2 ^ k + j) + 16 ≤ X.env.alloc.top ∧ (pw bO).toNat = bO.addr := by
  obtain ⟨-, -, -, -, -, o6, -, -, -⟩ := hOb
  simp only [GenF.Layouts.E.byteSize] at o6
  have hN : 2 ^ k + j + 1 ≤ X.N := by
    have : 2 ^ (k + 1) ≤ 2 ^ X.n := Nat.pow_le_pow_right (by norm_num) hk
    unfold Ctx.N; rw [Nat.pow_succ] at this; omega
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hA1 : (pw bO + BitVec.ofNat 64 (8 + 16 * j)).toNat = bO.addr + 8 + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; omega
  have hT1 : (pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j))).toNat = bO.addr + 8 + 16 * (2 ^ k + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; omega
  refine ⟨hA1, ?_, hT1, ?_, by omega, hpw⟩
  · rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) rfl (by omega), hA1]; omega
  · rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) rfl (by omega), hT1]; omega

set_option hygiene false in
/-- **A stage's facts** from `he`, `F`, `hI` and the cursors' names `hAe`, `hTe`: the frame for the executor's side
goals, the cursors' entries as numbers, the pieces of `sc = point[k]` (`q0` .. `q23`) and the masks (`mm…`) as the
code reads them; `InAt` itself kept as `hI0`. -/
macro "inner_pre" : tactic => `(tactic| (
  have hI0 := hI
  obtain ⟨⟨hFr, hIn, hFix, hOb, hMk, hkn, h40, h48, hel⟩, hk8, hj, hPc, h158, h108, h160, h68, h11, h6, h9, h25,
    hH⟩ := hI
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hspN := sp_toNat htop
  obtain ⟨hA1, hA0, hT1, hT0, hbuf, hpw⟩ := cur_toNat hOb hkn hj hwf.2.2.2.2.2.2.1
  rw [hAe] at hA1 hA0
  rw [hTe] at hT1 hT0
  have ho4 := hOb.2.2.2.1
  have ho5 := hOb.2.2.2.2.1
  set sc := X.pt.getD k 0 with hsc
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22,
    p23⟩ := hPc
  have q0 : M.getMem (X.sp + 280#64) = (Model.limbs sc).1 &&& 0x1111111111111111#64 := p0
  have q1 : M.getMem (X.sp + 272#64) = (Model.limbs sc).1 &&& 0x2222222222222222#64 := p1
  have q2 : M.getMem (X.sp + 256#64) = (Model.limbs sc).1 &&& 0x4444444444444444#64 := p2
  have q3 : M.getMem (X.sp + 248#64) = (Model.limbs sc).1 &&& 0x8888888888888888#64 := p3
  have q4 : M.getMem (X.sp + 240#64) = (Model.limbs sc).1.reverse &&& 0x1111111111111111#64 := p4
  have q5 : M.getMem (X.sp + 232#64) = (Model.limbs sc).1.reverse &&& 0x2222222222222222#64 := p5
  have q6 : M.getMem (X.sp + 224#64) = (Model.limbs sc).1.reverse &&& 0x4444444444444444#64 := p6
  have q7 : M.getMem (X.sp + 216#64) = (Model.limbs sc).1.reverse &&& 0x8888888888888888#64 := p7
  have q8 : M.getMem (X.sp + 208#64) = (Model.limbs sc).2 &&& 0x1111111111111111#64 := p8
  have q9 : M.getMem (X.sp + 200#64) = (Model.limbs sc).2 &&& 0x2222222222222222#64 := p9
  have q10 : M.getMem (X.sp + 192#64) = (Model.limbs sc).2 &&& 0x4444444444444444#64 := p10
  have q11 : M.getMem (X.sp + 184#64) = (Model.limbs sc).2 &&& 0x8888888888888888#64 := p11
  have q12 : M.getMem (X.sp + 176#64) = (Model.limbs sc).2.reverse &&& 0x1111111111111111#64 := p12
  have q13 : M.getMem (X.sp + 168#64) = (Model.limbs sc).2.reverse &&& 0x2222222222222222#64 := p13
  have q14 : M.getMem (X.sp + 160#64) = (Model.limbs sc).2.reverse &&& 0x4444444444444444#64 := p14
  have q15 : M.getMem (X.sp + 152#64) = (Model.limbs sc).2.reverse &&& 0x8888888888888888#64 := p15
  have q16 : M.getMem (X.sp + 144#64) = ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& 0x1111111111111111#64 := p16
  have q17 : M.getMem (X.sp + 136#64) = ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& 0x2222222222222222#64 := p17
  have q18 : M.getMem (X.sp + 128#64) = ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& 0x4444444444444444#64 := p18
  have q19 : M.getMem (X.sp + 120#64) = ((Model.limbs sc).1 ^^^ (Model.limbs sc).2) &&& 0x8888888888888888#64 := p19
  have q20 : M.getMem (X.sp + 112#64) =
    ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse &&& 0x1111111111111111#64 := p20
  have q21 : M.getMem (X.sp + 96#64) =
    ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse &&& 0x2222222222222222#64 := p21
  have q22 : M.getMem (X.sp + 88#64) =
    ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse &&& 0x4444444444444444#64 := p22
  have q23 : M.getMem (X.sp + 80#64) =
    ((Model.limbs sc).1 ^^^ (Model.limbs sc).2).reverse &&& 0x8888888888888888#64 := p23
  obtain ⟨-, -, -, -, -, -, -, -, f170, f178, f180, f188, f190, f198⟩ := hFix
  have mm344 : M.getMem (X.sp + 344#64) = 0x0f0f0f0f0f0f0f0f#64 := h158
  have mm264 : M.getMem (X.sp + 264#64) = 0x3333333333333333#64 := h108
  have mm352 : M.getMem (X.sp + 352#64) = 0x5555555555555555#64 := h160
  have mm368 : M.getMem (X.sp + 368#64) = 0xff000000#64 := f170
  have mm376 : M.getMem (X.sp + 376#64) = 0x2222222222222222#64 := f178
  have mm384 : M.getMem (X.sp + 384#64) = 0x4444444444444444#64 := f180
  have mm392 : M.getMem (X.sp + 392#64) = 0xff00#64 := f188
  have mm400 : M.getMem (X.sp + 400#64) = 0x1111111111111111#64 := f190
  have mm408 : M.getMem (X.sp + 408#64) = 0x8888888888888888#64 := f198
  clear p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 h158 h108 h160 f170
    f178 f180 f188 f190 f198))

set_option hygiene false in
/-- The goal's reads resolved, the pieces and the masks read. -/
macro "nm_mem" : tactic => `(tactic| (
  rv_mem
  set_option linter.unusedSimpArgs false in
  try simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21,
    q22, q23, mm344, mm264, mm352, mm368, mm376, mm384, mm392, mm400, mm408]))

/-- A register or slot named by `clmul_low` or by class sums: the operands generalized, the products and the sums
unfolded. -/
macro "cz_name" a:term:max b:term:max : tactic => `(tactic| (
  nm_mem
  generalize $a = A
  generalize $b = B
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, clZ0, clZ1, clZ2, clZ3]
  try ac_rfl))

set_option hygiene false in
/-- The goal's reads resolved, the masks read. -/
macro "nm_mask" : tactic => `(tactic| (
  rv_mem
  set_option linter.unusedSimpArgs false in
  try simp only [mm344, mm264, mm352, mm368, mm376, mm384, mm392, mm400, mm408]))

/-- A register named by stages of a bit reversal of `y`, a value already named, generalized before the network is
unfolded. -/
macro "rv_name" y:term:max : tactic => `(tactic| (
  nm_mask
  generalize $y = Z
  simp only [swapBits, bswap]
  try ac_rfl))

/-- A register named by the bit reversal of `y`, a value already named. -/
macro "rev_of" y:term:max : tactic => `(tactic| (
  nm_mask
  rw [← reverse_net $y]
  generalize $y = Z
  simp only [swapBits, bswap]
  try ac_rfl))

set_option hygiene false in
/-- **A word of `h = v · r` as the code reduces it**, named by `Model.eMul` of `r`'s limbs and `v`'s (`w`): the
limbs generalized, the class sum and the reversals' top bits folded back (`clmulLow_shr63`, `reverse_shr63`), the
product split into its carry-less halves (`eMul_eq_halves`), the reduction normalized (`field_norm`). -/
macro "h_name" : tactic => `(tactic| (
  rv_mem
  generalize w.1 = a0
  generalize w.2 = a1
  generalize (Model.limbs sc).1 = b0
  generalize (Model.limbs sc).2 = b1
  try rw [← clmulLow_shr63, ← reverse_shr63, ← shr1_shl1]
  rw [eMul_eq_halves]
  simp only [Model.clmul, lo128_join, hi128_join]
  rw [clmulLow_comm b0 a0, clmulLow_comm b1 a1, clmulLow_comm b0.reverse a0.reverse,
    clmulLow_comm b1.reverse a1.reverse]
  try rw [clmulLow_comm (b0 ^^^ b1), clmulLow_comm (b0 ^^^ b1).reverse, BitVec.xor_comm a0 a1]
  field_norm
  simp only [shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), shr1_shl1_shr63, BitVec.zero_shiftLeft,
    BitVec.xor_zero, BitVec.zero_xor]
  ac_rfl))

end Rv64mc.ProofF.Multilinear.EqKernel
