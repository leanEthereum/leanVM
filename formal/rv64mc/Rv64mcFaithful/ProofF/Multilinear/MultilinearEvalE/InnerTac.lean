/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerTac

  **What the stages of one plain step share** (`InnerGoal`, labels 333 to 947): the cursors' words as numbers and
  the two elements read (`in_reads`), and the tactics that read `InAt`'s masks and pieces, close a frame access's side
  goals, and name a register by a carry-less product, its class sums or a bit reversal.

  ## Main results

  * `in_reads`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerClose
import Rv64mcFaithful.ProofF.Keccak.Open.ModelProd
import Rv64mcFaithful.ProofF.Keccak.Open.ModelCl
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)

variable {X : Ctx} {bO : Hole} {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat}
  {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link} {nN nM : Nat}

/-- **The step's cursors and reads**: elements `2j`, `2j + 1` at `a1 - 16 .. a1 + 8`, element `j` at `a2 - 8`, `a2`,
all below the frame. -/
theorem in_reads (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {k j : Nat} {r : Reg → Word}
    {M : MachineState} (hI : InAt X bO k j r M) :
    M.getMem (r .x11 + 18446744073709551600#64) = (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j) 0)).1 ∧
      M.getMem (r .x11 + 18446744073709551608#64) = (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j) 0)).2 ∧
      M.getMem (r .x11) = (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j + 1) 0)).1 ∧
      M.getMem (r .x11 + 8#64) = (Model.limbs ((stepAt X.mle X.pt k j).getD (2 * j + 1) 0)).2 ∧
      (r .x11 + 18446744073709551600#64).toNat = bO.addr + 32 * j ∧
      (r .x11 + 18446744073709551608#64).toNat = bO.addr + 32 * j + 8 ∧
      (r .x11).toNat = bO.addr + 32 * j + 16 ∧ (r .x11 + 8#64).toNat = bO.addr + 32 * j + 24 ∧
      (r .x12 + 18446744073709551608#64).toNat = bO.addr + 16 * j ∧ (r .x12).toNat = bO.addr + 16 * j + 8 ∧
      X.env.alloc.bottom ≤ bO.addr ∧ bO.addr + 32 * j + 32 ≤ X.env.alloc.top ∧ bO.addr % 8 = 0 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨hP, -, hj, -, -, -, -, -, -, h11, h12, -⟩ := hI
  obtain ⟨-, -, hSz, -, hOb, hk, -, -, -, hel⟩ := hP
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  rw [← he] at hroom
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  obtain ⟨-, -, -, o4, o5, o6⟩ := hOb
  simp only [GenF.Layouts.E.byteSize] at o6
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hph := pow_half (n := X.n) hk
  have hle : 2 ^ (X.n - k) ≤ X.t := by rw [hSz.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlen : (stepAt X.mle X.pt k j).length = 2 ^ (X.n - k) := by rw [stepAt_length, curAt_length hSz hk.le]
  have hx11 : (r .x11).toNat = bO.addr + 32 * j + 16 := by
    rw [h11]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  have hx12 : (r .x12).toNat = bO.addr + 16 * j + 8 := by
    rw [h12]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  have c0 : (r .x11 + 18446744073709551600#64).toNat = bO.addr + 32 * j := by
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 16) (by decide) (by omega), hx11]; omega
  have c1 : (r .x11 + 18446744073709551608#64).toNat = bO.addr + 32 * j + 8 := by
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) (by decide) (by omega), hx11]; omega
  have c3 : (r .x11 + 8#64).toNat = bO.addr + 32 * j + 24 := by
    rw [BitVec.toNat_add, hx11]; simp only [BitVec.toNat_ofNat, h64]; omega
  have rd : ∀ (q : Nat) (hq : q < (stepAt X.mle X.pt k j).length) (w w' : Word),
      w.toNat = bO.addr + 16 * q → w'.toNat = bO.addr + 16 * q + 8 →
      M.getMem w = (Model.limbs ((stepAt X.mle X.pt k j).getD q 0)).1 ∧
        M.getMem w' = (Model.limbs ((stepAt X.mle X.pt k j).getD q 0)).2 := by
    intro q hq w w' hw hw'
    obtain ⟨s0, s1⟩ := hel.2 q (by rw [List.length_map]; exact hq)
    rw [List.getElem_map] at s0 s1
    rw [List.getD_eq_getElem _ _ hq]
    rw [hlen] at hq
    refine ⟨Eq.trans (congrArg M.getMem (BitVec.eq_of_toNat_eq ?_)) s0,
      Eq.trans (congrArg M.getMem (BitVec.eq_of_toNat_eq ?_)) s1⟩
    · rw [hw]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, hpw, h64]
      omega
    · rw [hw']; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, hpw, h64]
      omega
  obtain ⟨r0, r1⟩ := rd (2 * j) (by omega) _ _ (by rw [c0]; omega) (by rw [c1]; omega)
  obtain ⟨r2, r3⟩ := rd (2 * j + 1) (by omega) _ _ (by rw [hx11]; omega) (by rw [c3]; omega)
  refine ⟨r0, r1, r2, r3, c0, c1, hx11, c3, ?_, hx12, o5, by omega, o4⟩
  rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) (by decide) (by omega), hx12]; omega

/-- **Element `j`'s limbs after the step**: the limbs of `cur[2j]` plus the Rust's product of `point[k]` and
`cur[2j] + cur[2j + 1]`. -/
theorem newAt_limbs {mle pt : List E} {k j : Nat} {A0 A1 B0 B1 R0 R1 : Word}
    (hA0 : (Model.limbs ((stepAt mle pt k j).getD (2 * j) 0)).1 = A0)
    (hA1 : (Model.limbs ((stepAt mle pt k j).getD (2 * j) 0)).2 = A1)
    (hB0 : (Model.limbs ((stepAt mle pt k j).getD (2 * j + 1) 0)).1 = B0)
    (hB1 : (Model.limbs ((stepAt mle pt k j).getD (2 * j + 1) 0)).2 = B1)
    (hR0 : (Model.limbs (pt.getD k 0)).1 = R0) (hR1 : (Model.limbs (pt.getD k 0)).2 = R1) :
    Model.limbs (newAt mle pt k j) = (A0 ^^^ (Model.eMul (R0, R1) (B0 ^^^ A0, B1 ^^^ A1)).1,
      A1 ^^^ (Model.eMul (R0, R1) (B0 ^^^ A0, B1 ^^^ A1)).2) := by
  subst hA0 hA1 hB0 hB1 hR0 hR1
  unfold newAt
  rw [mul_comm (_ + _) (pt.getD k 0), ← Model.eAdd_eq, ← Model.eMul_eq, ← Model.eAdd_eq]
  simp only [Model.eAdd, BitVec.xor_comm (Model.limbs ((stepAt mle pt k j).getD (2 * j + 1) 0)).1,
    BitVec.xor_comm (Model.limbs ((stepAt mle pt k j).getD (2 * j + 1) 0)).2]

set_option hygiene false in
/-- A side goal of the executor: a frame or copy access's window and alignment, no code at a store; never the main
goal. Reads `htop`, `hwin`, `hcode` and the cursors' numbers `c0 .. c3`, `d0`, `d1` of the context. -/
macro "in_side" : tactic => `(tactic|
  (fail_if_success show rvIsa.Total _ _ _ _ _) <;> first
  | (rw [inWindow_iff, fr_toNat htop (by norm_num)]; omega)
  | (rw [fr_toNat htop (by norm_num)]; omega)
  | (rw [inWindow_iff]; simp only [c0, c1, c2, c3, d0, d1]; omega)
  | (simp only [c0, c1, c2, c3, d0, d1]; omega)
  | (show noCodeAt _ _ _ = true
     (try simp only [Lprog.RiscV.noCodeAt_setMem])
     exact (WindowsH.after hwin hcode).noCodeAt (by rw [inWindow_iff, fr_toNat htop (by norm_num)]; omega)
      (by decide))
  | (show noCodeAt _ _ _ = true
     (try simp only [Lprog.RiscV.noCodeAt_setMem])
     exact (WindowsH.after hwin hcode).noCodeAt (by rw [inWindow_iff]; simp only [c0, c1, c2, c3, d0, d1]; omega)
      (by decide)))

set_option hygiene false in
/-- The prologue's masks and the pieces of `point[k] = (R0, R1)` as the code reads them, from `hFix` and `hPc`. -/
macro "in_facts" : tactic => `(tactic| (
  obtain ⟨-, -, -, -, -, -, -, -, m190, m198, m1a0, m1a8, m1b0, m1b8, m1c0, m1c8, m1d0⟩ := hFix
  have mm400 : M.getMem (X.sp + 400#64) = 0x3333333333333333#64 := m190
  have mm408 : M.getMem (X.sp + 408#64) = 0xff00#64 := m198
  have mm416 : M.getMem (X.sp + 416#64) = 0x1111111111111111#64 := m1a0
  have mm424 : M.getMem (X.sp + 424#64) = 0x2222222222222222#64 := m1a8
  have mm432 : M.getMem (X.sp + 432#64) = 0x4444444444444444#64 := m1b0
  have mm440 : M.getMem (X.sp + 440#64) = 0x5555555555555555#64 := m1b8
  have mm448 : M.getMem (X.sp + 448#64) = 0x0f0f0f0f0f0f0f0f#64 := m1c0
  have mm456 : M.getMem (X.sp + 456#64) = 0xff000000#64 := m1c8
  have mm464 : M.getMem (X.sp + 464#64) = 0x8888888888888888#64 := m1d0
  clear m190 m198 m1a0 m1a8 m1b0 m1b8 m1c0 m1c8 m1d0
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22,
    p23⟩ := hPc
  have q280 : M.getMem (X.sp + 280#64) = R0 &&& 0x1111111111111111#64 := p0
  have q272 : M.getMem (X.sp + 272#64) = R0 &&& 0x2222222222222222#64 := p1
  have q264 : M.getMem (X.sp + 264#64) = R0 &&& 0x4444444444444444#64 := p2
  have q256 : M.getMem (X.sp + 256#64) = R0 &&& 0x8888888888888888#64 := p3
  have q248 : M.getMem (X.sp + 248#64) = R0.reverse &&& 0x1111111111111111#64 := p4
  have q240 : M.getMem (X.sp + 240#64) = R0.reverse &&& 0x2222222222222222#64 := p5
  have q232 : M.getMem (X.sp + 232#64) = R0.reverse &&& 0x4444444444444444#64 := p6
  have q224 : M.getMem (X.sp + 224#64) = R0.reverse &&& 0x8888888888888888#64 := p7
  have q216 : M.getMem (X.sp + 216#64) = R1 &&& 0x1111111111111111#64 := p8
  have q208 : M.getMem (X.sp + 208#64) = R1 &&& 0x2222222222222222#64 := p9
  have q200 : M.getMem (X.sp + 200#64) = R1 &&& 0x4444444444444444#64 := p10
  have q192 : M.getMem (X.sp + 192#64) = R1 &&& 0x8888888888888888#64 := p11
  have q184 : M.getMem (X.sp + 184#64) = R1.reverse &&& 0x1111111111111111#64 := p12
  have q176 : M.getMem (X.sp + 176#64) = R1.reverse &&& 0x2222222222222222#64 := p13
  have q168 : M.getMem (X.sp + 168#64) = R1.reverse &&& 0x4444444444444444#64 := p14
  have q160 : M.getMem (X.sp + 160#64) = R1.reverse &&& 0x8888888888888888#64 := p15
  have q152 : M.getMem (X.sp + 152#64) = (R0 ^^^ R1) &&& 0x1111111111111111#64 := p16
  have q144 : M.getMem (X.sp + 144#64) = (R0 ^^^ R1) &&& 0x2222222222222222#64 := p17
  have q136 : M.getMem (X.sp + 136#64) = (R0 ^^^ R1) &&& 0x4444444444444444#64 := p18
  have q128 : M.getMem (X.sp + 128#64) = (R0 ^^^ R1) &&& 0x8888888888888888#64 := p19
  have q120 : M.getMem (X.sp + 120#64) = (R0 ^^^ R1).reverse &&& 0x1111111111111111#64 := p20
  have q112 : M.getMem (X.sp + 112#64) = (R0 ^^^ R1).reverse &&& 0x2222222222222222#64 := p21
  have q104 : M.getMem (X.sp + 104#64) = (R0 ^^^ R1).reverse &&& 0x4444444444444444#64 := p22
  have q96 : M.getMem (X.sp + 96#64) = (R0 ^^^ R1).reverse &&& 0x8888888888888888#64 := p23
  clear p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23))

set_option hygiene false in
/-- A register named by `clmul_low` or its class sums (`clZ0` .. `clZ3`) of `a` and `b`: the masks and pieces
read, the operands generalized, the sums unfolded. -/
macro "cz_name" a:term:max b:term:max : tactic => `(tactic| (
  rv_mem
  (try simp only [q280, q272, q264, q256, q248, q240, q232, q224, q216, q208, q200, q192, q184, q176, q168, q160,
    q152, q144, q136, q128, q120, q112, q104, q96, mm416, mm424, mm432, mm464])
  generalize $a = A
  generalize $b = B
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, clZ0, clZ1, clZ2, clZ3]
  ac_rfl))

set_option hygiene false in
/-- A register named by a bit reversal or a stage of its network: the masks read, the network unfolded. -/
macro "rev_name" : tactic => `(tactic| (
  rv_mem
  (try simp only [mm400, mm408, mm440, mm448, mm456])
  (try rw [← reverse_net])
  simp only [swapBits, bswap]
  try ac_rfl))

set_option hygiene false in
/-- A register named by the reversal of a `clmul_low` whose network started before: the masks read, the network
unfolded. -/
macro "rv_rev" : tactic => `(tactic| (
  rv_mem
  (try simp only [mm400, mm408, mm440, mm448, mm456])
  rw [← reverse_net (Model.clmulLow _ _)]
  simp only [swapBits, bswap]))

set_option hygiene false in
/-- What every stage reads off `InAt` and `Fx`: the cursors, the frame, the windows, the masks and pieces. -/
macro "in_pre" : tactic => `(tactic| (
  have hI0 := hI
  obtain ⟨rd0, rd1, rd2, rd3, c0, c1, c2, c3, d0, d1, hbot, hctop, hal8⟩ := in_reads he F hI
  obtain ⟨hP, h256, hj, h50, hPc, h120, h128, h20, h1d8, h11, h12, hH⟩ := hI
  have hcode := hP.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hP.1.1
  have hp := F.hp
  have hL := F.hL
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hs := sp_toNat (X := X) htop
  have hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat := by have := F.roomD; rw [← he] at this; omega
  unfold Pieces at hPc
  rw [hR0, hR1] at hPc
  have hFix := hP.2.2.2.1
  in_facts))

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
