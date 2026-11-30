/-
  Rv64mc.Proof.Bus.BusBalBC.CB9

  The block's end with no abort (template labels 763 to 781, then 674 or 782 to 794), over a join parameter `J`
  reading only the claims' words (`KeepJ`): `BusBalB.PC.b1_5bB` with `J` added to every invariant. `Form::evaluate`
  and `E::mul` write nothing of the caller's, so `J` is kept (`keepJ_none`). Back to the block loop's head with
  `BLInvB (j + 1)`, or to the tail's join with `TlInvB`, `J` with each.

  ## Main results

  * `b1_5bG`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB9
import Rv64mc.Proof.Bus.BusBalBC.CB8

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep FR CC OWm GMem BHInv BLInv TlInv TB blk_at ow_m gmem_none
  tb_at fe_pre base_m)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option rv_sym.heap true in
/-- **The block's end** (labels 763 to 781, then 674, or 782 to 794), `BX9` and `J` kept: `BLInvB (j + 1)` or
    `TlInvB`. -/
theorem b1_5bG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nM nF : Nat} (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hmul : MulW env p L.mul.idx nM) (hev : FvW env p L.form_Evaluate.idx nF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    {J : MachineState → Prop} (hJ : KeepJ top J)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hloop : ∀ R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt (j + 1) R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BHInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, hk3, h24, h23, h20, h9, ho, h22, h21, hG⟩, h9B⟩, hJM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hev' : HoldsT env p L.form_Evaluate.idx nF (FEPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) := by unfold FEPreB; exact hev
  obtain ⟨b1, b2, b3, -, -, -⟩ := tb_at hC hlim hG ho
  have hB := hG.1.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 (j + 1) ∧
      R .x23 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧ R .x9 = TB top regs k M1 j m ∧
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) := ⟨h2, h8, h24, h23, h20, h9, h22, h21⟩
  have hX := PLift.up (And.intro hG (And.intro ho h9B))
  have hJX := PLift.up hJM
  clear hB h2 h8 h24 h23 h20 h9 h22 h21 hG ho h9B hJM
  generalize hTd : TB top regs k M1 j m = T at hR b1 b2 b3
  have htw : 0x10000000 ≤ T.toNat ∧ T.toNat + 80 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  generalize hBd : BB top k M1 j = B at hR
  generalize hpd : vecPtr M (CC top) = cp at hR
  generalize hld : vecLen M (CC top) = cl at hR
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim, hnM, hnF] using [hmul, hev']
  all_goals subst hTd hBd hpd hld
  · refine fepreB hC hlim hX.down.1 hX.down.2.1 hX.down.2.2 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, reduceCtorEq, ite_false]
  all_goals
    obtain ⟨g1, -, -⟩ := gmem_none hC hlim hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1
    have x1 := bx9_none hC hlim hX.down.2.2 hret1_14 keep1_2 hret1_16
    obtain ⟨⟨⟨hD2, hS2, hL2, -, -, -⟩, -⟩, -, -⟩ := gmem_none hC hlim g1 hret2_14 hret2_19 hret2_15 keep2_1
    have x2 := bx9_none hC hlim x1 hret2_14 keep2_2 hret2_18
    have hJ2 := keepJ_none hJ (keepJ_none hJ hJX.down hlim hX.down.1 keep1_2) hlim g1 keep2_2
    obtain ⟨⟨⟨⟨-, -, hK, -⟩, hS, hL, hj, hc1, hc2⟩, -⟩, -⟩ := hX.down
    obtain ⟨l, N, -, -, hjl, hXC, hN, -⟩ := x2
  · refine hloop _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, ?_, ?_, hc1, hc2, hD2, hS2, hL2⟩, bxj_of hXC hN⟩, hJ2⟩
    · simp only [Tactic.rf_get_x13]; exact hL.1
    · rw [hL.2.2.2.2.2.2] at hc
      by_contra hn
      exact hc (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; have := cnt.isLt; omega))
  · have hOk := hXC.2.2.2.2.1.choose_spec.choose_spec.2.1
    refine htail _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hD2, hS2⟩, j + 1,
      by rw [← sideBl_length hOk]; exact hjl, bxj_of hXC hN⟩, hJ2⟩
    · simp only [Tactic.rf_get_x10]; exact hS.2.2.2.1
    · simp only [Tactic.rf_get_x11]; exact hS.2.1
    · simp only [Tactic.rf_get_x13]; exact hS.2.2.1
    · simp only [Tactic.rf_get_x9]; exact hK.1 _ (by tn) (by tn)

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_5bG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_5bG
