/-
  Rv64mc.Proof.Bus.BusBalBC.CB8

  The block's weight with no abort (template labels 741 to 763), over a join parameter `J` reading only the claims'
  words (`KeepJ`): `BusBalB.PC.b1_5aB` with `J` added to every invariant. `padding_weight` and `E::mul` write nothing
  of the caller's, so `J` is kept (`keepJ_none`).

  ## Main results

  * `keepJ_none`, `b1_5aG`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB8
import Rv64mc.Proof.Bus.BusBalBC.CB7

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep FR CC OWm GMem BGInv BHInv TB xsOf blk_at ow_m gmem_none
  linv_lframe lframe_keep pw_pre sh80 xmem_of dmem_nlo)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`J` kept by a call writing nothing of the caller's** from a block's memory (`GMem`). -/
theorem keepJ_none {J : MachineState → Prop} {k j : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    (hJ : KeepJ top J) (h : J M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hG : GMem env ret top regs m k M1 t1 t2 t3 cnt j M)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550464#64).toNat ≤ a.toNat →
      X.getMem a = M.getMem a) : J X := by
  have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  exact keepJ_x (out' := fun _ => False) hJ h hlim (xmem_of hG.1.1 (dmem_nlo hG.1.1))
    (fun a ha _ => hk a (by rw [esp]; exact ha)) (fun _ h => h.elim) (fun _ h => h.elim)

set_option rv_sym.heap true in
/-- **The block's weight** (labels 741 to 763), `BX9` and `J` kept: `panic_bounds_check` at 921 and
    `slice_index_fail` at 913 not reached. -/
theorem b1_5aG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nP nM : Nat} (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need)
    (hpw : PwW env p L.paddingWeight.idx nP) (hmul : MulW env p L.mul.idx nM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    {J : MachineState → Prop} (hJ : KeepJ top J)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BHInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BGInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, hk3, h24, h9, h23, h20, h22, h21, hG⟩, h9B⟩, hJM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 hG.1
  have eo : M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64) = OWm top k M1 j m :=
    ow_m hC hlim hk3 hG.1
  have hB := hG.1.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨R1, hI⟩ := hG.1.1.2.1
  have hF := lframe_keep (linv_lframe hI) hG.1.1.2.2.1 hG.1.1.2.2.2.1 hlim
  have ec0 : M.getMem (top + 18446744073709550656#64) = m.getMem (regs .x11 + 16#64) := hF.2.2.2.2.2.2.1
  have eb8 : M.getMem (top + 18446744073709550648#64) = m.getMem (regs .x11 + 8#64) := hF.2.2.2.2.2.1
  obtain ⟨l, N, Nc, bf, hj, hXC, -, hbb, -⟩ := id h9B
  obtain ⟨-, -, -, hPt, ⟨bc, -, hLa, hOk, hRk, hBL, -⟩, -⟩ := hXC
  have hown := (blk_bounds hOk hj).1
  have hA : (M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64)).toNat <
      (M.getMem (top + 18446744073709550656#64)).toNat := by
    rw [eo, ec0, tables_len hLa hOk]
    have e := hbb.2.2.2.2.2.1
    simp only [Layouts.BusBlock.owner] at e
    show (m.getMem (BB top k M1 j + 40#64)).toNat < 6
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hown
  have hRw : (M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 24#64)).toNat ≤
      (M.getMem (top + 18446744073709550696#64)).toNat := by
    have hd := (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hOk.ok.bounds).push.depth
    have hr := rows_le hOk hRk hk3 hj
    have e1 : M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 24#64) =
        m.getMem (BB top k M1 j + 24#64) :=
      BusBalT.base_m hC hlim hB (by rw [toNat_add_ofNat (by omega)]; omega)
    have e2 := hbb.2.1
    simp only [Layouts.BusBlock.log_rows] at e2
    have e3 := hBL.1.2.2
    rw [show top + 18446744073709550752#64 + 48#64 = top + 18446744073709550800#64 by
      rw [BitVec.add_assoc]; rfl] at e3
    unfold PtLenW at hPt
    rw [e1, e2, hPt, e3, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    have := hbb.2.2.1
    omega
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x23 = BitVec.ofNat 64 k ∧ R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) ∧
      R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) := ⟨h2, h8, h24, h23, h20, h22, h21⟩
  have hX := PLift.up (And.intro hG h9B)
  have hJX := PLift.up hJM
  clear hB h2 h8 h24 h9 h23 h20 h22 h21 hG hI hF h9B hbb hLa hOk hRk hBL hPt hJM
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3 eo hA hRw
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  have hpw' : HoldsT env p L.paddingWeight.idx nP
      (PWPreB env (xsOf M (M.getMem (top + 18446744073709550704#64)) (M.getMem (B + 24#64)).toNat))
      (fun r m r' m' => Spec.Multilinear.PaddingWeight.Post
        (xsOf M (M.getMem (top + 18446744073709550704#64)) (M.getMem (B + 24#64)).toNat) r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) := by
    unfold PWPreB; exact hpw _
  rv_introT hR
  rv_symT hp stop [1526] with [hL, hlim, hnP, hnM, hA, hRw] using [hpw', hmul]
  all_goals subst hBd
  · exact absurd (BitVec.le_def.mp hc) (by omega)
  · exact absurd (BitVec.lt_def.mp hc) (by omega)
  · unfold PWPreB
    refine pw_pre hlim hX.down.1 (BitVec.le_def.mp hc) ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
  · obtain ⟨g3, p3, l3⟩ := gmem_none hC hlim hX.down.1 hret3_14 hret3_19 hret3_15 keep3_1
    have x3 := bx9_none hC hlim hX.down.2 hret3_14 keep3_2 hret3_18
    obtain ⟨g4, p4, l4⟩ := gmem_none hC hlim g3 hret4_14 hret4_19 hret4_15 keep4_1
    have x4 := bx9_none hC hlim x3 hret4_14 keep4_2 hret4_18
    have hJ4 := keepJ_none hJ (keepJ_none hJ hJX.down hlim hX.down.1 keep3_2) hlim g3 keep4_2
    refine hnext _ _ ⟨⟨⟨rfl, rfl, hk3, (BitVec.ofNat_add j 1).symm, rfl, rfl, ?_, ?_, ?_, ?_, g4⟩, x4⟩, hJ4⟩
    · simp only [Tactic.rf_get_x9]; rw [eb8, sh80, eo]
    · have := BitVec.lt_def.mp hc_1
      rw [ec0, eo] at this
      exact this
    · simp only [Tactic.rf_get_x22]; rw [p4, p3]
    · simp only [Tactic.rf_get_x21]; rw [l4, l3]

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_5aG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_5aG
