/-
  Rv64mc.Proof.Bus.BusBalBC.CB6

  The block's inner loop with no abort (template labels 715 to 727), over a join parameter `J` reading only the
  claims' words (`KeepJ`): `BusBalB.PC.il_loopB` with `J` added to every invariant. Each coordinate's `add_scaled`
  into the block form writes the constant form's header (in the frame, apart from the claims' header) and its
  buffer at or above `Nc`, itself at or above `NEXT` at `LInv`'s snapshot, where the claims' buffer is below
  (`clLow_snap`), so `J` is kept (`keepJ_x`).

  ## Main results

  * `keepJ_x`, `il_loopG`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB6
import Rv64mc.Proof.Bus.BusBalBC.Defs

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep CC CnMem NCm CPm XMem FH FPiece blk_at crd_ok crd_form wts_ok
  cmem_bmem win_w win_c cur_c dec22 pre725 cmem_add cc_buf base_m)
open Rv64mc.Proof.Layout.AddScaledBG (asB asBS PreBG PostBG SpecBG)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`J` kept by a step from a block's memory** (`XMem` bounded by `W`): every word below `NEXT` and every frame
    word kept but those it writes, each a piece of the forms or at or above `W`, and none in the claims' header. -/
theorem keepJ_x {J : MachineState → Prop} {out' : Word → Prop} {k W : Nat} {M1 M X : MachineState}
    {t1 t2 t3 : Word} (hJ : KeepJ top J) (h : J M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hX : XMem env ret top regs m k M1 t1 t2 t3 W M)
    (hk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
      X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat a ∨ W ≤ a.toNat)
    (hhd : ∀ a, out' a → a.toNat < top.toNat - 648 ∨ top.toNat - 624 ≤ a.toNat) : J X := by
  obtain ⟨-, -, -, -, -, -, -, M0, -, hW0, hS0, hCl, hFc, hP, -⟩ := hX
  have ht : 1152 ≤ top.toNat := le_trans (Nat.le_add_left _ _) hlim
  refine keepJ_low hJ h ht (clLow_snap hCl ht hFc) (fun a ha => hk a (.inl (lt_of_lt_of_le ha hS0.1)) fun ho => ?_)
    (fun a h1 h2 => hk a (.inr (le_trans (Nat.sub_le_sub_left (by decide) _) h1)) fun ho => ?_)
  · rcases hout a ho with hp | hp
    · exact absurd (hP.1.1 a hp).1 (Nat.not_le.mpr ha)
    · exact absurd hp (Nat.not_le.mpr (lt_of_lt_of_le ha hW0))
  · rcases hhd a ho with h3 | h3
    · exact absurd h1 (Nat.not_le.mpr h3)
    · exact absurd h2 (Nat.not_lt.mpr h3)

set_option rv_sym.heap true in
/-- **The inner loop** (labels 715 to 727), `CX` and `J` carried. -/
theorem il_loopG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS : Nat} (hnS : 1152 + nS ≤ need)
    (hadd : SpecBG env p L.addScaled.idx nS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {J : MachineState → Prop} (hJ : KeepJ top J)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BFInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = (NCm top k M1 j m).toNat ∧ ILInvB env ret top regs m k M1 t1 t2 t3 cnt j c R M ∧ J M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, hI, hJM⟩ ih => ?_
  obtain ⟨h2, h8, hk3, h24, h9, h20, h22, h26, h23, h21, hcn, hcw, Nc, l, hM, hCX⟩ := hI
  have hadd' : HoldsT env p L.addScaled.idx nS (AS7PreB env Nc) (PostBG env Nc 2)
      Layout.AddScaledT.OutT := by unfold AS7PreB; exact hadd Nc 2
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
      R .x26 = RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) ∧
      R .x23 = CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) := ⟨h2, h8, h24, h9, h20, h26, h23⟩
  obtain ⟨q1, q2, q3, hFc, hTc⟩ := crd_form hC hlim hM hk3 hcn
  have hww := wts_ok hM hk3
  have hwl := inWindow_iff.mp hww.1
  have hhe := hW.heapEnd_le
  have hcw' : c < (RW top k 56 M1).toNat := by omega
  have hn16 := (nc_le hk3 (by omega) hM hCX).2
  have hY := PLift.up (And.intro (win_w hww.1 hww.2 (c := c)) (And.intro
    (win_c q1 (by omega) q3 hcn) (And.intro hFc (And.intro hTc hwl))))
  have hX := PLift.up (And.intro hM hCX)
  have hJX := PLift.up hJM
  clear hB h2 h8 h24 h9 h20 h26 h23 hM hCX q1 q2 q3 hFc hTc hww hwl hJM
  generalize hQd : RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) = Qw at hR
  generalize hCd : CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) = Cw at hR
  generalize hBd : BB top k M1 j = B at hR
  generalize hr22 : R .x22 = w22 at h22
  generalize hr21 : R .x21 = w21 at h21
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hL, hlim, hnS] using [hadd']
  all_goals
    obtain ⟨hqw, hcw2, -, -, hwl⟩ := hY.down
    subst hQd hCd hBd
    have hW1 : (RW top k 56 M1).toNat + 1 < 2 ^ 64 := by omega
    obtain ⟨c1, c2⟩ := cur_c (CPm top k M1 j m) c
  · have e : (w22 + 18446744073709551615#64).toNat = (RW top k 56 M1).toNat - c := by
      rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat]; omega
    rw [hr22] at hc
    rw [hc] at e
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at e
    omega
  · exact (hqw hcw').1
  · exact (hqw hcw').2.1
  · exact (hqw hcw').2.2.1
  · exact (hqw hcw').2.2.2
  · exact hcw2.1
  · exact hcw2.2.1
  · exact hcw2.2.2.1
  · exact hcw2.2.2.2
  · refine pre725B hC hW hlim hCB hk3 hX.down.1 hX.down.2 hcn ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · rw [c1]
    · rw [c2]
  all_goals
    obtain ⟨hM2, hCX2⟩ := post725B hC hW hlim hk3 hX.down.1 hX.down.2 hcn
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false])
      (by simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]; rw [c1])
      (by simp only [updReg, Tactic.rf_get_x12, reduceCtorEq, ite_false]; rw [c2]) hret2_14 hret2_15
      ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hret2_22⟩ hret2_23 hret2_24 hret2_25
      hret2_26 hret2_27 keep2_1 keep2_2
    obtain ⟨hcW, e22⟩ := dec22 h22 (by omega) hW1 (by rw [← hr22]; exact hc_1)
    have hlay := env.layout
    have hcb : (vecCap M (top + 18446744073709551440#64)).toNat = 0 ∨
        (Nc.toNat ≤ (vecPtr M (top + 18446744073709551440#64)).toNat ∧
          (vecPtr M (top + 18446744073709551440#64)).toNat + 40 * (vecCap M (top + 18446744073709551440#64)).toNat ≤
            (env.next M).toNat) := cc_buf hX.down.1
    have hNM : Nc.toNat ≤ (env.next M).toNat := hX.down.1.2.2.2.2.2.2.2.1
    have hhe' : (env.next M).toNat ≤ env.heapEnd.toNat := hX.down.1.1.1.1.1.2.1
    have eC : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hJ2 := keepJ_x hJ hJX.down hlim hX.down.1.1 (fun a ha hno => keep2_2 a (by rw [esp]; omega) hno)
      (fun a h => .inr (by
        unfold Layout.AddScaledT.OutT at h
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h
        rcases h with h | h <;> unfold InRange at h
        · omega
        · rcases hcb with h0 | ⟨h1, h2⟩ <;> omega))
      (fun a h => by
        unfold Layout.AddScaledT.OutT at h
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h
        rcases h with h | h <;> unfold InRange at h
        · omega
        · rcases hcb with h0 | ⟨h1, h2⟩ <;> omega)
  · have hc1 : c + 1 < (NCm top k M1 j m).toNat := by
      by_contra hn
      exact hc (by rw [hr22, hr21]; exact BitVec.eq_of_toNat_eq (by rw [e22, h21]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨c + 1, by omega, ⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hc1,
      hcw, Nc, l, hM2, hCX2⟩, hJ2⟩
    · simp only [Tactic.rf_get_x22]; rw [hr22, e22]; omega
    · simp only [Tactic.rf_get_x26]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x23]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x21]; rw [hr21]; exact h21
  · have hc1 : c + 1 = (NCm top k M1 j m).toNat := by
      have := congrArg BitVec.toNat hc
      rw [hr22, hr21, e22, h21] at this
      omega
    refine hnext _ _ ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, l, hM2, ?_⟩, hJ2⟩
    rw [← hc1]
    refine ⟨bxc_mono hCX2.1 ?_, hCX2.2⟩
    have := Nat.mul_le_mul_right (asB 81 5 2) (show c + 1 ≤ 16 by omega)
    omega

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.il_loopG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.il_loopG
