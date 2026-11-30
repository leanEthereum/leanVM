/-
  Rv64mc.Proof.Bus.BusBalBC.CB7

  `add_scaled` into one of the forms with no abort (template labels 727 to 741), over a join parameter `J` reading
  only the claims' words (`KeepJ`): `BusBalB.PC.b1_4B` with `J` added to every invariant. The call writes the owner's
  `Form` `k`'s header and buffer, pieces of the forms (`fs_piece`), at or above `NEXT` at `LInv`'s snapshot, where the
  claims' buffer is below, so `J` is kept (`keepJ_x`).

  ## Main results

  * `fs_piece`, `b1_4G`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB7
import Rv64mc.Proof.Bus.BusBalBC.CB6

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep FR CC CnMem NCm CPm OW OWm FS FH FPiece XMem GMem BGInv blk_at
  cmem_bmem cc_buf base_m ow_m own_k fs_at pre740 gmem_740 self740)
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

/-- **The `Form` `s0` of the forms' `Vec<Form>` `o`, its header and buffer, pieces of the forms** below `NEXT`. -/
theorem fs_piece {k W o s0 : Nat} {M1 M : MachineState} {t1 t2 t3 : Word}
    (hX : XMem env ret top regs m k M1 t1 t2 t3 W M) (ho : o < (vecLen M (FH top)).toNat)
    (hs : s0 < (vecLen M (vecPtr M (FH top) + BitVec.ofNat 64 (24 * o))).toNat) {a : Word}
    (ha : InRange (FS top M o s0) 24 a ∨
      InRange (vecPtr M (FS top M o s0)) (40 * (vecCap M (FS top M o s0)).toNat) a) :
    FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat a ∧ a.toNat < (env.next M).toNat := by
  obtain ⟨-, -, -, -, -, -, -, M0, -, -, -, -, -, ⟨hFS, hBF, -⟩, -⟩ := hX
  simp only [FS, BusBalT.FH] at ho hs ha hFS hBF ⊢
  have hNx := (env.next M).isLt
  have hBo : (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat +
      24 * (vecLen M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat ≤
        (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf (hBF.2 o ho).1).1 with h0 | ⟨-, h0, -⟩
    · omega
    · unfold Env.Live at h0; omega
  have eF : (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) +
      BitVec.ofNat 64 (24 * s0)).toNat =
      (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat + 24 * s0 :=
    toNat_add_ofNat (by omega)
  have hp : FPiece M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat
      a := by
    rcases ha with h | h
    · unfold InRange at h
      exact .inr (.inl ⟨o, ho, ⟨by omega, by omega⟩⟩)
    · exact .inr (.inr ⟨o, s0, ho, hs, .inl h⟩)
  exact ⟨hp, (hFS.1 a hp).2⟩

set_option rv_sym.heap true in
/-- **`add_scaled` into the owner's `Form` `k`** (labels 727 to 741), `BX9` and `J` after. -/
theorem b1_4G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS : Nat} (hnS : 1152 + nS ≤ need)
    (hadd : SpecBG env p L.addScaled.idx nS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    {J : MachineState → Prop} (hJ : KeepJ top J)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BGInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BFInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hk3, h24, h9, h20, Nc, l, hM, hCX⟩, hJM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hadd' : HoldsT env p L.addScaled.idx nS (AS9PreB env (env.next m)) (PostBG env (env.next m) 2)
      Layout.AddScaledT.OutT := by unfold AS9PreB; exact hadd (env.next m) 2
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j := ⟨h2, h8, h24, h9, h20⟩
  have eS := self740 hlim hM hk3
  have hX := PLift.up (And.intro hM hCX)
  have hJX := PLift.up hJM
  clear hB h2 h8 h24 h9 h20 hM hCX hJM
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1482] with [hL, hlim, hnS] using [hadd']
  all_goals subst hBd
  · refine pre740B hC hlim hCB hk3 hX.down.1 hX.down.2 ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · exact eS
    · rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · have hb9 := post740B hC hlim hk3 hX.down.1 hX.down.2
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]; exact eS)
      (by simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]
          rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl)
      (by simp only [updReg, Tactic.rf_get_x12, reduceCtorEq, ite_false]
          rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl)
      hret1_14 ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hret1_24
      hret1_25 hret1_26 keep1_2
    rw [eS] at hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24
    obtain ⟨hG, ep, el⟩ := gmem_740 hC hW hlim hX.down.1 hret1_14 hret1_27 hret1_15 (fun a h => by
        have h' := h
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
        rw [eS] at h'
        exact h') keep1_1
      ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hret1_24
    obtain ⟨ho, hkl⟩ := own_k hlim hX.down.1
    have hlay := env.layout
    have hhe : (env.next M).toNat ≤ env.heapEnd.toNat := hX.down.1.1.1.1.1.2.1
    have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hJ2 := keepJ_x hJ hJX.down hlim hX.down.1.1 (fun a ha hno => keep1_2 a (by rw [esp]; omega) hno)
      (fun a h => .inl (fs_piece hX.down.1.1 ho hkl (by
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h
        rw [eS] at h
        exact h)).1)
      (fun a h => by
        have := (fs_piece hX.down.1.1 ho hkl (by
          simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h
          rw [eS] at h
          exact h)).2
        omega)
    refine hnext _ _ ⟨⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, ?_, hG⟩, hb9⟩, hJ2⟩
    · simp only [Tactic.rf_get_x22]; rw [ep, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · simp only [Tactic.rf_get_x21]; rw [el, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_4G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_4G
