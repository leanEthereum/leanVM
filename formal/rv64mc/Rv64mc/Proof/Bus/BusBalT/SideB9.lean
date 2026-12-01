/-
  Rv64mc.Proof.Bus.BusBalT.SideB9

  `add_scaled` into the owner's `Form` `k` (template labels 727 to 741): `self` at the owner's `Vec<Form>` pointer
  (saved at `sp + 0x100`) plus `24 k`, `other` the constant form's terms, the weight `T2[j]`; `pre740` before the
  call, `gmem_740` after.

  ## Main definitions

  * `AS9Pre`, `BGInv`

  ## Main results

  * `b1_4`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB8

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `add_scaled`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def AS9Pre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.AddScaledT.PreT env regs m

/-- At label 741, after `add_scaled` into the owner's `Form`: the stack pointer, the result `x8`, `k` in `x9` and
    `x23`, `j` in `x24`, block `j`'s address in `x20`, the constant form's terms (pointer, length) in `x22`, `x21`;
    `GMem`. -/
def BGInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ k < 3 ∧ R .x24 = BitVec.ofNat 64 j ∧
    R .x9 = BitVec.ofNat 64 k ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    R .x22 = vecPtr M (CC top) ∧ R .x21 = vecLen M (CC top) ∧ GMem env ret top regs m k M1 t1 t2 t3 cnt j M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `k << 4 + k << 3` is `24 k`. -/
theorem sh24k (k : Nat) (hk : k < 3) :
    BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (24 * k) := by
  rw [sh24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`self` at label 740**: the saved pointer plus `24 k` is the owner's `Form` `k`. -/
theorem self740 {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hk : k < 3) :
    M.getMem (top + 18446744073709550720#64) + (M.getMem (top + 18446744073709550712#64) + BitVec.ofNat 64 k <<< 3) =
      FS top M (OWm top k M1 j m).toNat k := by
  have ep := (forms_hdr hM.1.2.2.1 hlim).1
  rw [hM.2.2.2.2.2.2.2.2.2.2.2.2, hM.2.1.2.2.2.2.2.2.2, sh24k k hk]
  simp only [FS, FFm, FH] at ep ⊢
  rw [ep]; simp only [Runtime.VecHdrT.vecPtr_eq]

set_option rv_sym.heap true in
/-- **`add_scaled` into the owner's `Form` `k`** (labels 727 to 741). -/
theorem b1_4 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS : Nat} (hnS : 1152 + nS ≤ need)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BGInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BFInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hk3, h24, h9, h20, Nc, hM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hadd' : HoldsT env p L.addScaled.idx nS (AS9Pre env) (Layout.AddScaledFreshT.PostT env)
      Layout.AddScaledT.OutT AbortStop := by unfold AS9Pre; exact hadd
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j := ⟨h2, h8, h24, h9, h20⟩
  have eS := self740 hlim hM hk3
  have hX := PLift.up hM
  clear hB h2 h8 h24 h9 h20 hM
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1482] with [hL, hlim, hnS] using [hadd']
  all_goals subst hBd
  · unfold AS9Pre
    refine pre740 hlim hX.down ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · exact eS
    · rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · rw [eS] at hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24
    obtain ⟨hG, ep, el⟩ := gmem_740 hC hW hlim hX.down hret1_14 hret1_25 hret1_15 (fun a h => by
        have h' := h
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
        rw [eS] at h'
        exact h') keep1_1
      ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hret1_24
    refine hnext _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, ?_, hG⟩
    · simp only [Tactic.rf_get_x22]; rw [ep, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · simp only [Tactic.rf_get_x21]; rw [el, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl

end Rv64mc.Proof.Bus.BusBalT
