/-
  Rv64mc.Proof.Keccak.InstanceWeightsW.LoopA

  `instance_weights`' powers loop with the values: `InstanceWeightsT.loopA`'s run, its invariant `AInv` carrying
  `powers` after `23 - j` steps (`PowW`) and `s`'s limbs in `s2`, `s1`; each pass stores entry `n` times `s`
  (`E::mul`'s value) as entry `n + 1` (`PowW.step`).

  ## Main definitions

  * `AInvW`, `MInvW`

  ## Main results

  * `loopAW`
-/

import Rv64mc.Proof.Keccak.InstanceWeightsT
import Rv64mc.Proof.Keccak.InstanceWeightsW.Vals

namespace Rv64mc.Proof.Keccak.InstanceWeightsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Keccak.InstanceWeightsT
open Rv64mc.Gen.Verifier.Keccak.InstanceWeights (Link tmpl)

/-- `AInv` with `s`'s limbs in `s2`, `s1` and `powers` after `23 - j` steps. -/
def AInvW (env : Env) (s : E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  AInv env ret top regs m j R M ∧ R .x18 = (Model.limbs s).1 ∧ R .x9 = (Model.limbs s).2 ∧ PowW s (23 - j) top M

/-- `MInv` with `powers` done. -/
def MInvW (env : Env) (s : E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  MInv env ret top regs m R M ∧ PowW s 23 top M

set_option rv_sym.heap true in
/-- **The powers' loop with the values.** -/
theorem loopAW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU : Nat} (hnU : 528 + needU ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needU) (s : E)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hmid : ∀ R M, MInvW env s ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, AInvW env s ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (AInvW env s ret top regs m) fun j R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, h19, -, hj1, hj23, hM⟩, h18s, h9s, hP⟩ := id hI
  have hlim : env.stackLimit.toNat + 528 ≤ top.toNat := by omega
  have hld := hP.load (n := 23 - j) (by omega) (x := R .x19) (by omega) (by omega)
  rv_introT hI
  rv_symT hp stop [128, 148] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hM1, hn1, rd1⟩ := call_ok hlim hM hret1_14 keep1_1 hret1_18 hret1_15
    have e8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
    obtain ⟨hM2, -⟩ := slot_ok (a := R .x19) hlim hM1 (by omega) (by omega) (r1 .x10)
    obtain ⟨hM3, -⟩ := slot_ok (a := R .x19 + 8#64) hlim hM2 (by omega) (by omega) (r1 .x11)
    have hv : Model.eMul (M.getMem (R .x19 + 18446744073709551600#64), M.getMem (R .x19 + 18446744073709551608#64))
        ((Model.limbs s).1, (Model.limbs s).2) = Model.limbs ((pw s (23 - j)).getD (23 - j) 0 * s) := by
      rw [hld.1, hld.2]; exact Model.eMul_eq _ _
    have hP3 := (hP.keep (fun a h1 _ => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1)) (by omega)).step
      (by omega) (by omega) (x := R .x19)
      (v1 := r1 .x10) (v2 := r1 .x11)
      (by omega) e8 (by rw [hret1_16, hv]) (by rw [hret1_17, hv])
    rw [← hret1_16, ← hret1_17]
  -- back to the head
  · have e16 : (R .x19 + 16#64).toNat = (R .x19).toNat + 16 := toNat_add_ofNat (by omega)
    have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [e16, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, by simp only [Tactic.rf]; omega, rfl, by omega,
      by omega, hM3⟩, rfl, rfl, ?_⟩
    rw [show 23 - (j - 1) = 23 - j + 1 by omega]
    exact hP3
  -- the powers done
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    subst hj
    exact hmid _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hM3⟩, hP3⟩

end Rv64mc.Proof.Keccak.InstanceWeightsW
