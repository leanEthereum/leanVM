/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpOp

  `verify_keccak`'s inputs' `open` with values (label 480 to 488), `VerifyKeccakT.i480` re-run:
  `open(claim, 0, segments, value)` through `OpenW.FnT` (`opK`), the shape `log_steps` and `depth` from `s3`, `s4`:
  the state `J488W`, its result the mirror's run of `open` from the transcript after the `sumcheck`.

  ## Main definitions

  * `J488W`

  ## Main results

  * `i480W`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpSc

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **After the inputs' `open`** (label 488): `J488`, the claim, the committed outputs, `low`, the whole run that of
    `afterSc` from `tk`, and `open`'s result as its run from `tk` says. -/
def J488W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  J488 env ret top regs m R M ∧ ∃ (claim : KeccakClaim) (outputs : Option (List E × E)) (low : List E) (v : E)
    (tk : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t = (afterSc (shOf regs) claim outputs low v).run tk ∧
    ClaimAt env M (top + 18446744073709549312#64) claim ∧ OutsAt env top outputs R M ∧
    SlW env M (R .x26) (R .x21) low ∧
    OpRes env top regs M ((Model.openRust (shOf regs) claim 0 (shOf regs).segments v).run tk) ∧ low ≠ []

set_option rv_sym.heap true in
/-- **The inputs' `open` with values** (label 480 to 488). -/
theorem i480W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO : Nat} (hnO : 2544 + needO ≤ need) (hop : OpenW.FnT env p L.«open».idx needO)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (hk : ∀ R M, J488W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J480W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 960, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h27, hK, hS, hB⟩, claim, outs, low, v, tk, ⟨hrun, hTk⟩, hCA, hOut, hlow, h17, h28, h16',
    h19, h20, hne⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hd12 : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  have hsg := segments_le (sh := shOf regs) hd12
  have hop' := opK (ret := ret) hop hC.tO hlim hW.top_le h16 hT tk claim v (regs .x12).toNat (regs .x13).toNat
    (shOf regs).segments
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x20 = regs .x13 ∧ R .x17 = (Model.limbs v).1 ∧ R .x28 = (Model.limbs v).2 ∧
    R .x16 = BitVec.ofNat 64 (shOf regs).segments := ⟨h2', h27, h19, h20, h17, h28, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro hTk (And.intro hCA (And.intro hOut
    (And.intro hlow hrun)))))))
  clear hB h2' h27 hK hS hTk hCA hOut hlow hrun
  rv_introT hR
  rv_symT hp stop [976] with [hL, hlim, h16] using [hop']
  · unfold OpK OpPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hX.down.2.1.1.2.1, hX.down.1⟩, hX.down.2.2.2.1, hX.down.2.2.2.2.1, rfl, rfl,
      by rw [hls]; rfl, rfl, by omega, rfl, rfl, hsg.2.1⟩
  · unfold OpKQ at hret1_16
    obtain ⟨hpost, hh1, hval⟩ := hret1_16
    unfold OpPost at hpost
    obtain ⟨b1, k1, hv⟩ := hpost
    obtain ⟨c, hS⟩ := hX.down.2.2.1
    have hlo := lo_fk k1 hlim (by decide)
    exact hk _ _ ⟨⟨rfl, rfl, i441_fk k1 hret1_14.1 hlim (by decide) hX.down.2.1, ⟨c, hS.mono hret1_14.1⟩, hv,
      b1⟩,
      claim, outs, low, v, tk, hX.down.2.2.2.2.2.2.2, claimLo hX.down.2.2.2.2.1 hlim hh1 hlo,
      outsK hX.down.2.2.2.2.2.1 hlim hh1 hlo rfl rfl, hX.down.2.2.2.2.2.2.1.keep hh1, hval, hne⟩

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.i480W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.i480W
