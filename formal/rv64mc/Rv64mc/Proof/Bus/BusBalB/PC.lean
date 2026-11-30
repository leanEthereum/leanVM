/-
  Rv64mc.Proof.Bus.BusBalB.PC

  **Part C of `verify_bus_balance`'s no-abort proof, the side loop** (`partC`): from `LInvB0` at instruction 477 to
  `OInvB` at 843. Each side `k` is the head (`headB_ok`, to the first block or, with none, the tail), the block loop
  (`bloopB`) and the tail (`tailB_ok`, to `LInvB (k + 1)` or, after side `2`, `OInvB`); the sides by induction on
  the sides left, from `LInvB 0` (`linvB_zero`).

  ## Main results

  * `partC`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH7
import Rv64mc.Proof.Bus.BusBalB.PCT4
import Rv64mc.Proof.Bus.BusBalB.PCB10

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Proof.Layout.AddScaledBG (SpecBG)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The side loop with no abort**: `PartC`, from its callees' no-abort contracts with heap use. -/
theorem partC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nR nE nD nS nP nM nF nU nG : Nat} (hnA : 1152 + nA ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need)
    (hnC : 1152 + Spec.Layout.Constant.need ≤ need) (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need)
    (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need) (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need)
    (hal : AllocW env p L.alloc.idx nA) (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx nR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx nE) (hdot : DotW env p L.dot.idx nD)
    (hcon : ConstBF env p L.constant.idx) (hadd : SpecBG env p L.addScaled.idx nS)
    (hpw : PwW env p L.paddingWeight.idx nP) (hmul : MulW env p L.mul.idx nM)
    (hev : FvW env p L.form_Evaluate.idx nF) (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hgo : GoEW env p L.rawVecE_GrowOne.idx nG) : PartC env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC hCB _ _ hexit R0 M0 h0
  have side : ∀ n k, k + n = 2 → ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have tl := fun M1 t1 t2 t3 => tailB_ok env p i L hp hL hnU hnG hsum hgo hstk h16 hW hC hCB k M1 t1 t2 t3
        (fun h => absurd h (by omega)) (fun _ => hexit)
      exact headB_ok env p i L hp hL hnA hnR hnE hnD hal hrs heq hdot hstk h16 hW hC hCB k
        (fun M1 t1 t2 t3 cnt => bloopB env p i L hp hL hnC hnS hnP hnM hnF hcon hadd hpw hmul hev hstk h16 hW hC
          hCB k M1 t1 t2 t3 cnt (tl M1 t1 t2 t3)) tl
    | succ n ih =>
      intro k hk
      have tl := fun M1 t1 t2 t3 => tailB_ok env p i L hp hL hnU hnG hsum hgo hstk h16 hW hC hCB k M1 t1 t2 t3
        (fun _ => ih (k + 1) (by omega)) (fun h => absurd h (by omega))
      exact headB_ok env p i L hp hL hnA hnR hnE hnD hal hrs heq hdot hstk h16 hW hC hCB k
        (fun M1 t1 t2 t3 cnt => bloopB env p i L hp hL hnC hnS hnP hnM hnF hcon hadd hpw hmul hev hstk h16 hW hC
          hCB k M1 t1 t2 t3 cnt (tl M1 t1 t2 t3)) tl
  exact side 2 0 rfl R0 M0 (linvB_zero h0)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.partC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.partC
