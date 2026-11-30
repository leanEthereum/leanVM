/-
  Rv64mc.Proof.Bus.BusBalBC.C

  **Part C of `verify_bus_balance`'s no-abort proof over the join parameter** (`partCG`): `BusBalBX.PC.partCX`'s side
  loop with `J` in every join. The block loop (`bloopG`) is `BusBalB.PC.bloopB`'s induction over the `G` steps
  (`CB1` to `CB9`); each side is the head (`headG_ok`), the block loop and the tail (`tailG_ok`), the sides by
  induction on the sides left, from `LInvB 0` (`linvB_zero`).

  ## Main results

  * `bloopG`, `partCG`
-/

import Rv64mc.Proof.Bus.BusBalBC.CH2
import Rv64mc.Proof.Bus.BusBalBC.CB9
import Rv64mc.Proof.Bus.BusBalBC.CB5
import Rv64mc.Proof.Bus.BusBalBC.CB1
import Rv64mc.Proof.Bus.BusBalBC.CB2
import Rv64mc.Proof.Bus.BusBalBC.CB4
import Rv64mc.Proof.Bus.BusBalBC.CT3

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx)
open Rv64mc.Proof.Bus.BusBalT (NCm)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Proof.Layout.AddScaledBG (SpecBG)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The block loop over the join parameter**: `bloopB` with `J` in every join. -/
theorem bloopG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nP nM nF : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hcon : ConstBF env p L.constant.idx) (hadd : SpecBG env p L.addScaled.idx nS)
    (hpw : PwW env p L.paddingWeight.idx nP) (hmul : MulW env p L.mul.idx nM)
    (hev : FvW env p L.form_Evaluate.idx nF) :
    ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
      CtxB env top regs m → ∀ {J : MachineState → Prop}, KeepJ top J →
      ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
        (∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
        ∀ R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt 0 R M ∧ J M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro Q ret top rest regs m hstk h16 hW hC hCB J hJ k M1 t1 t2 t3 cnt htail
  have hn : 1152 ≤ need := by omega
  suffices h : ∀ d R M, (∃ j, j + d = cnt.toNat ∧ BLInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h cnt.toNat R M ⟨0, by omega, hI⟩
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
  have h1454 := b1_4G env p i L hp hL hnS hadd hstk h16 hW hJ hC hCB k M1 t1 t2 t3 cnt j
    (b1_5aG env p i L hp hL hnP hnM hpw hmul hstk h16 hW hJ hC k M1 t1 t2 t3 cnt j
      (b1_5bG env p i L hp hL hnM hnF hmul hev hstk h16 hW hJ hC k M1 t1 t2 t3 cnt j
        (fun R' M' h' => ih (d - 1) R' M' (by have := h'.1.1.2.2.2.2.2.2.1; omega)
          ⟨j + 1, by have := h'.1.1.2.2.2.2.2.2.1; omega, h'⟩) htail))
  exact b1_0G env p i L hp hstk hn h16 hW k M1 t1 t2 t3 cnt j
    (b1_1G env p i L hp hn hstk h16 hW hC k M1 t1 t2 t3 cnt j
      (b1_2G env p i L hp hn hstk h16 hW hC k M1 t1 t2 t3 cnt j
        (b1_3aG env p i L hp hL hnC hcon hstk h16 hW hC hCB hJ k M1 t1 t2 t3 cnt j
          (b1_3bG env p i L hp hstk hn h16 hW hC k M1 t1 t2 t3 cnt j
            (fun R3 M3 h3 => il_loopG env p i L hp hL hnS hadd hJ hstk h16 hW hC hCB k M1 t1 t2 t3 cnt j
              h1454 (NCm top k M1 j m).toNat R3 M3 ⟨0, by omega, h3⟩) h1454)))) R M hI

/-- **Part C over the join parameter**, from its callees' no-abort contracts with heap use (`partCX`'s). -/
theorem partCG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nR nE nD nS nP nM nF nU nG : Nat} (hnA : 1152 + nA ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need)
    (hnC : 1152 + Spec.Layout.Constant.need ≤ need) (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need)
    (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need) (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need)
    (hal : AllocW env p L.alloc.idx nA) (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx nR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx nE) (hdot : DotW env p L.dot.idx nD)
    (hcon : ConstBF env p L.constant.idx) (hadd : SpecBG env p L.addScaled.idx nS)
    (hpw : PwW env p L.paddingWeight.idx nP) (hmul : MulW env p L.mul.idx nM)
    (hev : FvW env p L.form_Evaluate.idx nF) (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hgo : GoEW env p L.rawVecE_GrowOne.idx nG) : PartCG env p i need := by
  intro Q ret top rest regs m J hJ hstk h16 hW hC hCB _ hexit R0 M0 h0
  have side : ∀ n k, k + n = 2 → ∀ R M, LInvB env ret top regs m k R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have tl := fun M1 t1 t2 t3 => tailG_ok env p i L hp hL hnU hnG hsum hgo hstk h16 hW hC hCB hJ k M1 t1 t2 t3
        (fun h => absurd h (by omega)) (fun _ => hexit)
      exact headG_ok env p i L hp hL hnA hnR hnE hnD hal hrs heq hdot hstk h16 hW hC hCB hJ k
        (fun M1 t1 t2 t3 cnt => bloopG env p i L hp hL hnC hnS hnP hnM hnF hcon hadd hpw hmul hev hstk h16 hW hC
          hCB hJ k M1 t1 t2 t3 cnt (tl M1 t1 t2 t3)) tl
    | succ n ih =>
      intro k hk
      have tl := fun M1 t1 t2 t3 => tailG_ok env p i L hp hL hnU hnG hsum hgo hstk h16 hW hC hCB hJ k M1 t1 t2 t3
        (fun _ => ih (k + 1) (by omega)) (fun h => absurd h (by omega))
      exact headG_ok env p i L hp hL hnA hnR hnE hnD hal hrs heq hdot hstk h16 hW hC hCB hJ k
        (fun M1 t1 t2 t3 cnt => bloopG env p i L hp hL hnC hnS hnP hnM hnF hcon hadd hpw hmul hev hstk h16 hW hC
          hCB hJ k M1 t1 t2 t3 cnt (tl M1 t1 t2 t3)) tl
  exact side 2 0 rfl R0 M0 ⟨linvB_zero h0.1, h0.2⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.bloopG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.bloopG

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.partCG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.partCG
