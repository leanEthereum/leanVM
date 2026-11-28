/-
  Rv64mc.Proof.Bus.BusBalT.SideB12

  The block loop of `verify_bus_balance`'s side `k` (template labels 674 to 794): from `BLInv … cnt 0` at its head
  to the tail's join (`TlInv`), or the guest's abort, by `Total.loop` on the blocks left, each block the parts of
  `SideB1` to `SideB11` chained (`NLo` at each block's start from `DMem`, `dmem_nlo`). The conclusion is the side
  loop's `BLoopT` (`SideOk.lean`), spelled out.

  ## Main results

  * `bloop`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB11

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The block loop of side `k`**, function `i` of `p` with `need` bytes of stack: from `BLInv … cnt 0` at label
    674 (pc 1348) to the tail's join (`TlInv`, label 794, pc 1588), or the guest's abort. -/
theorem bloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nP nM nF nB nI : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hnB : 1152 + nB ≤ need) (hnI : 1152 + nI ≤ need)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM) (hev : Layout.FormEvaluateT.specT env p L.form_Evaluate.idx nF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nI) :
    ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
      (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
        Q ⟨fr :: st, r', m'⟩) →
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
      ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
        (∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
        ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro Q ret top rest regs m hstop hstk h16 hW hC k M1 t1 t2 t3 cnt htail
  have hn : 1152 ≤ need := by omega
  suffices h : ∀ d R M, (∃ j, j + d = cnt.toNat ∧ BLInv env ret top regs m k M1 t1 t2 t3 cnt j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h cnt.toNat R M ⟨0, by omega, hI⟩
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
  have h1454 := b1_4 env p i L hp hL hnS hadd hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j
    (b1_5a env p i L hp hL hnP hnM hnB hnI hpw hmul hpb hsf hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j
      (b1_5b env p i L hp hL hnM hnF hmul hev hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j
        (fun R' M' h' => ih (d - 1) R' M' (by have := h'.2.2.2.2.2.2.1; omega)
          ⟨j + 1, by have := h'.2.2.2.2.2.2.1; omega, h'⟩) htail))
  refine b1_0x env p i L hp hstk hn h16 hW k M1 t1 t2 t3 cnt j (fun R1 M1' h1 hN1 =>
    b1_1x env p i L hp hL hnB hpb hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j (fun R2 M2 h2 hN2 =>
      b1_2 env p i L hp hL hnB hpb hstop hstk h16 hW k M1 t1 t2 t3 cnt j
        (b1_3a env p i L hp hL hnC hcon hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j
          (b1_3b env p i L hp hstk hn h16 hW hC k M1 t1 t2 t3 cnt j
            (fun R3 M3 h3 => il_loop env p i L hp hL hnS hnB hadd hpb hstop hstk h16 hW hC k M1 t1 t2 t3 cnt j
              h1454 (NCm top k M1 j m).toNat R3 M3 ⟨0, by omega, h3⟩) h1454)) R2 M2 h2 hN2) R1 M1' h1 hN1) R M hI
    (dmem_nlo hI.2.2.2.2.2.2.2.2.2.1)

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.bloop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.bloop
