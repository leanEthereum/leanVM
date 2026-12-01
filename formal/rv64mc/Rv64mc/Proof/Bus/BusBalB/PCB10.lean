/-
  Rv64mc.Proof.Bus.BusBalB.PCB10

  The block loop of `verify_bus_balance`'s side `k` with no abort (template labels 674 to 794): `BusBalT.SideB12`'s
  `bloop` with each block's parts the no-abort ports of `PCB1` to `PCB9` chained, from `BLInvB … cnt 0` at its head
  to the tail's join `TlInvB`. The callees' contracts are their no-abort ones with heap use; no abort is reachable.

  ## Main results

  * `bloopB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB9

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx NCm)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Proof.Layout.AddScaledBG (SpecBG)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The block loop of side `k` with no abort**, function `i` of `p` with `need` bytes of stack: from
    `BLInvB … cnt 0` at label 674 (pc 1348) to the tail's join (`TlInvB`, label 794, pc 1588). -/
theorem bloopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nP nM nF : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hcon : ConstBF env p L.constant.idx) (hadd : SpecBG env p L.addScaled.idx nS)
    (hpw : PwW env p L.paddingWeight.idx nP) (hmul : MulW env p L.mul.idx nM)
    (hev : FvW env p L.form_Evaluate.idx nF) :
    ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
      CtxB env top regs m →
      ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
        (∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
        ∀ R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro Q ret top rest regs m hstk h16 hW hC hCB k M1 t1 t2 t3 cnt htail
  have hn : 1152 ≤ need := by omega
  suffices h : ∀ d R M, (∃ j, j + d = cnt.toNat ∧ BLInvB env ret top regs m k M1 t1 t2 t3 cnt j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h cnt.toNat R M ⟨0, by omega, hI⟩
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI⟩ ih => ?_
  have h1454 := b1_4B env p i L hp hL hnS hadd hstk h16 hW hC hCB k M1 t1 t2 t3 cnt j
    (b1_5aB env p i L hp hL hnP hnM hpw hmul hstk h16 hW hC k M1 t1 t2 t3 cnt j
      (b1_5bB env p i L hp hL hnM hnF hmul hev hstk h16 hW hC k M1 t1 t2 t3 cnt j
        (fun R' M' h' => ih (d - 1) R' M' (by have := h'.1.2.2.2.2.2.2.1; omega)
          ⟨j + 1, by have := h'.1.2.2.2.2.2.2.1; omega, h'⟩) htail))
  exact b1_0B env p i L hp hstk hn h16 hW k M1 t1 t2 t3 cnt j
    (b1_1B env p i L hp hn hstk h16 hW hC k M1 t1 t2 t3 cnt j
      (b1_2B env p i L hp hn hstk h16 hW hC k M1 t1 t2 t3 cnt j
        (b1_3aB env p i L hp hL hnC hcon hstk h16 hW hC hCB k M1 t1 t2 t3 cnt j
          (b1_3bB env p i L hp hstk hn h16 hW hC k M1 t1 t2 t3 cnt j
            (fun R3 M3 h3 => il_loopB env p i L hp hL hnS hadd hstk h16 hW hC hCB k M1 t1 t2 t3 cnt j
              h1454 (NCm top k M1 j m).toNat R3 M3 ⟨0, by omega, h3⟩) h1454)))) R M hI

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.bloopB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.bloopB
