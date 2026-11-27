/-
  Rv64mc.Proof.Bus.BusBalT.SideOk

  `verify_bus_balance`'s side loop (`SideLoopT`, template labels 477 to 843), by induction on the sides left: each
  side's body from `LInv k` through `dot` (`side_d`), the block loop (`BLoopT`, a hypothesis: proved apart), the tail
  (`side_e`) to `LInv (k + 1)` or, after the third side, `OInv`.

  The tail takes `XOk` at its join, three facts `LInv` does not carry (`SideE1`); `side_ok` takes them as the
  hypothesis `hx` until `LInv` carries them.

  ## Main definitions

  * `BLoopT`

  ## Main results

  * `side_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideE6
import Rv64mc.Proof.Bus.BusBalT.SideStmt

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The block loop of side `k`**, function `i` of `p` with `need` bytes of stack: from `BLInv … cnt 0` at label 674
    (pc 1348) to the tail's join (`TlInv`, label 794, pc 1588), or the guest's abort. -/
def BLoopT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
      (∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩

/-- **The side loop of `verify_bus_balance`**, given its block loop (`hb`) and `XOk` at the tail's join (`hx`). -/
theorem side_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nH nR nE nD nU nB nG : Nat} (hnA : 1152 + nA ≤ need) (hnH : 1152 + nH ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need) (hnU : 1152 + nU ≤ need)
    (hnB : 1152 + nB ≤ need) (hnG : 1152 + nG ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Runtime.Aborts env p L.handleError.idx nH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nE)
    (hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    (hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    (hb : BLoopT env p i need)
    (hx : ∀ {ret top : Word} {regs : Reg → Word} {m : MachineState} (k : Nat) (M1 : MachineState)
      (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState),
      TlInv env ret top regs m k M1 t1 t2 t3 R M → XOk env top m k M1 M) :
    SideLoopT env p i need := by
  intro Q ret top rest regs m hstop hstk h16 hW hC hexit
  suffices h : ∀ d k R M, k + d = 2 → LInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 2 0 R M rfl hI
  intro d
  induction d with
  | zero =>
    intro k R M hkd hI
    refine side_d env p i L hp hL hnA hnH hnR hnE hnD hal hhe hrs heq hdot hstop hstk h16 hW hC k
      (fun M1 t1 t2 t3 cnt => hb hstop hstk h16 hW hC k M1 t1 t2 t3 cnt (fun R' M' h => ?_)) ?_ R M hI
    · exact side_e env p i L hp hL hnU hnB hnG hsum hpb hgo hstop hstk h16 hW hC k M1 t1 t2 t3
        (fun R M h3 => absurd h3.2.2.2.2.2.1 (by omega)) hexit R' M' h (hx k M1 t1 t2 t3 R' M' h)
    · intro M1 t1 t2 t3 R' M' h
      exact side_e env p i L hp hL hnU hnB hnG hsum hpb hgo hstop hstk h16 hW hC k M1 t1 t2 t3
        (fun R M h3 => absurd h3.2.2.2.2.2.1 (by omega)) hexit R' M' h (hx k M1 t1 t2 t3 R' M' h)
  | succ d ih =>
    intro k R M hkd hI
    refine side_d env p i L hp hL hnA hnH hnR hnE hnD hal hhe hrs heq hdot hstop hstk h16 hW hC k
      (fun M1 t1 t2 t3 cnt => hb hstop hstk h16 hW hC k M1 t1 t2 t3 cnt (fun R' M' h => ?_)) ?_ R M hI
    · exact side_e env p i L hp hL hnU hnB hnG hsum hpb hgo hstop hstk h16 hW hC k M1 t1 t2 t3
        (fun R M h3 => ih (k + 1) R M (by omega) h3) hexit R' M' h (hx k M1 t1 t2 t3 R' M' h)
    · intro M1 t1 t2 t3 R' M' h
      exact side_e env p i L hp hL hnU hnB hnG hsum hpb hgo hstop hstk h16 hW hC k M1 t1 t2 t3
        (fun R M h3 => ih (k + 1) R M (by omega) h3) hexit R' M' h (hx k M1 t1 t2 t3 R' M' h)

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.side_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.side_ok
