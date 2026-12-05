/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartB28

  **Part B28 of `verify_bus_balance`, labels 2415 to 2667** (wave B2): from `Bp`, the bytecode checks. Unchecked or
  passing, to `Chkd` at 2668. Failing without a panic: the share's product to 2516 (`K2`, the kernel live), the value
  to 3504 and `Bytecode::evaluate`'s `Err` to 2457 (`KX`, the kernel freed).

  ## Main results

  * `Vx.b28`: the part
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartRes

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EqKernelC DotC EMulC)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Part B28, labels 2415 to 2667**: from `Bp`, to `Chkd` at 2668, or to one of the checks' failures without a
panic: 2516 (the share's product, `K2`), 3504 (the value, `KX`) or 2457 (`Bytecode::evaluate`'s `Err`, `KX`, its
word in `x11`). `liveC`, `regsC` and `mC` are a `Bp` state the cuts carry. -/
theorem b28 {nK nD nM nDe nE : Nat} (hEK : EqKernelC env p L.eqKernel.idx nK) (hnK : 0x5d0 + nK ≤ need)
    (hD : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need) (hM : EMulC env p L.mul.idx nM)
    (hnM : 0x5d0 + nM ≤ need) (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    (hEv : EvaluateC env p L.bytecode_Evaluate.idx nE) (hnE : 0x5d0 + nE ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb)
    (hk : ∀ live' regs' m', Chkd env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb →
      Run p i Q ret top rest m0 5336 regs' m')
    (hs : ∀ live' regs' m' liveC regsC mC kb d,
      K2 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC kb d →
      B.claim ≠ d * B.bv → Run p i Q ret top rest m0 5032 regs' m')
    (hv : ∀ live' regs' m' liveC regsC mC,
      KX env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC →
      Run p i Q ret top rest m0 7008 regs' m')
    (he : ∀ live' regs' m' liveC regsC mC,
      KX env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC →
      (regs' .x11).toNat < errVariants → Run p i Q ret top rest m0 4914 regs' m') :
    Run p i Q ret top rest m0 4830 regs m :=
  V.b28_skip h (fun _ hc => hk _ _ _ hc) fun _ h' hT => V.b28_ker hEK hnK h' hT fun _ _ _ _ h1 =>
    V.b28_dot hD hnD hM hnM h1
      (fun _ _ _ h2 hcl => V.b28_free hDe hnDe h2 hcl fun _ _ _ h3 => V.b28_eval hEv hnE h3 fun _ _ _ h4 =>
        V.b28_res h4 (fun _ hc => hk _ _ _ hc) (fun _ hx => hv _ _ _ _ _ _ hx) fun _ hx => he _ _ _ _ _ _ hx)
      fun _ _ _ h2 hne => hs _ _ _ _ _ _ _ _ h2 hne

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28

end Rv64mc.ProofF.Bus.VerifyBusBalance
