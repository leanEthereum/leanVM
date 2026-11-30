/-
  Rv64mc.Proof.Bus.GkrW.Defs

  The functional total contract of `verify_gkr_grand_products` (index 152, `FnT`): `GkrT.PreT` with the spec's
  `VerifyGkr.Pre` (the transcript at `t`, the slot and the transcript in a caller's frame) to `GkrT.PostT` with
  `VerifyGkr.Post` (the mirror's `verifyGkrRust depth`), writing at most `GkrT.Out`, or `a0 = 2`. And the values the
  parts carry at the cuts the functional parts share with `GkrT`'s: the loop's head (`HInvF`), an error path's start
  (`XInvF`), the `Ok`'s stores (`OInvF`) and the epilogue (`FInvF`). At each, `G` (the whole run of the mirror from
  the entry's state `t`) is the rest of the run from the current transcript state, the count root in `(x27, x26)`.

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `G`, `cntR`, `TrW`, `HInvF`, `XInvF`, `OInvF`, `FInvF`
-/

import Rv64mc.Proof.Bus.GkrT.Entry
import Rv64mc.Proof.Bus.GkrW.Run
import Rv64mc.Spec.Bus.VerifyGkr
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.GkrT (PreT PostT Out HInv XInv OInv FInv)

/-- The functional precondition: `PreT` and the spec's `Pre`. -/
def PreF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Bus.VerifyGkr.Pre env t regs m

/-- The functional postcondition: `PostT` and the spec's `Post`. -/
def PostF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Bus.VerifyGkr.Post env t regs m r' m'

/-- **The functional total contract of `verify_gkr_grand_products`.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (PreF env t) (PostF env t) Out AbortStop

/-- **Its windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsW env p i need (PreF env t) (PostF env t) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t => (h t).holds_abort_code

/-- The mirror's whole run from the entry's state. -/
def G (t : Model.TState) (regs : Reg → Word) : Option ((E × List E × List E) × Model.TState) :=
  (Model.verifyGkrRust (regs .x11).toNat).run t

/-- The count root, its limbs in `(x27, x26)` from the entry's second `next_scalar` to the `Ok`'s stores. -/
def cntR (R : Reg → Word) : E := Model.ofLimbsW (R .x27, R .x26)

/-- The transcript (`a2`) at `tj` in `M`, reading the entry's proof. -/
def TrW (env : Env) (t : Model.TState) (regs : Reg → Word) (M : MachineState) (tj : Model.TState) : Prop :=
  TranscriptAt env M (regs .x12) tj ∧ tj.proof = t.proof

/-- **The loop's head with values**: `HInv`, the grind count `0` in `x11` and at `sp + 0x38` (from which the back
    edge reloads it), and values `vs` at `(x24, x23)`, the point `pt` at `(x25, x20)`, the
    transcript at `tj`, with `G` the rest of the layer loop from there. -/
def HInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  HInv env ret top regs m layer R M ∧ R .x11 = 0#64 ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    ∃ vs pt tj,
    G t regs = finR (cntR R) ((Model.gkrLoopRust layer.toNat vs pt).run tj) ∧ TrW env t regs M tj ∧
      SliceArgs EListAt M (R .x24) (R .x23) (vs.map Model.limbs) ∧
      SliceArgs EListAt M (R .x25) (R .x20) (pt.map Model.limbs)

/-- **An error path's start with values**: `XInv`, and the mirror fails. -/
def XInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  XInv env ret top regs m R M ∧ G t regs = none

/-- A vector's words `(cap, ptr, len)` holding `xs`, allocated by the call unless of no capacity. -/
def VecW (env : Env) (m M : MachineState) (cap ptr len : Word) (xs : List E) : Prop :=
  SliceArgs EListAt M ptr len (xs.map Model.limbs) ∧
    (cap = 0#64 ∨ env.Fresh m M ptr (Layouts.E.byteSize * cap.toNat))

/-- **The `Ok`'s stores with values**: `OInv`, the mirror's answer, the point `(x10, x25, x20)` and the values
    `(x21, x24, x23)` vectors holding it, the transcript at its last state. -/
def OInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  OInv env ret top regs m R M ∧ ∃ pt vs tj, G t regs = some ((cntR R, pt, vs), tj) ∧ TrW env t regs M tj ∧
    VecW env m M (R .x10) (R .x25) (R .x20) pt ∧ VecW env m M (R .x21) (R .x24) (R .x23) vs

/-- **The epilogue with values**: `FInv` and the spec's `Post`. -/
def FInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FInv env ret top regs m R M ∧ Spec.Bus.VerifyGkr.Post env t regs m R M

end Rv64mc.Proof.Bus.GkrW
