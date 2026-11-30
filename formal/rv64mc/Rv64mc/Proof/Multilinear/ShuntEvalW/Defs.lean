/-
  Rv64mc.Proof.Multilinear.ShuntEvalW.Defs

  The functional total contract of `<GenericShunt<Map<slice::Iter<Vec<E>>, _>, Result<Infallible, VerifierError>> as
  Iterator>::next` (index 172, `FnT`): from `ShuntEvalT.PreT`, unless the cursor is at the slice's end the current
  vector's elements `c` and the point's vector's elements `pt` (each a slice of live `E`s), it is one step of
  `Model.multilinearEvalRust c pt`: `Some` of the value with the residual's first word kept, or `None` with the
  residual's first word not `Ok`'s niche; at the end the residual's first word is kept.

  ## Main definitions

  * `cur`, `ESl`, `PreF`, `Step`, `PostF`, `FnT`, `specW`
-/

import Rv64mc.Proof.Multilinear.ShuntEvalT
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Model.Multilinear
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Multilinear.ShuntEvalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Multilinear.ShuntEvalT (PreT PostT OutT)

/-- The vector header at `h` holds the live `E`s `xs`: its pointer (`+ 8`) and length (`+ 16`). -/
def ESl (env : Env) (m : MachineState) (h : Word) (xs : List E) : Prop :=
  SliceArgs EListAt m (m.getMem (h + 8#64)) (m.getMem (h + 16#64)) (xs.map Model.limbs) ∧
    env.Live m (m.getMem (h + 8#64)) (Layouts.E.byteSize * xs.length)

/-- The functional precondition: `PreT`, unless at the end the current vector (at the cursor) holds `c`, the
    point's vector (the shunt's third word) holds `pt`, the residual apart from the slot (the `Some` branch writes
    the slot's tag), and the shunt in a caller's frame (the cursor's store, before the call, then misses every live
    element). -/
def PreF (env : Env) (c pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) → ESl env m (m.getMem (regs .x11)) c) ∧
    ESl env m (m.getMem (regs .x11 + 16#64)) pt ∧
    ((regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 24#64)).toNat ∨
      (m.getMem (regs .x11 + 24#64)).toNat + 16 ≤ (regs .x10).toNat) ∧
    (regs .x2).toNat ≤ (regs .x11).toNat

/-- One step before the end: the mirror's `multilinearEvalRust c pt`. -/
def Step (c pt : List E) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  match Model.multilinearEvalRust c pt with
  | some v => OptionEAt m' (regs .x10) (some v) ∧
      m'.getMem (m.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64))
  | none => OptionEAt m' (regs .x10) none ∧
      m'.getMem (m.getMem (regs .x11 + 24#64)) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

/-- The functional postcondition: `PostT`, `Step` before the end, the residual's first word kept at it. -/
def PostF (c pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT regs m r' m' ∧ (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) → Step c pt regs m m') ∧
    (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) →
      m'.getMem (m.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)))

/-- **The functional total contract of the shunt's `next`.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c pt, HoldsT env p i need (PreF env c pt) (PostF c pt) OutT AbortStop

/-- **Its windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c pt, HoldsW env p i need (PreF env c pt) (PostF c pt) OutT

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun c pt => (h c pt).holds_abort_code

end Rv64mc.Proof.Multilinear.ShuntEvalW
