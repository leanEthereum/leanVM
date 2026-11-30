/-
  Rv64mc.Proof.Bus.ShuntScalarsW.Defs

  The functional total contract of `<GenericShunt<Map<Range<usize>, verify_gkr_grand_products::{closure}>, _> as
  Iterator>::next` (index 171, `FnT`): from `ShuntScalarsT.PreT`, the transcript (the shunt's first word) at `t` in
  a caller's frame with its `Proof` safe from the call, on a range not exhausted it is one step of the mirror's
  `Model.TM.nextScalars (1 << size)` (`size` the word the shunt's second word points to): `Some` of a fresh `Vec` of
  the scalars with the transcript the mirror's and the residual's first word kept, or `None` with the residual's
  first word not `Ok`'s niche; on an exhausted range the transcript and the residual's first word are kept.

  ## Main definitions

  * `cntW`, `PreF`, `Step`, `PostF`, `FnT`, `specW`
-/

import Rv64mc.Proof.Bus.ShuntScalarsT
import Rv64mc.Spec.Multilinear.Basic
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.ShuntScalarsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.ShuntScalarsT (PreT PostT OutT)

/-- The count `next_scalars` is passed: `1 << size`, the shift's amount the size word's low six bits. -/
def cntW (m : MachineState) (a : Word) : Word := 1#64 <<< ((m.getMem (m.getMem (a + 8#64))) &&& 63#64).toNat

/-- The functional precondition: `PreT`, the transcript at `t`, in a caller's frame, its `Proof` safe; the residual
    apart from the slot; the shunt, the slot and the residual in a caller's frame (their stores then miss the
    proof's data, which `TranscriptAt` reads). -/
def PreF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ TranscriptAt env m (m.getMem (regs .x11)) t ∧
    InFrame (regs .x2) (m.getMem (regs .x11)) Layouts.Transcript.byteSize ∧
    ProofSafe env m (regs .x2) (m.getMem (regs .x11)) ∧
    Apart (regs .x10) 24 (m.getMem (regs .x11 + 32#64)) 16 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧
    (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x2).toNat ≤ (m.getMem (regs .x11 + 32#64)).toNat ∧
    (regs .x2).toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat

/-- One step on a range not exhausted: the mirror's `nextScalars (1 << size)`. -/
def Step (env : Env) (t : Model.TState) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  match (Model.TM.nextScalars (cntW m (regs .x11)).toNat).run t with
  | some (xs, t') => Spec.Multilinear.FreshVecE env m m' (regs .x10) xs ∧
      TranscriptAt env m' (m.getMem (regs .x11)) t' ∧
      m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64))
  | none => m'.getMem (regs .x10) = 18446744073709551615#64 ∧
      m'.getMem (m.getMem (regs .x11 + 32#64)) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

/-- The functional postcondition: `PostT`, `Step` on a range not exhausted, else the transcript and the residual's
    first word kept. -/
def PostF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) → Step env t regs m m') ∧
    (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) →
      TranscriptAt env m' (m.getMem (regs .x11)) t ∧
        m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)))

/-- **The functional total contract of the shunt's `next`.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (PreF env t) (PostF env t) OutT AbortStop

/-- **Its windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsW env p i need (PreF env t) (PostF env t) OutT

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t => (h t).holds_abort_code

end Rv64mc.Proof.Bus.ShuntScalarsW
