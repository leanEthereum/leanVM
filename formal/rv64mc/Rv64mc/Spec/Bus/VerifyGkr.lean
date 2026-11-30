/-
  Rv64mc.Spec.Bus.VerifyGkr

  The contract of `verifier::bus::verify_gkr_grand_products(depth, transcript) -> Result<(E, Vec<E>, Vec<E>),
  VerifierError>`: the result's slot (`sret`, `Layouts.ResultGkr`, 64 bytes) in `a0`, the depth in `a1`, the
  transcript in `a2`. It is the mirror's `Model.verifyGkrRust depth`: where the mirror returns the count root, the
  point and the values with `t'`, the slot holds `Ok` of a fresh `Vec` of the point at `+ 0`, the count root's limbs
  at `+ 24` and a fresh `Vec` of the values at `+ 40`, and the transcript is `t'`; where it fails, the slot holds
  `Err` (`usize::MAX` in its first word). It writes the slot and the transcript's sponge and stream offset (`Out`).
-/

import Rv64mc.Spec.Transcript.NextScalar
import Rv64mc.Spec.Multilinear.Basic
import Rv64mc.Model.Bus

namespace Rv64mc.Spec.Bus.VerifyGkr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

/-- The slot (`a0`) and the transcript (`a2`) in a caller's frame, the slot apart from the transcript and its
    `Proof`, which is safe from the call. -/
def Objects (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InFrame (regs .x2) (regs .x12) Layouts.Transcript.byteSize ∧
    InFrame (regs .x2) (regs .x10) Layouts.ResultGkr.byteSize ∧ ProofSafe env m (regs .x2) (regs .x12) ∧
    Apart (regs .x10) Layouts.ResultGkr.byteSize (regs .x12) Layouts.Transcript.byteSize ∧
    Apart (regs .x10) Layouts.ResultGkr.byteSize (proofAddr m (regs .x12)) Layouts.Proof.byteSize

def Pre (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAt env m (regs .x12) t ∧ Objects env regs m

def Post (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  match (Model.verifyGkrRust (regs .x11).toNat).run t with
  | some ((count, point, values), t') =>
    Multilinear.FreshVecE env m m' (regs .x10) point ∧ EAt m' (regs .x10 + 24#64) (Model.limbs count) ∧
      Multilinear.FreshVecE env m m' (regs .x10 + 40#64) values ∧ TranscriptAt env m' (regs .x12) t'
  | none => m'.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultGkr.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultGkr.Err.tag

/-- What it writes besides its stack and what it allocates: the slot, the transcript's sponge and stream offset. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.ResultGkr.byteSize b ∨ InRange (regs .x12) Layouts.Sponge.byteSize b ∨
    b = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset

/-- **The contract of `verify_gkr_grand_products`**, function `i` of `p` with `need` bytes of stack (its frame is
    416 bytes), for every transcript state. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (Pre env t) (Post env t) Out

end Rv64mc.Spec.Bus.VerifyGkr
