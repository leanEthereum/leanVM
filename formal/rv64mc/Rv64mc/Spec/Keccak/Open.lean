/-
  Rv64mc.Spec.Keccak.Open

  The contract of `verifier::keccak::open(transcript, shape, claim, first, count, value)
  -> Result<(Vec<E>, [E; 64], E), VerifierError>` as the image has it: the result's slot (`sret`, 1064 bytes,
  `Layouts.ResultLayerOut`) in `a0`, the transcript in `a1`, the shape's `log_steps` and `depth` in `a2`, `a3`, the
  claim (`keccak::Claim`, by reference) in `a4`, `first` and `count` in `a5`, `a6`, the value's limbs in `a7`, `t3`.
  It is the mirror's `Model.openRust ⟨logSteps, depth⟩ claim first count value`: where the mirror returns
  `(slot, row, value')` and `t'`, the slot holds `Ok`, the slot's challenges a vector (`LiveVecAt`) at `+ 0`, the
  row's `64` `E`s at `+ 24` and `value'` at `+ 1048`, and the transcript is `t'`; where it fails, the slot holds `Err`
  (the niche `-1` in its first word). It writes the slot and the transcript (`NextScalar.Out`).

  The slot, the transcript and the claim are in a caller's frame, the claim apart from the other two. Two bounds on
  the arguments: `depth ≤ 24`, so that `slot_bits` is not `0` and `vec![None; slot_bits]` is allocated, as `sumcheck`
  asks of its equalities; and `first + count < 2^32`, so that the slot index `25 (first + segment) + lane` the code
  computes in a `usize` does not wrap (the mirror's index is a natural number). At `verify_keccak`'s two call sites
  `first + count` is the shape's segment count, at most `24`.

  ## Main definitions

  * `Pre`, `Post`, `spec`
-/

import Rv64mc.Spec.Keccak.VerifyLayer

namespace Rv64mc.Spec.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)

/-- The shape `open` is called with: `log_steps` in `a2`, `depth` in `a3`. -/
abbrev shapeOf (regs : Reg → Word) : Model.KeccakShape := ⟨(regs .x12).toNat, (regs .x13).toNat⟩

def Pre (env : Env) (t : Model.TState) (c : KeccakClaim) (v : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAt env m (regs .x11) t ∧ NextScalar.SlotArgs env Layouts.ResultLayerOut.byteSize regs m ∧
    ClaimAt env m (regs .x14) c ∧ InFrame (regs .x2) (regs .x14) Layouts.KeccakClaim.byteSize ∧
    Apart (regs .x14) Layouts.KeccakClaim.byteSize (regs .x10) Layouts.ResultLayerOut.byteSize ∧
    Apart (regs .x14) Layouts.KeccakClaim.byteSize (regs .x11) Layouts.Transcript.byteSize ∧
    regs .x17 = (Model.limbs v).1 ∧ regs .x28 = (Model.limbs v).2 ∧
    (regs .x13).toNat ≤ 24 ∧ (regs .x15).toNat + (regs .x16).toNat < 2 ^ 32

def Post (env : Env) (t : Model.TState) (c : KeccakClaim) (v : E) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) : Prop :=
  match (Model.openRust (shapeOf regs) c (regs .x15).toNat (regs .x16).toNat v).run t with
  | some ((slot, row, v'), t') =>
    LiveVecAt env Layouts.E.byteSize EListAt m' (regs .x10) (slot.map Model.limbs) ∧
      EListAt m' (regs .x10 + 24#64) (row.map Model.limbs) ∧ EAt m' (regs .x10 + 1048#64) (Model.limbs v') ∧
      TranscriptAt env m' (regs .x11) t'
  | none => m'.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultLayerOut.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultLayerOut.Err.tag

/-- **The contract of `keccak::open`**, function `i` of `p` with `need` bytes of stack (its frame is 1296 bytes),
    for every transcript state, claim and value. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c v, Holds env p i need (Pre env t c v) (Post env t c v) (NextScalar.Out Layouts.ResultLayerOut.byteSize)

end Rv64mc.Spec.Keccak.Open
