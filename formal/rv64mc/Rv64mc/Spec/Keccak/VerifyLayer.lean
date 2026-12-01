/-
  Rv64mc.Spec.Keccak.VerifyLayer

  The contract of `verifier::keccak::verify_layer(transcript, shape, step, claim) -> Result<Claim, VerifierError>`
  as the image has it: the result's slot (`sret`, 88 bytes) in `a0`, the transcript in `a1`, the shape's `log_steps`
  and `depth` in `a2`, `a3`, the step in `a4`, the claim (`keccak::Claim`, by reference to the caller's copy) in
  `a5`. It is the mirror's `Model.verifyLayerRust ⟨logSteps, depth⟩ step claim`: where the mirror returns `c'` and
  `t'`, the slot holds `Ok` of `c'` (`ClaimAt`, its vectors allocated) and the transcript is `t'`; where it fails, the
  slot holds `Err` (`Layouts.ResultKeccakClaim`'s niche tag). It writes the slot and the transcript (`Out`, as
  `next_scalars`').

  The slot and the claim are in a caller's frame, apart from each other and from the transcript and its `Proof`
  (`SlotArgs`); at the image's two call sites (`verify_keccak`, template steps 263 and 300) the slot is its frame's
  `sp + 0x560` and the claim `sp + 0x98`, then `sp + 0xf0`.
-/

import Rv64mc.Spec.Transcript.NextScalar
import Rv64mc.Model.KeccakGkr

namespace Rv64mc.Spec.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript

/-- **The `keccak::Claim` at `a` is `c`**: its vectors `mu` (`+ 0`), `point` (`+ 24`), `weights` (`+ 48`) of `E`s,
    allocated (`LiveVecAt`), and `value`'s limbs at `+ 72`. -/
def ClaimAt (env : Env) (m : MachineState) (a : Word) (c : KeccakClaim) : Prop :=
  LiveVecAt env Layouts.E.byteSize EListAt m (a + BitVec.ofNat 64 Layouts.KeccakClaim.mu) (c.mu.map Model.limbs) ∧
    LiveVecAt env Layouts.E.byteSize EListAt m (a + BitVec.ofNat 64 Layouts.KeccakClaim.point)
      (c.point.map Model.limbs) ∧
    LiveVecAt env Layouts.E.byteSize EListAt m (a + BitVec.ofNat 64 Layouts.KeccakClaim.weights)
      (c.weights.map Model.limbs) ∧
    EAt m (a + BitVec.ofNat 64 Layouts.KeccakClaim.value) (Model.limbs c.value)

def Pre (env : Env) (t : Model.TState) (c : KeccakClaim) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAt env m (regs .x11) t ∧ NextScalar.SlotArgs env Layouts.ResultKeccakClaim.byteSize regs m ∧
    ClaimAt env m (regs .x15) c ∧ InFrame (regs .x2) (regs .x15) Layouts.KeccakClaim.byteSize ∧
    Apart (regs .x15) Layouts.KeccakClaim.byteSize (regs .x10) Layouts.ResultKeccakClaim.byteSize ∧
    Apart (regs .x15) Layouts.KeccakClaim.byteSize (regs .x11) Layouts.Transcript.byteSize

def Post (env : Env) (t : Model.TState) (c : KeccakClaim) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) : Prop :=
  match (Model.verifyLayerRust ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c).run t with
  | some (c', t') => ClaimAt env m' (regs .x10) c' ∧ TranscriptAt env m' (regs .x11) t'
  | none => m'.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultKeccakClaim.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultKeccakClaim.Err.tag

/-- **The contract of `keccak::verify_layer`**, function `i` of `p` with `need` bytes of stack (its frame is 720
    bytes), for every transcript state and claim. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c, Holds env p i need (Pre env t c) (Post env t c) (NextScalar.Out Layouts.ResultKeccakClaim.byteSize)

end Rv64mc.Spec.Keccak.VerifyLayer
