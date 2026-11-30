/-
  Rv64mc.Spec.Keccak.VerifyKeccak

  The contract of `verifier::keccak::verify_keccak(transcript, shape, instance, output)
  -> Result<KeccakOpenings, VerifierError>` as the image has it: the result's slot (`sret`, 88 bytes,
  `Layouts.ResultKeccakOpenings`) in `a0`, the transcript in `a1`, the shape's `log_steps` and `depth` in `a2`, `a3`,
  `instance` (a slice of `E`s) in `a4`, `a5`, `output` (`&[E; 25]`) in `a6`. It is the mirror's
  `Model.verifyKeccakRust ⟨logSteps, depth⟩ instance output`: where the mirror returns openings `o` and `t'`, the slot
  holds `Ok` of `o` (`OpeningsAt`: the inputs' point and slices, two vectors at `+ 0` and `+ 24`, the committed
  outputs' point and word at `+ 48` and `+ 72`, or the niche `usize::MAX` at `+ 48` for none) and the transcript is
  `t'`; where it fails, the slot holds `Err` (the niche `-1` in its first word). It writes the slot and the
  transcript (`NextScalar.Out`).

  The slot and the transcript are in a caller's frame (`SlotArgs`); `instance` and `output` are allocated (`Live`),
  so no call writes them. `depth ≤ 12`: the image's one call site (`walk`) passes `KECCAK_DEPTH = 12`; at most `12`
  the segments are at least two, so every claim the layers see has a point (`verify_layer`'s functional contract asks
  one) and every `open` has `depth ≤ 24` (`open`'s).

  ## Main definitions

  * `OpeningsAt`, `Pre`, `Post`, `spec`
-/

import Rv64mc.Spec.Keccak.Open

namespace Rv64mc.Spec.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript

/-- **The `KeccakOpenings` at `a` are `o`**: the inputs' point (`+ 0`) and slices (`+ 24`), vectors of `E`s, and the
    committed outputs (`+ 48`): their point a vector and their word at `+ 72`, or the niche `usize::MAX` for none. -/
def OpeningsAt (env : Env) (m : MachineState) (a : Word) (o : Model.KeccakOpenings) : Prop :=
  LiveVecAt env Layouts.E.byteSize EListAt m (a + BitVec.ofNat 64 Layouts.KeccakOpenings.inputs)
      (o.inputs.1.map Model.limbs) ∧
    LiveVecAt env Layouts.E.byteSize EListAt m (a + BitVec.ofNat 64 (Layouts.KeccakOpenings.inputs + 24))
      (o.inputs.2.map Model.limbs) ∧
    match o.outputs with
    | some (pt, w) =>
      LiveVecAt env Layouts.E.byteSize EListAt m (a + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs)
          (pt.map Model.limbs) ∧
        EAt m (a + BitVec.ofNat 64 (Layouts.KeccakOpenings.outputs + 24)) (Model.limbs w)
    | none => m.getMem (a + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs) = 18446744073709551615#64

/-- The shape `verify_keccak` is called with: `log_steps` in `a2`, `depth` in `a3`. -/
abbrev shapeOf (regs : Reg → Word) : Model.KeccakShape := ⟨(regs .x12).toNat, (regs .x13).toNat⟩

def Pre (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAt env m (regs .x11) t ∧ NextScalar.SlotArgs env Layouts.ResultKeccakOpenings.byteSize regs m ∧
    SliceArgs EListAt m (regs .x14) (regs .x15) (inst.map Model.limbs) ∧
    env.Live m (regs .x14) (Layouts.E.byteSize * inst.length) ∧
    EListAt m (regs .x16) (output.map Model.limbs) ∧ output.length = 25 ∧
    env.Live m (regs .x16) (Layouts.E.byteSize * 25) ∧ (regs .x13).toNat ≤ 12

def Post (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) : Prop :=
  match (Model.verifyKeccakRust (shapeOf regs) inst output).run t with
  | some (o, t') => OpeningsAt env m' (regs .x10) o ∧ TranscriptAt env m' (regs .x11) t'
  | none => m'.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultKeccakOpenings.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultKeccakOpenings.Err.tag

/-- **The contract of `keccak::verify_keccak`**, function `i` of `p` with `need` bytes of stack (its frame is 2544
    bytes), for every transcript state, `instance` and `output`. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t inst output, Holds env p i need (Pre env t inst output) (Post env t inst output)
    (NextScalar.Out Layouts.ResultKeccakOpenings.byteSize)

end Rv64mc.Spec.Keccak.VerifyKeccak
