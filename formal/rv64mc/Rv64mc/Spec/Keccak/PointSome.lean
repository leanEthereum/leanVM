/-
  Rv64mc.Spec.Keccak.PointSome

  The contract of `<Vec<Option<E>> as SpecFromIterNested>::from_iter` as the image has it: `verify_layer`'s
  `claim.point.iter().map(|x| Some(*x))`, the model's `claim.point.map some` (`Model.verifyLayerRust`'s first
  `sumcheck`). The result's slot (`sret`) in `a0`, the slice's ends in `a1`, `a2`. Where it returns, the slot holds a
  new vector (`NewVecOptE`: capacity its length, its buffer fresh unless empty) of `Some` of each element.
-/

import Rv64mc.Spec.Runtime.Vec
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Spec.Keccak.PointSome

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript

/-- **The `Vec<Option<E>>` at `sret` holds `xs`**, in a buffer that is new: empty, or fresh. -/
def NewVecOptE (env : Env) (m m' : MachineState) (sret : Word) (xs : List (Option E)) : Prop :=
  ∃ q, VecAt (ArrayAt Layouts.OptionE.byteSize OptionEAt) m' sret q xs.length xs ∧
    (xs.length = 0 ∨ env.Fresh m m' q (Layouts.OptionE.byteSize * xs.length))

def Pre (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SretPre env regs m ∧ EListAt m (regs .x11) (xs.map Model.limbs) ∧
    (regs .x12).toNat = (regs .x11).toNat + Layouts.E.byteSize * xs.length ∧
    env.Owned m (regs .x2) (regs .x11) (Layouts.E.byteSize * xs.length)

def Post (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  NewVecOptE env m m' (regs .x10) (xs.map some)

/-- **The contract of `verify_layer`'s `from_iter` over `Some`**, function `i` of `p` with `need` bytes of stack,
    for every source. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, Holds env p i need (Pre env xs) (Post env xs) SretVecOut

end Rv64mc.Spec.Keccak.PointSome
