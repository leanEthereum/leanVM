module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWAbsorb.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWAbsorbNonce.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWDuplex.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWDuplexInput.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateBackDigest.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateGrind.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateNextScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadCommitment.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadDigest.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Spec.Keccak
public import NativeRustcVm.Transcript.Merkle

/-!
# The contracts of `transcript.rs`'s sponge and cursor functions on AArch64

Each function uses the stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its
precondition) and returns with the callee-saved registers and SP kept (`Saved`), no byte changed
outside its outputs and that stack. Those that permute (`duplex` and its callers) read the round
constants (`RcAt`); the state they permute is apart from them.

The sponge's functions take it at `p` (X0) representing the model's `sp`
(`NativeRustcVm.Transcript.SpongeAt`); the transcript's take the `TState` at `t` representing the
model's `s`, its cursors in the proof area `a` (`NativeRustcVm.Transcript.TStateAt`), and leave it
representing the model's next state. A `VM` step's `none` is the Rust's `None`: a tag word `0`
(`Option<EW>`, `Option<Digest>`) or X0 = `0` (`Option<()>`), and on it the contract says nothing
more of the `TState` than the frame.

- `SpongeW::duplex_input(p)`: the lanes become `sp.duplexInput`.
- `SpongeW::duplex(p)`: `sp.duplex`.
- `SpongeW::absorb(p, &x, tag)` (X0, X1, X2): `sp.absorb x tag`.
- `SpongeW::squeeze(out, p)` (X0, X1): `sp.squeeze`, writing the challenge at `out`.
- `SpongeW::absorb_nonce(p, &nonce)` (X0, X1): `sp.absorbNonce nonce`, the lane in X0.
- `TState::next_scalar(out, t)` (X0, X1): `nextScalar`, the `Option<EW>` at `out`.
- `TState::back_digest(out, t)` (X0, X1): `backDigest`, the `Option<Digest>` at `out`
  (`OptDigestAt`).
- `TState::read_scalar(out, t)` (X0, X1): `readScalar`, the `Option<EW>` at `out`.
- `TState::read_scalars(t, out, n)` (X0, X1, X2): `readScalars n`, the elements at `out`.
- `TState::sample_challenges(t, out, n)` (X0, X1, X2): `sampleChallenges n` (never `none`).
- `TState::grind(t)` (X0): the emitted specialization `grind 17`.
- `TState::read_digest(out, t)` (X0, X1): `readDigest`, the `Option<Digest>` at `out`.
- `TState::read_commitment(t, height, width, row)` (X0 to X3; fewer than `maxRoots` roots read,
  the Rust rejecting at `MAX_ROOTS`): `readCommitment height width row`.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript

@[expose] public section

/-! ## Stacks -/

/-- `duplex_input` uses no stack. -/
def duplexInputStack : Nat := 0
/-- The stack `duplex` uses: its 16-byte frame and `keccak_f`'s. -/
def duplexStack : Nat := 16 + keccakFStack
/-- The stack `absorb` uses: its 32-byte frame and `duplex`'s. -/
def absorbStack : Nat := 32 + duplexStack
/-- The stack `squeeze` uses: its 32-byte frame and `duplex`'s. -/
def squeezeStack : Nat := 32 + duplexStack
/-- The stack `absorb_nonce` uses: its 16-byte frame and `absorb`'s (above `duplex`'s). -/
def absorbNonceStack : Nat := 16 + absorbStack
/-- `next_scalar` uses no stack. -/
def nextScalarStack : Nat := 0
/-- The stack `back_digest` uses: its 48-byte frame. -/
def backDigestStack : Nat := 48
/-- The stack `read_scalar` uses: its 96-byte frame and `absorb`'s. -/
def readScalarStack : Nat := 96 + absorbStack
/-- The stack `read_scalars` uses: its 112-byte frame and `read_scalar`'s. -/
def readScalarsStack : Nat := 112 + readScalarStack
/-- The stack `sample_challenges` uses: its 80-byte frame and `squeeze`'s. -/
def sampleChallengesStack : Nat := 80 + squeezeStack
/-- The stack `grind` uses: its 80-byte frame and `absorb_nonce`'s. -/
def grindStack : Nat := 80 + absorbNonceStack
/-- The stack `read_digest` uses: its 96-byte frame and `absorb`'s. -/
def readDigestStack : Nat := 96 + absorbStack
/-- The stack `read_commitment` uses: its 128-byte frame and `read_digest`'s. -/
def readCommitmentStack : Nat := 128 + readDigestStack

section
variable [Kraken.Labels]

/-! ## Footprints -/

/-- The sponge at `p` for a function using `n` bytes of stack: data memory, not wrapping, apart
from the stack and the round constants. -/
def SpongeOk (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem p spongeBytes ∧ NoWrap p spongeBytes ∧
    Apart p spongeBytes (stackBelow m n) n ∧ Apart p spongeBytes rcAddr 192

/-- The `TState` at `t` and its proof area for a function using `n` bytes of stack: apart from
the stack, the `TState` apart from the round constants. -/
def TStateOk (m : MachineData) (t : BitVec 64) (a : NativeRustcVm.Region) (n : Nat) : Prop :=
  Apart t tstateBytes (stackBelow m n) n ∧ Apart a.addr a.size (stackBelow m n) n ∧
    Apart t tstateBytes rcAddr 192

/-- An output of `n` bytes at `o` beside the `TState` at `t`: data memory, not wrapping, apart
from the `TState`, its proof area, the stack and the round constants. -/
def OutOk (m : MachineData) (t : BitVec 64) (a : NativeRustcVm.Region) (o : BitVec 64) (n N : Nat) :
    Prop :=
  Mapped m.dmem o n ∧ NoWrap o n ∧ Apart o n t tstateBytes ∧ Apart o n a.addr a.size ∧
    Apart o n (stackBelow m N) N ∧ Apart o n rcAddr 192

/-- `Some`/`None` of `Option<()>` in X0. -/
def okWord (b : Bool) : UInt64 := if b then 1 else 0

/-! ## The sponge -/

/-- `duplex_input`'s precondition. -/
def DuplexInputPre (sp : SpongeW) (m : MachineData) : Prop :=
  StackOk m duplexInputStack ∧ SpongeOk m m.regs.X0.toBitVec duplexInputStack ∧
    SpongeAt m.dmem m.regs.X0.toBitVec sp

/-- `duplex_input`'s postcondition. -/
def DuplexInputPost (sp : SpongeW) (m m' : MachineData) : Prop :=
  let p := m.regs.X0.toBitVec
  SpongeAt m'.dmem p { sp with state := sp.duplexInput } ∧
    SameOutside m.dmem m'.dmem (InRange p spongeBytes) ∧ Saved m m'

/-- `duplex`'s precondition. -/
def DuplexPre (sp : SpongeW) (m : MachineData) : Prop :=
  StackOk m duplexStack ∧ RcAt m duplexStack ∧ SpongeOk m m.regs.X0.toBitVec duplexStack ∧
    SpongeAt m.dmem m.regs.X0.toBitVec sp

/-- `duplex`'s postcondition. -/
def DuplexPost (sp : SpongeW) (m m' : MachineData) : Prop :=
  let p := m.regs.X0.toBitVec
  SpongeAt m'.dmem p sp.duplex ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p spongeBytes q ∨
      InRange (stackBelow m duplexStack) duplexStack q) ∧ Saved m m'

/-- `absorb`'s precondition. Its input may lie in its caller's frame. -/
def AbsorbPre (sp : SpongeW) (x : EW) (m : MachineData) : Prop :=
  StackOk m absorbStack ∧ RcAt m absorbStack ∧ SpongeOk m m.regs.X0.toBitVec absorbStack ∧
    SpongeAt m.dmem m.regs.X0.toBitVec sp ∧ NativeRustcVm.EWAt m.dmem m.regs.X1.toBitVec x ∧
    NoWrap m.regs.X1.toBitVec 24 ∧ Apart m.regs.X1.toBitVec 24 m.regs.X0.toBitVec spongeBytes ∧
    Apart m.regs.X1.toBitVec 24 (stackBelow m absorbStack) absorbStack

/-- `absorb`'s postcondition. -/
def AbsorbPost (sp : SpongeW) (x : EW) (m m' : MachineData) : Prop :=
  let p := m.regs.X0.toBitVec
  SpongeAt m'.dmem p (sp.absorb x m.regs.X2) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p spongeBytes q ∨
      InRange (stackBelow m absorbStack) absorbStack q) ∧ Saved m m'

/-- `squeeze`'s precondition. -/
def SqueezePre (sp : SpongeW) (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  let p := m.regs.X1.toBitVec
  StackOk m squeezeStack ∧ RcAt m squeezeStack ∧ SpongeOk m p squeezeStack ∧
    SpongeAt m.dmem p sp ∧ Mapped m.dmem o 24 ∧ NoWrap o 24 ∧ Apart o 24 p spongeBytes ∧
    Apart o 24 (stackBelow m squeezeStack) squeezeStack ∧ Apart o 24 rcAddr 192

/-- `squeeze`'s postcondition. -/
def SqueezePost (sp : SpongeW) (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  let p := m.regs.X1.toBitVec
  NativeRustcVm.EWAt m'.dmem o sp.squeeze.1 ∧ SpongeAt m'.dmem p sp.squeeze.2 ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 24 q ∨ InRange p spongeBytes q ∨
      InRange (stackBelow m squeezeStack) squeezeStack q) ∧ Saved m m'

/-- `absorb_nonce`'s precondition. -/
def AbsorbNoncePre (sp : SpongeW) (nonce : EW) (m : MachineData) : Prop :=
  StackOk m absorbNonceStack ∧ RcAt m absorbNonceStack ∧
    SpongeOk m m.regs.X0.toBitVec absorbNonceStack ∧ SpongeAt m.dmem m.regs.X0.toBitVec sp ∧
    NativeRustcVm.EWAt m.dmem m.regs.X1.toBitVec nonce ∧ NoWrap m.regs.X1.toBitVec 24 ∧
    Apart m.regs.X1.toBitVec 24 m.regs.X0.toBitVec spongeBytes ∧
    Apart m.regs.X1.toBitVec 24 (stackBelow m absorbNonceStack) absorbNonceStack

/-- `absorb_nonce`'s postcondition. -/
def AbsorbNoncePost (sp : SpongeW) (nonce : EW) (m m' : MachineData) : Prop :=
  let p := m.regs.X0.toBitVec
  let r := sp.absorbNonce nonce
  m'.regs.X0 = r.1 ∧ SpongeAt m'.dmem p r.2 ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p spongeBytes q ∨
      InRange (stackBelow m absorbNonceStack) absorbNonceStack q) ∧ Saved m m'

/-! ## The transcript -/

/-- What a `VM` step leaves at `t`: on `some`, the `TState` represents the next state. -/
def NextAt {α : Type} (d : Mem 64) (t : BitVec 64) (a : NativeRustcVm.Region) (r : Option (α × TState)) :
    Prop :=
  ∀ x s', r = some (x, s') → TStateAt d t a s'

/-- `next_scalar`'s precondition. -/
def NextScalarPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec
  StackOk m nextScalarStack ∧ TStateAt m.dmem t a s ∧ TStateOk m t a nextScalarStack ∧
    OutOk m t a m.regs.X0.toBitVec 32 nextScalarStack

/-- `next_scalar`'s postcondition. -/
def NextScalarPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o ((nextScalar.run s).map (·.1)) ∧ NextAt m'.dmem t a (nextScalar.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m nextScalarStack) nextScalarStack q) ∧ Saved m m'

/-- `read_scalar`'s precondition. -/
def ReadScalarPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec
  StackOk m readScalarStack ∧ RcAt m readScalarStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readScalarStack ∧ OutOk m t a m.regs.X0.toBitVec 32 readScalarStack

/-- `read_scalar`'s postcondition. -/
def ReadScalarPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o ((readScalar.run s).map (·.1)) ∧ NextAt m'.dmem t a (readScalar.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m readScalarStack) readScalarStack q) ∧ Saved m m'

/-- `read_scalars`'s precondition: the output, `n` elements at X1, X2 = `n`. -/
def ReadScalarsPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  StackOk m readScalarsStack ∧ RcAt m readScalarsStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readScalarsStack ∧
    OutOk m t a m.regs.X1.toBitVec (24 * m.regs.X2.toNat) readScalarsStack

/-- `read_scalars`'s postcondition. -/
def ReadScalarsPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let o := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  let r := (readScalars n).run s
  m'.regs.X0 = okWord r.isSome ∧
    (∀ xs s', r = some (xs, s') → NativeRustcVm.EWsAt m'.dmem o xs.toList) ∧
    NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o (24 * n) q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m readScalarsStack) readScalarsStack q) ∧ Saved m m'

/-- `sample_challenges`'s precondition: the output, `n` elements at X1, X2 = `n`. -/
def SampleChallengesPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  StackOk m sampleChallengesStack ∧ RcAt m sampleChallengesStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a sampleChallengesStack ∧
    OutOk m t a m.regs.X1.toBitVec (24 * m.regs.X2.toNat) sampleChallengesStack

/-- `sample_challenges`'s postcondition. -/
def SampleChallengesPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let o := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  (∃ xs s', (sampleChallenges n).run s = some (xs, s') ∧ NativeRustcVm.EWsAt m'.dmem o xs.toList ∧
    TStateAt m'.dmem t a s') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o (24 * n) q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m sampleChallengesStack) sampleChallengesStack q) ∧ Saved m m'

/-- `back_digest`'s precondition: the output (X0, 40 bytes). -/
def BackDigestPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec
  StackOk m backDigestStack ∧ TStateAt m.dmem t a s ∧ TStateOk m t a backDigestStack ∧
    OutOk m t a m.regs.X0.toBitVec 40 backDigestStack

/-- `back_digest`'s postcondition. -/
def BackDigestPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let o := m.regs.X0.toBitVec
  OptDigestAt m'.dmem o ((backDigest.run s).map (·.1)) ∧ NextAt m'.dmem t a (backDigest.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 40 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m backDigestStack) backDigestStack q) ∧ Saved m m'

/-- `read_digest`'s precondition: the 40-byte option output is in X0, the transcript in X1. -/
def ReadDigestPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec
  StackOk m readDigestStack ∧ RcAt m readDigestStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readDigestStack ∧ OutOk m t a m.regs.X0.toBitVec 40 readDigestStack

/-- `read_digest`'s postcondition. -/
def ReadDigestPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X1.toBitVec; let o := m.regs.X0.toBitVec
  OptDigestAt m'.dmem o ((readDigest.run s).map (·.1)) ∧ NextAt m'.dmem t a (readDigest.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 40 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m readDigestStack) readDigestStack q) ∧ Saved m m'

/-- `grind`'s precondition. The only emitted specialization checks 17 low bits. -/
def GrindPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  StackOk m grindStack ∧ RcAt m grindStack ∧ TStateAt m.dmem t a s ∧ TStateOk m t a grindStack

/-- `grind`'s postcondition. -/
def GrindPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  let r := (grind 17).run s
  m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨
      InRange (stackBelow m grindStack) grindStack q) ∧ Saved m m'

/-- `read_commitment`'s precondition: fewer than `maxRoots` roots read. -/
def ReadCommitmentPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  StackOk m readCommitmentStack ∧ RcAt m readCommitmentStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readCommitmentStack ∧ s.roots.size < maxRoots

/-- `read_commitment`'s postcondition. -/
def ReadCommitmentPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec
  let r := (readCommitment m.regs.X1.toNat m.regs.X2.toNat m.regs.X3.toNat).run s
  m'.regs.X0 = okWord r.isSome ∧ NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨
      InRange (stackBelow m readCommitmentStack) readCommitmentStack q) ∧ Saved m m'

end

end

end NativeRustcVmArm
