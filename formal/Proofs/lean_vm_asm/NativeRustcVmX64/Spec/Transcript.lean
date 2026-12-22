module

public import NativeRustcVmX64.Spec.Keccak
public import NativeRustcVmX64.Basic
public import Bridge.Elf.X64.Spec.Got
public import NativeRustcVm.Transcript.Merkle
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWAbsorb.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWAbsorbNonce.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWDuplex.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWDuplexInput.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateBackDigest.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateGrind.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateNextScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadDigest.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names

/-!
# The contracts of `transcript.rs`'s sponge and cursor functions on x86-64

The AArch64 contracts (`NativeRustcVmArm.Spec.Transcript`) with the System V registers: arguments
in RDI, RSI, RDX, RCX, the result in RAX (and RDX). Each function uses the stack below RSP
(`<fn>Stack` bytes: its pushes, its frame, its callees' return addresses and stacks; `StackOk` in
its precondition also maps the return address at RSP) and returns with the callee-saved registers
kept (and RSP 8 above, `Spec`), no byte changed outside its outputs and that stack. Those that
permute (`duplex` and its callers) read the round constants (`RcAt`) and the `memcpy` GOT slot
(`GotAt`), protected from their existing data areas and stack. Other functions need no GOT premise.

The sponge's functions take it at `p` (RDI) representing the model's `sp`
(`NativeRustcVm.Transcript.SpongeAt`); the transcript's take the `TState` at `t` representing the
model's `s`, its cursors in the proof area `a` (`NativeRustcVm.Transcript.TStateAt`), and leave it
representing the model's next state. A `VM` step's `none` is the Rust's `None`: a tag word `0`
(`Option<EW>`, `Option<Digest>`) or AL = `0` (`Option<()>`, a `bool`: rustc sets AL alone,
`OkAl`), and on it the
contract says nothing more of the `TState` than the frame.

- `SpongeW::duplex_input(p)`: the lanes become `sp.duplexInput`.
- `SpongeW::duplex(p)`: `sp.duplex`.
- `SpongeW::absorb(p, x, tag)` (RDI, RSI pointing to `x`, RDX): `sp.absorb x tag`.
- `SpongeW::squeeze(out, p)` (RDI, RSI): `sp.squeeze`, the challenge at `out`.
- `SpongeW::absorb_nonce(p, nonce)` (RDI, RSI pointing to the nonce): `sp.absorbNonce nonce`,
  the lane in RAX.
- `TState::next_scalar(out, t)` (RDI, RSI): `nextScalar`, the `Option<EW>` at `out`.
- `TState::back_digest(out, t)` (RDI, RSI): `backDigest`, the `Option<Digest>` at `out`
  (`OptDigestAt`).
- `TState::read_digest(out, t)` (RDI, RSI): `readDigest`, the `Option<Digest>` at `out`.
- `TState::read_scalar(out, t)` (RDI, RSI): `readScalar`, the `Option<EW>` at `out`.
- `TState::read_scalars(t, out, n)` (RDI, RSI, RDX): `readScalars n`, the elements at `out`.
- `TState::sample_challenges(t, out, n)` (RDI, RSI, RDX): `sampleChallenges n` (never `none`).
- `TState::grind(t)` (RDI): rustc specializes the bit count to `Whir.queryGrindingBits`.
- `TState::read_commitment(t, height, width, row)` (RDI, RSI, RDX, RCX; fewer than `maxRoots`
  roots read, the Rust rejecting at `MAX_ROOTS`): `readCommitment height width row`.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript

@[expose] public section

/-! ## Stacks -/

/-- `duplex_input` uses no stack. -/
def duplexInputStack : Nat := 0
/-- The stack `duplex` uses: its push, then `keccak_f`'s return address and stack
(`duplex_input` uses only its return address). -/
def duplexStack : Nat := 8 + 8 + keccakFStack
/-- `absorb`'s pushes, then `duplex`'s return address and stack. -/
def absorbStack : Nat := 24 + 8 + duplexStack
/-- `squeeze`'s pushes, then `duplex`'s return address and stack. -/
def squeezeStack : Nat := 24 + 8 + duplexStack
/-- The stack `absorb_nonce` uses: its push, then `absorb`'s return address and stack (above
`duplex`'s). -/
def absorbNonceStack : Nat := 8 + 8 + absorbStack
/-- `next_scalar` uses no stack. -/
def nextScalarStack : Nat := 0
/-- `back_digest` uses no stack. -/
def backDigestStack : Nat := 0
/-- `read_digest`'s pushes and local frame, then `absorb`'s return address and stack. -/
def readDigestStack : Nat := 48 + 40 + 8 + absorbStack
/-- `read_scalar`'s pushes and local frame, then `absorb`'s return address and stack. -/
def readScalarStack : Nat := 24 + 64 + 8 + absorbStack
/-- `read_scalars`'s pushes and local frame, then `read_scalar`'s return address and stack. -/
def readScalarsStack : Nat := 48 + 56 + 8 + readScalarStack
/-- `sample_challenges`'s pushes and local frame, then `squeeze`'s return address and stack. -/
def sampleChallengesStack : Nat := 40 + 32 + 8 + squeezeStack
/-- `grind`'s push and local frame, then `absorb_nonce`'s return address and stack. -/
def grindStack : Nat := 8 + 64 + 8 + absorbNonceStack
/-- `read_commitment`'s pushes and local frame, then `read_digest`'s return address and stack. -/
def readCommitmentStack : Nat := 32 + 72 + 8 + readDigestStack

section
variable [Kraken.Labels]

/-! ## Footprints -/

/-- The sponge at `p` for a function using `n` bytes of stack: data memory, not wrapping, apart
from the stack (and the return address) and the round constants. -/
def SpongeOk (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem p spongeBytes ∧ NoWrap p spongeBytes ∧
    Apart p spongeBytes (stackBelow m n) (n + 8) ∧ Apart p spongeBytes rcAddr 192

/-- The `TState` at `t` and its proof area for a function using `n` bytes of stack: apart from
the stack (and the return address), the `TState` apart from the round constants. -/
def TStateOk (m : MachineData) (t : BitVec 64) (a : NativeRustcVm.Region) (n : Nat) : Prop :=
  Apart t tstateBytes (stackBelow m n) (n + 8) ∧ Apart a.addr a.size (stackBelow m n) (n + 8) ∧
    Apart t tstateBytes rcAddr 192

/-- An output of `n` bytes at `o` beside the `TState` at `t`: data memory, not wrapping, apart
from the `TState`, its proof area, the stack (and the return address) and the round
constants. -/
def OutOk (m : MachineData) (t : BitVec 64) (a : NativeRustcVm.Region) (o : BitVec 64) (n N : Nat) : Prop :=
  Mapped m.dmem o n ∧ NoWrap o n ∧ Apart o n t tstateBytes ∧ Apart o n a.addr a.size ∧
    Apart o n (stackBelow m N) (N + 8) ∧ Apart o n rcAddr 192

/-- `Some`/`None` of `Option<()>` as a word. -/
def okWord (b : Bool) : UInt64 := if b then 1 else 0

/-- `Some`/`None` of `Option<()>` in AL (rustc returns the `bool` in AL alone, `boolRet`). -/
def OkAl (m : MachineData) (b : Bool) : Prop := boolRet m = (okWord b).toNat

/-! ## The sponge -/

/-- `duplex_input`'s precondition. -/
def DuplexInputPre (sp : SpongeW) (m : MachineData) : Prop :=
  StackOk m duplexInputStack ∧ SpongeOk m (reg m .rdi) duplexInputStack ∧
    SpongeAt m.dmem (reg m .rdi) sp

/-- `duplex_input`'s postcondition. -/
def DuplexInputPost (sp : SpongeW) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  SpongeAt m'.dmem p { sp with state := sp.duplexInput } ∧
    SameOutside m.dmem m'.dmem (InRange p spongeBytes) ∧ Saved m m'

/-- `duplex`'s precondition. -/
def DuplexPre (sp : SpongeW) (m : MachineData) : Prop :=
  StackOk m duplexStack ∧ RcAt m duplexStack ∧ SpongeOk m (reg m .rdi) duplexStack ∧
    SpongeAt m.dmem (reg m .rdi) sp ∧
    GotAt m duplexStack [(reg m .rdi, spongeBytes), (rcAddr, 192)] ["memcpy"]

/-- `duplex`'s postcondition. -/
def DuplexPost (sp : SpongeW) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  SpongeAt m'.dmem p sp.duplex ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p spongeBytes q ∨
      InRange (stackBelow m duplexStack) duplexStack q) ∧ Saved m m'

/-- `absorb`'s precondition. -/
def AbsorbPre (sp : SpongeW) (x : EW) (m : MachineData) : Prop :=
  let p := reg m .rdi; let i := reg m .rsi
  StackOk m absorbStack ∧ RcAt m absorbStack ∧ SpongeOk m p absorbStack ∧
    SpongeAt m.dmem p sp ∧ NativeRustcVm.EWAt m.dmem i x ∧ NoWrap i 24 ∧
    Apart i 24 p spongeBytes ∧ Apart i 24 (stackBelow m absorbStack) (absorbStack + 8) ∧
    GotAt m absorbStack [(p, spongeBytes), (rcAddr, 192)] ["memcpy"]

/-- `absorb`'s postcondition. -/
def AbsorbPost (sp : SpongeW) (x : EW) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  SpongeAt m'.dmem p (sp.absorb x (.ofBitVec (reg m .rdx))) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p spongeBytes q ∨
      InRange (stackBelow m absorbStack) absorbStack q) ∧ Saved m m'

/-- `squeeze`'s precondition. -/
def SqueezePre (sp : SpongeW) (m : MachineData) : Prop :=
  let p := reg m .rsi; let o := reg m .rdi
  StackOk m squeezeStack ∧ RcAt m squeezeStack ∧ SpongeOk m p squeezeStack ∧
    SpongeAt m.dmem p sp ∧ Mapped m.dmem o 24 ∧ NoWrap o 24 ∧
    Apart o 24 p spongeBytes ∧ Apart o 24 rcAddr 192 ∧
    Apart o 24 (stackBelow m squeezeStack) (squeezeStack + 8) ∧
    GotAt m squeezeStack [(p, spongeBytes), (o, 24), (rcAddr, 192)] ["memcpy"]

/-- `squeeze`'s postcondition. -/
def SqueezePost (sp : SpongeW) (m m' : MachineData) : Prop :=
  let p := reg m .rsi; let o := reg m .rdi
  NativeRustcVm.EWAt m'.dmem o sp.squeeze.1 ∧ SpongeAt m'.dmem p sp.squeeze.2 ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 24 q ∨ InRange p spongeBytes q ∨
      InRange (stackBelow m squeezeStack) squeezeStack q) ∧ Saved m m'

/-- `absorb_nonce`'s precondition. -/
def AbsorbNoncePre (sp : SpongeW) (nonce : EW) (m : MachineData) : Prop :=
  let p := reg m .rdi; let i := reg m .rsi
  StackOk m absorbNonceStack ∧ RcAt m absorbNonceStack ∧
    SpongeOk m p absorbNonceStack ∧ SpongeAt m.dmem p sp ∧
    NativeRustcVm.EWAt m.dmem i nonce ∧ NoWrap i 24 ∧
    Apart i 24 p spongeBytes ∧
    Apart i 24 (stackBelow m absorbNonceStack) (absorbNonceStack + 8) ∧
    GotAt m absorbNonceStack [(p, spongeBytes), (rcAddr, 192)] ["memcpy"]

/-- `absorb_nonce`'s postcondition. -/
def AbsorbNoncePost (sp : SpongeW) (nonce : EW) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  let r := sp.absorbNonce nonce
  reg m' .rax = r.1.toBitVec ∧ SpongeAt m'.dmem p r.2 ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange p spongeBytes q ∨
      InRange (stackBelow m absorbNonceStack) absorbNonceStack q) ∧ Saved m m'

/-! ## The transcript -/

/-- What a `VM` step leaves at `t`: on `some`, the `TState` represents the next state. -/
def NextAt {α : Type} (d : Mem 64) (t : BitVec 64) (a : NativeRustcVm.Region) (r : Option (α × TState)) :
    Prop :=
  ∀ x s', r = some (x, s') → TStateAt d t a s'

/-- `next_scalar`'s precondition. -/
def NextScalarPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rsi
  StackOk m nextScalarStack ∧ TStateAt m.dmem t a s ∧ TStateOk m t a nextScalarStack ∧
    OutOk m t a (reg m .rdi) 32 nextScalarStack

/-- `next_scalar`'s postcondition. -/
def NextScalarPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let o := reg m .rdi
  OptEWAt m'.dmem o ((nextScalar.run s).map (·.1)) ∧ NextAt m'.dmem t a (nextScalar.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m nextScalarStack) nextScalarStack q) ∧ Saved m m'

/-- `read_scalar`'s precondition. -/
def ReadScalarPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rsi
  StackOk m readScalarStack ∧ RcAt m readScalarStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readScalarStack ∧ OutOk m t a (reg m .rdi) 32 readScalarStack ∧
    GotAt m readScalarStack [(t, tstateBytes), (a.addr, a.size), (reg m .rdi, 32),
      (rcAddr, 192)] ["memcpy"]

/-- `read_scalar`'s postcondition. -/
def ReadScalarPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let o := reg m .rdi
  OptEWAt m'.dmem o ((readScalar.run s).map (·.1)) ∧ NextAt m'.dmem t a (readScalar.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 32 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m readScalarStack) readScalarStack q) ∧ Saved m m'

/-- `read_scalars`'s precondition: the output, `n` elements at RSI, RDX = `n`. -/
def ReadScalarsPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi
  StackOk m readScalarsStack ∧ RcAt m readScalarsStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readScalarsStack ∧
    OutOk m t a (reg m .rsi) (24 * (reg m .rdx).toNat) readScalarsStack ∧
    GotAt m readScalarsStack [(t, tstateBytes), (a.addr, a.size),
      (reg m .rsi, 24 * (reg m .rdx).toNat), (rcAddr, 192)] ["memcpy"]

/-- `read_scalars`'s postcondition. -/
def ReadScalarsPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let o := reg m .rsi; let n := (reg m .rdx).toNat
  let r := (readScalars n).run s
  OkAl m' r.isSome ∧
    (∀ xs s', r = some (xs, s') → NativeRustcVm.EWsAt m'.dmem o xs.toList) ∧
    NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o (24 * n) q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m readScalarsStack) readScalarsStack q) ∧ Saved m m'

/-- `sample_challenges`'s precondition: the output, `n` elements at RSI, RDX = `n`. -/
def SampleChallengesPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi
  StackOk m sampleChallengesStack ∧ RcAt m sampleChallengesStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a sampleChallengesStack ∧
    OutOk m t a (reg m .rsi) (24 * (reg m .rdx).toNat) sampleChallengesStack ∧
    GotAt m sampleChallengesStack [(t, tstateBytes), (a.addr, a.size),
      (reg m .rsi, 24 * (reg m .rdx).toNat), (rcAddr, 192)] ["memcpy"]

/-- `sample_challenges`'s postcondition. -/
def SampleChallengesPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let o := reg m .rsi; let n := (reg m .rdx).toNat
  (∃ xs s', (sampleChallenges n).run s = some (xs, s') ∧ NativeRustcVm.EWsAt m'.dmem o xs.toList ∧
    TStateAt m'.dmem t a s') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o (24 * n) q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m sampleChallengesStack) sampleChallengesStack q) ∧ Saved m m'

/-- `back_digest`'s precondition: the output (RDI, 40 bytes). -/
def BackDigestPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rsi
  StackOk m backDigestStack ∧ TStateAt m.dmem t a s ∧ TStateOk m t a backDigestStack ∧
    OutOk m t a (reg m .rdi) 40 backDigestStack

/-- `back_digest`'s postcondition. -/
def BackDigestPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let o := reg m .rdi
  OptDigestAt m'.dmem o ((backDigest.run s).map (·.1)) ∧ NextAt m'.dmem t a (backDigest.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 40 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m backDigestStack) backDigestStack q) ∧ Saved m m'

/-- `read_digest`'s precondition: the 40-byte option output is separate from the transcript. -/
def ReadDigestPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rsi; let o := reg m .rdi
  StackOk m readDigestStack ∧ RcAt m readDigestStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readDigestStack ∧ OutOk m t a o 40 readDigestStack ∧
    GotAt m readDigestStack [(t, tstateBytes), (a.addr, a.size), (o, 40),
      (rcAddr, 192)] ["memcpy"]

/-- `read_digest` leaves the observed digest and advances the front cursor on success. -/
def ReadDigestPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rsi; let o := reg m .rdi
  OptDigestAt m'.dmem o ((readDigest.run s).map (·.1)) ∧ NextAt m'.dmem t a (readDigest.run s) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 40 q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m readDigestStack) readDigestStack q) ∧ Saved m m'

/-- The proof-of-work check takes only the transcript; its bit count is specialized. -/
def GrindPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi
  StackOk m grindStack ∧ RcAt m grindStack ∧ TStateAt m.dmem t a s ∧ TStateOk m t a grindStack ∧
    GotAt m grindStack [(t, tstateBytes), (a.addr, a.size), (rcAddr, 192)] ["memcpy"]

/-- `grind`'s postcondition. -/
def GrindPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi
  let r := (grind LeanVM.Parameters.Whir.queryGrindingBits).run s
  OkAl m' r.isSome ∧ NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨
      InRange (stackBelow m grindStack) grindStack q) ∧ Saved m m'

/-- `read_commitment`'s precondition: fewer than `maxRoots` roots read. -/
def ReadCommitmentPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi
  StackOk m readCommitmentStack ∧ RcAt m readCommitmentStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a readCommitmentStack ∧ s.roots.size < maxRoots ∧
    GotAt m readCommitmentStack [(t, tstateBytes), (a.addr, a.size),
      (rcAddr, 192)] ["memcpy"]

/-- `read_commitment`'s postcondition. -/
def ReadCommitmentPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi
  let r := (readCommitment (reg m .rsi).toNat (reg m .rdx).toNat (reg m .rcx).toNat).run s
  OkAl m' r.isSome ∧ NextAt m'.dmem t a r ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange t tstateBytes q ∨
      InRange (stackBelow m readCommitmentStack) readCommitmentStack q) ∧ Saved m m'

end

end

end NativeRustcVmX64
