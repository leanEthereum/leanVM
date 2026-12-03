/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Transcript

  **The sponge and transcript contracts track T owns** (`waves.md` 2.3, wave T2), over `HoldsTH` (none reaches the
  allocator), each two-sided on the Model (`WFcommon.md` section 3):

  * `DuplexC` (`Sponge::duplex`): wave W1's statement verbatim (`Whir/Pending.lean`), the sponge `r` at `a0` in the
    heap or the caller's stack becoming `r.duplex`.
  * `SampleC` (`Transcript::sample`, whose transcript begins with its sponge): the challenge `r.sample.1` in
    `a0`, `a1`, the sponge `r.sample.2`.
  * `NextScalarC` (`Transcript::next_scalar`, result slot in `a0`, transcript in `a1`): `Model.TM.nextScalar`.
  * `GrindCheckC` (`Transcript::grind_check`, transcript in `a0`, bits in `a1`): `Model.TM.grindCheck`.
  * `NextScalarsC` (`Transcript::next_scalars`, the `collect::<Result<Vec<E>, _>>` of `next_scalar`s): a
    `ContractXTH` (`alloc`) returning the `Vec<E>`'s buffer, peak and drift its growth's buffers (`collectP`).

  `Sponge::absorb` asserts that no grind's challenge waits (`ground = none`), so `next_scalar` and `grind_check`
  panic where the stream has a scalar left and the sponge holds a ground challenge: there, and only there, the
  Model is `none` and the call stops with `a0 = 2` (`Fail`). Where the Model is `none` otherwise (the stream
  exhausted, or the nonce's proof of work short), the call returns an `Err`.

  Each `some` post also says the transcript's `proof` reference is the one it had (`proofAddr m' a = proofAddr m a`),
  so a caller re-establishes the next call's `TranscPre` (`verify_bus_balance` and `sumcheck` call back to back). An
  `Err` post says nothing of the transcript: the Rust may leave it half-advanced (`GrindingNonce` after the nonce's
  absorption), and every caller propagates the `Err`.

  **Where things lie** (`TranscPre`): the transcript writable (`DstOk`, 360 bytes) and 8-aligned, its `Proof`'s 48
  bytes readable (`ReadOk`), the proof's blocks in the heap (`ProofAtH`), and every block apart from the
  transcript; a result slot writable, apart from the transcript, the `Proof` and its blocks. Each writes its stack,
  the transcript (`next_scalar` also its slot), never the proof.

  ## Main definitions

  * `DuplexC`, `SampleC`, `TranscPre`, `nextScalarFail`, `NextScalarC`, `grindFail`, `GrindCheckC`
  * `TranscSlotPre`, `nextScalarsFail`, `collectCaps`, `collectP`, `ResultVecEAt`, `NextScalarsC`

  ## Main results

  * `GrindCheckC.err_ne_ok`, `GrindCheckC.err_lt`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Transcript
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff
open Rv64mc.Spec.Transcript (SpongeAt ResultEAt)


export Rv64mc.Spec.Transcript (Apart)

/-- **`Sponge::duplex(&mut self)`** (wave W1's statement): the sponge `r` at `a0` (8-aligned, in the heap or the
caller's stack) becomes `r.duplex`; it writes its stack and the sponge's bytes, and never stops. -/
def DuplexC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r : Model.SpongeRust, HoldsTH env p i need
    (fun regs m => SpongeAt m (regs .x10) r ∧ DstOk env (regs .x2) (regs .x10) GenF.Layouts.Sponge.byteSize)
    (fun regs _ _ m' => SpongeAt m' (regs .x10) r.duplex)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Sponge.byteSize) a)

/-- **`Transcript::sample(&mut self) -> E`**: the sponge `r` at `a0` (the transcript's first field), writable; the
challenge `r.sample.1`'s limbs in `a0`, `a1`, the sponge `r.sample.2`; it writes its stack and the sponge, and never
stops. -/
def SampleC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r : Model.SpongeRust, HoldsTH env p i need
    (fun regs m => SpongeAt m (regs .x10) r ∧ DstOk env (regs .x2) (regs .x10) GenF.Layouts.Sponge.byteSize)
    (fun regs _ r' m' => r' .x10 = (Model.limbs r.sample.1).1 ∧ r' .x11 = (Model.limbs r.sample.1).2 ∧
      SpongeAt m' (regs .x10) r.sample.2)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Sponge.byteSize) a)

/-- **Where a transcript method's transcript lies**, for a callee whose stack pointer is `sp`: the transcript `t` at
`a` owning `bs` through its proof, writable; the `Proof`'s 48 bytes readable; each proof block apart from the
transcript. -/
def TranscPre (env : EnvH) (sp a : Word) (t : Model.TState) (bs : List Hole) (m : MachineState) : Prop :=
  TranscriptAtH env m a t bs ∧ DstOk env sp a GenF.Layouts.Transcript.byteSize ∧
    ReadOk env sp (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size a GenF.Layouts.Transcript.byteSize

/-- `next_scalar`'s panic: a scalar is left and the sponge holds a ground challenge (`absorb`'s assertion). -/
def nextScalarFail (t : Model.TState) : Prop :=
  (t.proof.stream[t.streamOffset]?).isSome ∧ t.sponge.ground.isSome

/-- **`Transcript::next_scalar(&mut self) -> Result<E, VerifierError>`** (`sret` slot in `a0`, transcript in `a1`):
for every transcript `t` owning `bs`, where `Model.TM.nextScalar` gives `(v, t')`, `Ok(v)` in the slot and the
transcript `t'`; where it is `none` and the stream is exhausted, an `Err` in the slot, its payload naming a
`VerifierError` variant (`ErrWordOk`; the code stores `StreamExhausted`); where it fails at `absorb`'s
assertion (`nextScalarFail`), the call stops with `a0 = 2`, and only there. It writes its stack, the slot and the
transcript. -/
def NextScalarC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultE.byteSize)
    (fun regs m _ m' => match Model.TM.nextScalar.run t with
      | some (v, t') => ResultEAt m' (regs .x10) (some v) ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => ResultEAt m' (regs .x10) none ∧
          ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ nextScalarFail t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) a)
    (fun _ _ r' _ => r' .x10 = 2 ∧ nextScalarFail t)

/-- `grind_check`'s panic: a nonzero grind, a nonce left in the stream, and a ground challenge waiting. -/
def grindFail (bits : Nat) (t : Model.TState) : Prop :=
  bits ≠ 0 ∧ (t.proof.stream[t.streamOffset]?).isSome ∧ t.sponge.ground.isSome

/-- **`Transcript::grind_check(&mut self, bits: u32) -> Result<(), VerifierError>`** (transcript in `a0`, bits in
`a1`, below `2^32`): for every transcript `t` owning `bs`, where `Model.TM.grindCheck bits` succeeds, `Ok` (the
niche tag in `a0`) and the transcript the Model's; where it is `none` otherwise, an `Err`: `a0` is the
`VerifierError` discriminant, `StreamExhausted` (no nonce left) or `GrindingNonce` (the proof of work short); where
it fails at `absorb`'s assertion (`grindFail`), the call stops with `a0 = 2`, and only there. It writes its stack and
the transcript. -/
def GrindCheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x10) t bs m ∧ (regs .x11).toNat < 2 ^ 32)
    (fun regs m r' m' => match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
          TranscriptAtH env m' (regs .x10) t' bs ∧ proofAddr m' (regs .x10) = proofAddr m (regs .x10)
      | none => (r' .x10 = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∨
          r' .x10 = BitVec.ofNat 64 GenF.Layouts.VerifierError.GrindingNonce.tag) ∧ ¬ grindFail (regs .x11).toNat t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) a)
    (fun regs _ r' _ => r' .x10 = 2 ∧ grindFail (regs .x11).toNat t)

/-- **`GrindCheckC`'s `Err` word is not `Ok`'s niche.** -/
theorem GrindCheckC.err_ne_ok {w : Word}
    (h : w = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∨
      w = BitVec.ofNat 64 GenF.Layouts.VerifierError.GrindingNonce.tag) :
    w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag := by
  rcases h with rfl | rfl <;> decide

/-- **`GrindCheckC`'s `Err` word names a `VerifierError` variant** (`ErrWordOk`'s bound, for a register). -/
theorem GrindCheckC.err_lt {w : Word}
    (h : w = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∨
      w = BitVec.ofNat 64 GenF.Layouts.VerifierError.GrindingNonce.tag) :
    w.toNat < errVariants := by
  rcases h with rfl | rfl <;> decide

/-- **Where a heap-using transcript method's transcript and result slot lie**, for a callee whose stack pointer is
`sp`: the transcript `t` at `a` owning `bs` (`TranscPre`), the proof's blocks in use, the transcript and its `Proof`
off the free heap; the slot's `n` bytes at `slot` writable, 8-aligned, off the free heap, apart from the transcript,
the `Proof` and the proof's blocks (the result's slices borrow those). -/
def TranscSlotPre (env : EnvH) (live bs : List Hole) (sp a slot : Word) (n : Nat) (t : Model.TState)
    (m : MachineState) : Prop :=
  (∀ b ∈ bs, b ∈ live) ∧ TranscPre env sp a t bs m ∧ OffFree env live a GenF.Layouts.Transcript.byteSize ∧
    OffFree env live (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    DstOk env sp slot n ∧ slot.toNat % 8 = 0 ∧ OffFree env live slot n ∧
    Apart slot n a GenF.Layouts.Transcript.byteSize ∧ Apart slot n (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size slot n

/-! ## `next_scalars`: a `Vec<E>` collected -/

/-- `next_scalars`' failure: some step of `Model.TM.nextScalars n` fails at `absorb`'s assertion. -/
def nextScalarsFail : Nat → Model.TState → Prop
  | 0, _ => False
  | n + 1, t => nextScalarFail t ∨ ∃ v t', Model.TM.nextScalar.run t = some (v, t') ∧ nextScalarsFail n t'

/-- The capacities a collected `Vec<E>` of `n` elements passes through: `4`, then doubling, up to the first at
least `n` (none for `n = 0`). -/
def collectCaps (n : Nat) : List Nat :=
  if n = 0 then [] else ((List.range 64).filter fun j => j = 0 ∨ 4 * 2 ^ (j - 1) < n).map fun j => 4 * 2 ^ j

/-- **The collected `Vec<E>`'s capacity** after `n` scalars: the growth's last capacity, `0` for none. -/
def collectCap (n : Nat) : Nat := ((collectCaps n).getLast?).getD 0

/-- **`next_scalars`' peak and drift**: every buffer the growth allocates, `alignSize`-charged. -/
def collectP (n : Nat) : Nat := ((collectCaps n).map fun c => alignSize (16 * c)).sum

/-- **The `Result<Vec<E>, VerifierError>` at `a`**: `Err` the niche `2^64 - 1` in its first word; `Ok` the
`Vec<E>` of `es` owning `bufs`. -/
def ResultVecEAt (M : MachineState) (a : Word) : Option (List (Word × Word)) → List Hole → Prop
  | some es, bufs => EVecAtH M a es bufs
  | none, bufs => bufs = [] ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag

/-- **`Transcript::next_scalars(&mut self, count) -> Result<Vec<E>, VerifierError>`** (`sret` slot in `a0`,
transcript in `a1`, `count` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), where
`Model.TM.nextScalars count` gives `(vs, t')`, `Ok` with a `Vec<E>` of `vs` whose buffer (none when `count = 0`) is
new and in use, its capacity `collectCap count` (a caller growing it charges from there), and the transcript `t'`;
where it is `none` without `absorb`'s panic, an `Err` (the niche in the first word, `StreamExhausted` in the second,
the only error the code writes) and the live set as it was; it stops only without `Room` for `collectP count` or at
the panic (`nextScalarsFail`). Peak and drift `collectP count`. It writes its stack, the slot, the transcript and the heap outside the blocks in use. -/
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m)
    (fun live _ _ regs m _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
            BitVec.ofNat 64 (collectCap (regs .x12).toNat) ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)

end Rv64mc.ProofF.Shared
