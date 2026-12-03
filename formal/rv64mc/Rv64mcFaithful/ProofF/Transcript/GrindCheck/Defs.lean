/-
  Rv64mcFaithful.ProofF.Transcript.GrindCheck.Defs

  **What `Transcript::grind_check`'s parts share** (template `GenF/Tmpl/Verifier/Transcript/Transcript/GrindCheck`,
  88 instructions, a frame of 48 bytes): the contract's postcondition and write set by name (`Post`, `Wr`), the
  entry's facts as numbers (`Fx`), the cut at label 31 where `absorb`'s queue has room (`Mid`), and the cut after
  `absorb_nonce`'s permutation (`Tail`, label 46). The sponge pushes onto `NextScalar.base t.sponge`, as
  `next_scalar`'s does, with the tag `DS_POW_NONCE`.

  On the Model side: `Model.TM.grindCheck` with no bits (`run_zero`), the stream exhausted (`run_none`), and the nonce
  absorbed (`run_nonce`).

  ## Main definitions

  * `Post`, `Wr`, `nonced`, `grounded`, `Fx`, `Kept`, `Mid`, `Tail`

  ## Main results

  * `run_zero`, `run_none`, `run_nonce`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalar.Defs
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Transcript.GrindCheck
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Transcript.GrindCheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Transcript.NextScalar (base)

/-- `GrindCheckC`'s postcondition. -/
abbrev Post (env : EnvH) (t : Model.TState) (bs : List Heap.Llff.Hole) :
    (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop :=
  fun regs m r' m' => match (Model.TM.grindCheck (regs .x11).toNat).run t with
    | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
        TranscriptAtH env m' (regs .x10) t' bs ∧ proofAddr m' (regs .x10) = proofAddr m (regs .x10)
    | none => (r' .x10 = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∨
        r' .x10 = BitVec.ofNat 64 GenF.Layouts.VerifierError.GrindingNonce.tag) ∧ ¬ grindFail (regs .x11).toNat t

/-- `GrindCheckC`'s write set. -/
abbrev Wr (env : EnvH) : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => StackW env (regs .x2)
    (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) a

/-! ## The Model -/

/-- **The sponge after `absorb_nonce`'s permutation**: the nonce pushed with `DS_POW_NONCE`, permuted. -/
def nonced (r : Model.SpongeRust) (v : E) : Model.SpongeRust := ((base r).push (v, 4#64)).duplex

/-- **The sponge with its permutation's challenge kept for `sample`.** -/
def grounded (r : Model.SpongeRust) : Model.SpongeRust := { r with ground := some (Model.challengeRust r.state) }

theorem run_zero (t : Model.TState) : (Model.TM.grindCheck 0).run t = some ((), t) := by
  simp [StateT.run, Model.TM.grindCheck]

theorem run_none {t : Model.TState} {bits : Nat} (hb : bits ≠ 0) (ht : t.proof.stream[t.streamOffset]? = none) :
    (Model.TM.grindCheck bits).run t = none := by
  simp [StateT.run, Model.TM.grindCheck, hb, ht]

/-- **The nonce absorbed**: the check of lane `2` against the mask, in checked mode. -/
theorem run_nonce {t : Model.TState} {bits : Nat} {v : E} (hb : bits ≠ 0)
    (ht : t.proof.stream[t.streamOffset]? = some v) (hg : t.sponge.ground = none) :
    (Model.TM.grindCheck bits).run t =
      if (!t.checked || (nonced t.sponge v).state.getD 2 0 &&& Model.powMask bits = 0#64) = true then
        some ((), { t with streamOffset := t.streamOffset + 1, sponge := grounded (nonced t.sponge v) })
      else none := by
  simp only [StateT.run, Model.TM.grindCheck, hb, ↓reduceIte, ht, Model.SpongeRust.absorbNonce,
    Model.SpongeRust.absorb, hg, Option.isSome_none, Bool.false_eq_true, nonced, grounded, base, Model.dsPowNonceR]
  rfl

/-! ## The cuts -/

/-- **The entry's facts, as numbers**: the windows and the stack, the transcript at `a0` (8-aligned, in the heap or
the caller's stack), the proof at its reference (8-aligned, readable, off the callee's stack, apart from the
transcript), every proof block apart from the transcript, and the grind's bits below `2^32`. -/
structure Fx (env : EnvH) (top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (bs : List Heap.Llff.Hole) : Prop where
  tr : TranscriptAtH env m (regs .x10) t bs
  win : WindowsH env top m
  room : env.stackLimit.toNat + 48 ≤ top.toNat
  al : top.toNat % 16 = 0
  a8 : (regs .x10).toNat % 8 = 0
  aw : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 360 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 360 ≤ env.alloc.top)
  ast : (regs .x10).toNat + 360 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x10).toNat
  q8 : (m.getMem (regs .x10 + 328#64)).toNat % 8 = 0
  qw : (0x10000000 ≤ (m.getMem (regs .x10 + 328#64)).toNat ∧
      (m.getMem (regs .x10 + 328#64)).toNat + 48 ≤ 0x78000000) ∨
    (0xa0000000 ≤ (m.getMem (regs .x10 + 328#64)).toNat ∧ (m.getMem (regs .x10 + 328#64)).toNat + 48 ≤ 0xc0000000)
  qs : (m.getMem (regs .x10 + 328#64)).toNat + 48 ≤ env.stackLimit.toNat ∨
    top.toNat ≤ (m.getMem (regs .x10 + 328#64)).toNat
  qa : (m.getMem (regs .x10 + 328#64)).toNat + 48 ≤ (regs .x10).toNat ∨
    (regs .x10).toNat + 360 ≤ (m.getMem (regs .x10 + 328#64)).toNat
  bsa : ∀ b ∈ bs, b.addr + b.size ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 360 ≤ b.addr
  bits : (regs .x11).toNat < 2 ^ 32

/-- What every cut keeps: `s0` and `s1` holding the transcript and the bits, the saved registers in their slots,
the frame over the contract's write set, the static data and the code, the stream offset stored past the nonce `v`
and the transcript's other words as at the entry, the nonce and no ground challenge, a nonzero grind. -/
def Kept (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    FrameW (Wr env regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    M.getMem (regs .x10 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1) ∧
    M.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64) ∧
    M.getMem (regs .x10 + 344#64) = m.getMem (regs .x10 + 344#64) ∧
    M.getMem (regs .x10 + 352#64) = m.getMem (regs .x10 + 352#64) ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none ∧ regs .x11 ≠ 0#64

/-- **The cut at label 31**: `absorb`'s queue of `base t.sponge` has room, its count in `a0`, `4` in `s4`, the
nonce's limbs in `s3`, `s2`. -/
def Mid (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m t v R M ∧ R .x10 = BitVec.ofNat 64 (base t.sponge).nPending ∧ R .x20 = 4#64 ∧
    R .x19 = (Model.limbs v).1 ∧ R .x18 = (Model.limbs v).2 ∧ SpongeAt M (regs .x10) (base t.sponge)

/-- **The cut after `absorb_nonce`'s permutation** (label 46): the sponge `nonced t.sponge v`. -/
def Tail (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m t v R M ∧ SpongeAt M (regs .x10) (nonced t.sponge v)

end Rv64mc.ProofF.Transcript.GrindCheck
