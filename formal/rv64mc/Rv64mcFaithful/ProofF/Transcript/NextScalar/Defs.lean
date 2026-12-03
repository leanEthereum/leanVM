/-
  Rv64mcFaithful.ProofF.Transcript.NextScalar.Defs

  **What `Transcript::next_scalar`'s parts share** (template `GenF/Tmpl/Verifier/Transcript/Transcript/NextScalar`,
  74 instructions, a frame of 48 bytes): the contract's postcondition and write set by name (`Post`, `Wr`), the
  entry's facts as numbers (`Fx`), the cut at label 20 after `next` (`Read`), and the cut at label 31 (`Mid`), where
  `absorb`'s queue has room: the stream's next scalar `v` in `s1`, `s0`, the stream offset stored past it, the sponge
  `base t.sponge` (permuted first where four scalars waited) with its count in `a3`.

  On the Model side: `Model.TM.nextScalar` where the stream has a scalar and no ground challenge waits
  (`run_some`) and where the stream is exhausted (`run_none`). These, `base` and the transcript's readings are
  `Shared/Lemmas/TranscriptStep.lean`'s, re-exported here.

  ## Main definitions

  * `Post`, `Wr`, `Fx`, `Read`, `Mid` (`base` re-exported)

  ## Main results

  * `saves_getMem`: reading the stack (`base_lt`, `run_some`, `run_none`, `sponge0`, `ground_word`, `elem`,
    `stream_none` re-exported from `Shared/Lemmas/TranscriptStep.lean`)
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Transcript.NextScalar
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Transcript.NextScalar

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt ResultEAt)

/-- `NextScalarC`'s postcondition. -/
abbrev Post (env : EnvH) (t : Model.TState) (bs : List Heap.Llff.Hole) :
    (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop :=
  fun regs m _ m' => match Model.TM.nextScalar.run t with
    | some (v, t') => ResultEAt m' (regs .x10) (some v) ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
        proofAddr m' (regs .x11) = proofAddr m (regs .x11)
    | none => ResultEAt m' (regs .x10) none ∧
        ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ nextScalarFail t

/-- `NextScalarC`'s write set. -/
abbrev Wr (env : EnvH) : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => StackW env (regs .x2)
    (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) a

/-! ## The Model and reading the transcript (lifted to `Shared/Lemmas/TranscriptStep.lean`) -/

export Rv64mc.ProofF.Shared.TranscriptStep (base base_lt run_some run_none sponge0 ground_word elem stream_none)

/-! ## The stack -/

/-- **The prologue's six saves**, below `top`: every word off them is kept. -/
theorem saves_getMem {m : MachineState} {top x v1 v2 v3 v4 v5 v6 : Word} (ht : 48 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 48 ∨ top.toNat ≤ x.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
      (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).getMem x = m.getMem x := by
  have e : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c hc => by
    rw [BitVec.toNat_add]; have := c.isLt; omega
  have n : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → x ≠ top + c := fun c hc he => by
    have := congrArg BitVec.toNat he; rw [e c hc] at this; have := c.isLt; omega
  rw [MachineState.getMem_setMem_ne (n _ (by decide)), MachineState.getMem_setMem_ne (n _ (by decide)),
    MachineState.getMem_setMem_ne (n _ (by decide)), MachineState.getMem_setMem_ne (n _ (by decide)),
    MachineState.getMem_setMem_ne (n _ (by decide)), MachineState.getMem_setMem_ne (n _ (by decide))]

/-! ## The entry's facts -/

/-- **The entry's facts, as numbers**: the windows and the stack, the transcript at `a1` (8-aligned, in the heap or
the caller's stack), the slot at `a0` likewise, the proof at the transcript's reference (8-aligned, readable, off the
callee's stack), the three apart, and every proof block apart from the transcript and the slot. -/
structure Fx (env : EnvH) (top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (bs : List Heap.Llff.Hole) : Prop where
  tr : TranscriptAtH env m (regs .x11) t bs
  win : WindowsH env top m
  room : env.stackLimit.toNat + 48 ≤ top.toNat
  al : top.toNat % 16 = 0
  a8 : (regs .x11).toNat % 8 = 0
  aw : (top.toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 360 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 360 ≤ env.alloc.top)
  ast : (regs .x11).toNat + 360 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x11).toNat
  s8 : (regs .x10).toNat % 8 = 0
  sw : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top)
  sst : (regs .x10).toNat + 24 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x10).toNat
  sa : (regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 360 ≤ (regs .x10).toNat
  q8 : (m.getMem (regs .x11 + 328#64)).toNat % 8 = 0
  qw : (0x10000000 ≤ (m.getMem (regs .x11 + 328#64)).toNat ∧
      (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ 0x78000000) ∨
    (0xa0000000 ≤ (m.getMem (regs .x11 + 328#64)).toNat ∧ (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ 0xc0000000)
  qs : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ env.stackLimit.toNat ∨
    top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat
  qsa : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ (regs .x10).toNat ∨
    (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 328#64)).toNat
  qa : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ (regs .x11).toNat ∨
    (regs .x11).toNat + 360 ≤ (m.getMem (regs .x11 + 328#64)).toNat
  bsa : ∀ b ∈ bs, (b.addr + b.size ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 360 ≤ b.addr) ∧
    (b.addr + b.size ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.addr)

/-- **The cut at label 20**: the stream's next scalar `v` read into `s1`, `s0`, the stream offset stored past it,
no ground challenge, the sponge `t.sponge` untouched; the slot and the transcript in `a0`, `a1`; the saved registers
in their slots; the frame over the contract's write set; the transcript's other words as at the entry. -/
def Read (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x9 = (Model.limbs v).1 ∧ R .x8 = (Model.limbs v).2 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    FrameW (Wr env regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    SpongeAt M (regs .x11) t.sponge ∧
    M.getMem (regs .x11 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1) ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    M.getMem (regs .x11 + 344#64) = m.getMem (regs .x11 + 344#64) ∧
    M.getMem (regs .x11 + 352#64) = m.getMem (regs .x11 + 352#64) ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none

/-- **The cut at label 31**: `absorb`'s queue of the sponge `base t.sponge` has room, its count in `a3` and `4` in
`s2`; the stream's next scalar `v` in `s1`, `s0`; the slot and the transcript in `a0`, `a1`; the saved registers in
their slots; the frame over the contract's write set; the stream offset stored past `v`, the transcript's other words
as at the entry. -/
def Mid (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x9 = (Model.limbs v).1 ∧ R .x8 = (Model.limbs v).2 ∧ R .x13 = BitVec.ofNat 64 (base t.sponge).nPending ∧
    R .x18 = 4#64 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    FrameW (Wr env regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    SpongeAt M (regs .x11) (base t.sponge) ∧
    M.getMem (regs .x11 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1) ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    M.getMem (regs .x11 + 344#64) = m.getMem (regs .x11 + 344#64) ∧
    M.getMem (regs .x11 + 352#64) = m.getMem (regs .x11 + 352#64) ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none

end Rv64mc.ProofF.Transcript.NextScalar
