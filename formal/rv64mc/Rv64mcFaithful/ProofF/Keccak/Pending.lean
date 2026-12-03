/-
  Rv64mcFaithful.ProofF.Keccak.Pending

  **What wave K2's statements take from the owners of their callees** (`WFcommon.md` section 7; review of K2's
  statements, M1).

  * **Track T's statements, imported** (on the faithful branch): the transcript `TranscriptAtH env M a t bs` with its
    proof's blocks explicit (`Shared/Repr/Transcript.lean`: `ProofAtH`, `proofAddr`, `InHeapB`), `OffFree`
    (`Shared/Contracts/Mem.lean`), `TranscPre`, `TranscSlotPre`, `SampleC`, `DuplexC`, `GrindCheckC` (with its stop
    `grindFail`), `NextScalarsC` (`ContractXTH`, `nextScalarsFail`, `collectP`) (`Shared/Contracts/Transcript.lean`)
    and `SumcheckC` (`ContractXTH`, `sumcheckFail`, `sumcheckP`) (`Shared/Contracts/Sumcheck.lean`). The proofs will
    chain them with T's announced lemmas (`Shared/Lemmas/Transcript.lean`): `TranscriptAtH.keep`,
    `TranscriptAtH.of_sponge` (`SampleC`'s bridge from the sponge to the transcript), `TranscPre.callee`,
    `OffFree.mono`, `TranscSlotPre.next`, `InHeapB.of_canon`, `OffFree.of_block`.
  * **Track F's**: `ClmulC`, `EMulC`, `PolyEvalC`, `DotC`, `EListAtH`, `ESliceH` (`Shared/Contracts/{Field,
    Multilinear}.lean`, imported and re-exported here); `EqKernelC` with `SlotH`, `KeptH`, `SlotOut`, `FreshBufs`,
    `eqKernelD`, `eqKernelP`, `EqKernelPre`, `EqKernelPost` **copied verbatim** from `formal/rv64mc-faithful-wf3`
    commit `0cd273a88` (`Shared/Contracts/Multilinear.lean`, `Shared/Repr/Multilinear.lean`), not yet on the faithful
    branch: to be replaced by F's at the merge.
  * **K's own helpers**, under the names K2's cuts use: `ApartB`, `OptionsAtH`, `TrOut` (a transcript callee's write
    set: the transcript's 360 bytes, as T's contracts have it), and the owners' peaks and drifts under K's short
    names (`nsP`, `nsD` = `collectP`; `scP` = `sumcheckP`, `scD` = `sumcheck`'s drift; `ekP`, `ekD` = `eqKernelP`,
    `eqKernelD`).

  ## Main definitions

  * `SlotH`, `KeptH`, `SlotOut`, `FreshBufs`, `eqKernelD`, `eqKernelP`, `EqKernelPre`, `EqKernelPost`, `EqKernelC`
  * `ApartB`, `OptionsAtH`, `TrOut`, `nsP`, `nsD`, `scP`, `scD`, `ekP`, `ekD`, `mleP`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Spec.Transcript.Repr
import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Shared.Repr.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck

namespace Rv64mc.ProofF.Keccak.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts

export Rv64mc.ProofF.Shared.Contracts (ClmulC EMulC PolyEvalC DotC EListAtH ESliceH)

/-! ## Track F's `eq_kernel` (verbatim, `formal/rv64mc-faithful-wf3` `0cd273a88`) -/

/-- **A callee's region the call must keep** (F's `Shared/Repr/Multilinear.lean`, verbatim). -/
def KeptH (env : EnvH) (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
    ¬ MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) x

/-- **An allocating callee's `sret` slot** of `n` bytes at `a`: 8-aligned, in a window, in the caller's stack (at or
above `sp`) or inside a block in use the call does not own, so that no allocation of the call overlaps it. -/
def SlotH (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ inWindow a n = true ∧
    ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.stop)

/-- **The `n` bytes of the slot at `a0`**, a contract's `Out`. -/
def SlotOut (n : Nat) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n

/-- **The `alloc` shape's live set on return**: the blocks `bufs` the call returns, then the entry's blocks it did not
own (`live' ~ bufs ++ live.diff own`), each returned block new at the call or owned by it. -/
def FreshBufs (live own bufs live' : List Hole) : Prop :=
  live'.Perm (bufs ++ live.diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own

/-- **`eq_kernel`'s drift** for `n` coordinates: the result's buffer of `2^n` elements. -/
def eqKernelD (n : Nat) : Nat := alignSize (GenF.Layouts.E.byteSize * 2 ^ n)

/-- **`eq_kernel`'s peak** for `n` coordinates: the result's buffer and, from the pass where `1 << k` reaches `256`
(`n ≥ 9`), one `Scaler` table at a time (`Scaled`'s `1408` elements, freed after its pass). -/
def eqKernelP (n : Nat) : Nat :=
  eqKernelD n + if 9 ≤ n then alignSize (GenF.Layouts.E.byteSize * 1408) else 0

/-- **`eq_kernel`'s arguments**: it owns nothing; the result's `Vec` header at `a0` (`SlotH`); the point's slice at
`(a1, a2)` (`ESliceH`), kept by the call (`KeptH`) and apart from the slot (the header is stored before the point is
read); fewer than `64` coordinates (from `64` on, `1 << len` is masked and the Rust panics where the Model does not). -/
def EqKernelPre (env : EnvH) (pt : List E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m ∧
    KeptH env live own (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * pt.length) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat) ∧
    pt.length < 64

/-- **`eq_kernel`'s result**: `Model.eqKernelRust`'s `Vec<E>` at `a0` (`EVecAtH`), owning the returned blocks
`bufs` (`FreshBufs`); the point's slice unchanged, for the caller's next call. -/
def EqKernelPost (env : EnvH) (pt : List E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  (∃ bufs, FreshBufs live own bufs live' ∧ EVecAtH m' (regs .x10) ((Model.eqKernelRust pt).map Model.limbs) bufs) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m'

/-- **`eq_kernel(point)`**, total, for every point: `Model.eqKernelRust`, `ContractTH` in the `alloc` shape at peak
`eqKernelP` and drift `eqKernelD` of the point's length; it writes its stack, the slot, the allocator's static and
the heap outside the blocks in use, and stops only without `Room`. The owner's theorem:
`Multilinear.EqKernel.total_image`. -/
def EqKernelC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, ContractTH env p i need (EqKernelPre env pt) (EqKernelPost env pt) (SlotOut GenF.Layouts.Vec.byteSize)
    (fun _ _ => eqKernelP pt.length) (fun _ _ => eqKernelD pt.length)

/-! ## K's helpers -/

/-- `[x, x + n)` and the block `b` apart. -/
def ApartB (x : Word) (n : Nat) (b : Hole) : Prop := x.toNat + n ≤ b.addr ∨ b.addr + b.size ≤ x.toNat

/-- `Option<E>`s laid end to end from `ptr` (the legacy `Spec.Transcript.OptionEAt`, Env-free, reused). -/
def OptionsAtH (m : MachineState) (ptr : Word) (es : List (Option E)) : Prop :=
  ptr.toNat + GenF.Layouts.OptionE.byteSize * es.length < 2 ^ 64 ∧
    ∀ k (h : k < es.length), Spec.Transcript.OptionEAt m (ptr + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
      es[k]

/-- **What a transcript callee writes of the transcript at `a`**: its 360 bytes (T's contracts' `Out`). -/
def TrOut (a w : Word) : Prop := a.toNat ≤ w.toNat ∧ w.toNat < a.toNat + GenF.Layouts.Transcript.byteSize

/-- `next_scalars`' peak (T's `collectP`). -/
abbrev nsP (n : Nat) : Nat := collectP n

/-- `next_scalars`' drift (T's `collectP`). -/
abbrev nsD (n : Nat) : Nat := collectP n

/-- `sumcheck`'s peak for degree `count` and `n` rounds (T's `sumcheckP`). -/
abbrev scP (count n : Nat) : Nat := sumcheckP count n

/-- `sumcheck`'s drift for `n` rounds: the point's buffer (T's `SumcheckC` drift). -/
abbrev scD (n : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * n)

/-- `eq_kernel`'s peak (F's `eqKernelP`). -/
abbrev ekP (n : Nat) : Nat := eqKernelP n

/-- `eq_kernel`'s drift (F's `eqKernelD`). -/
abbrev ekD (n : Nat) : Nat := eqKernelD n

/-- **`multilinear_eval::<E>`'s peak** for a table of `t` entries and a point of `n` coordinates (F's
`multilinearEvalEP`, **copied verbatim** from `formal/rv64mc-faithful-wf3` `f671125ee2`, unchanged since
`c3bb430bb`; not yet on the faithful branch: to be replaced by F's at the merge; wave K3's `vkP` charges it). -/
def mleP (t n : Nat) : Nat :=
  if n < 64 ∧ t = 2 ^ n then
    alignSize (GenF.Layouts.E.byteSize * t) + if 256 ≤ t / 2 then alignSize (GenF.Layouts.E.byteSize * 1408) else 0
  else 0

end Rv64mc.ProofF.Keccak.Pending
