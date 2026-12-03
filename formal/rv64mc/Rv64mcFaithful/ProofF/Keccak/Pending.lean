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
    Multilinear}.lean`, imported and re-exported here); `EqKernelC`, `eqKernelD`, `eqKernelP`, `EqKernelPre`,
    `EqKernelPost` (`Shared/Contracts/Multilinear.lean`, re-exported) and `SlotH`, `KeptH`, `SlotOut`, `FreshBufs`
    (`Shared/Repr/Multilinear.lean`), F's since F3's merge, which replaced K's verbatim copies.
  * **K's own helpers**, under the names K2's cuts use: `ApartB`, `OptionsAtH`, `TrOut` (a transcript callee's write
    set: the transcript's 360 bytes, as T's contracts have it), and the owners' peaks and drifts under K's short
    names (`nsP`, `nsD` = `collectP`; `scP` = `sumcheckP`, `scD` = `sumcheck`'s drift; `ekP`, `ekD` = `eqKernelP`,
    `eqKernelD`).

  ## Main definitions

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
import Rv64mcFaithful.ProofF.Shared.Repr.Multilinear

namespace Rv64mc.ProofF.Keccak.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts

export Rv64mc.ProofF.Shared.Contracts (ClmulC EMulC PolyEvalC DotC EListAtH ESliceH eqKernelD eqKernelP
  EqKernelPre EqKernelPost EqKernelC)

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
