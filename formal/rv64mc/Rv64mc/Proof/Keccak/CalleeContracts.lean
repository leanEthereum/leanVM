/-
  Rv64mc.Proof.Keccak.CalleeContracts

  **What the Keccak statements take from their callees' modules.**

  * **The transcript statements, imported**: the transcript `TranscriptAtH env M a t bs` with its
    proof's blocks explicit (`Shared/Repr/Transcript.lean`: `ProofAtH`, `proofAddr`, `InHeapB`), `OffFree`
    (`Shared/Contracts/Mem.lean`), `TranscPre`, `TranscSlotPre`, `SampleC`, `DuplexC`, `GrindCheckC` (with its stop
    `grindFail`), `NextScalarsC` (`ContractXTH`, `nextScalarsFail`, `collectP`) (`Shared/Contracts/Transcript.lean`)
    and `SumcheckC` (`ContractXTH`, `sumcheckFail`, `sumcheckP`) (`Shared/Contracts/Sumcheck.lean`). The proofs
    chain them with the lemmas of `Shared/Lemmas/Transcript.lean`: `TranscriptAtH.keep`,
    `TranscriptAtH.of_sponge` (`SampleC`'s bridge from the sponge to the transcript), `TranscPre.callee`,
    `OffFree.mono`, `TranscSlotPre.next`, `InHeapB.of_canon`, `OffFree.of_block`.
  * **The field and multilinear statements**: `ClmulC`, `EMulC`, `PolyEvalC`, `DotC`, `EListAtH`, `ESliceH`
    (`Shared/Contracts/{Field, Multilinear}.lean`, imported and re-exported here); `EqKernelC`, `eqKernelD`,
    `eqKernelP`, `EqKernelPre`, `EqKernelPost` (`Shared/Contracts/Multilinear.lean`, re-exported) and `SlotH`, `KeptH`,
    `SlotOut`, `FreshBufs` (`Shared/Repr/Multilinear.lean`).
  * **Local helpers**, under the names the cuts use: `ApartB`, `OptionsAtH`, `TrOut` (a transcript callee's write
    set: the transcript's 360 bytes, as the transcript contracts have it), and the callees' peaks and drifts under
    short names (`nsP`, `nsD` = `collectP`; `scP` = `sumcheckP`, `scD` = `sumcheck`'s drift; `ekP`, `ekD` = `eqKernelP`,
    `eqKernelD`).

  ## Main definitions

  * `ApartB`, `OptionsAtH`, `TrOut`, `nsP`, `nsD`, `scP`, `scD`, `ekP`, `ekD`, `mleP`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Proof.Shared.Repr.Vec
import Rv64mc.Proof.Shared.Repr.Transcript
import Rv64mc.Proof.Shared.Contracts.Field
import Rv64mc.Proof.Shared.Contracts.Multilinear
import Rv64mc.Proof.Shared.Contracts.Mem
import Rv64mc.Proof.Shared.Contracts.Transcript
import Rv64mc.Proof.Shared.Contracts.Sumcheck
import Rv64mc.Proof.Shared.Repr.Multilinear

namespace Rv64mc.Proof.Keccak.CalleeContracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Proof.Shared
open Rv64mc.Proof.Shared.Contracts

export Rv64mc.Proof.Shared.Contracts (ClmulC EMulC PolyEvalC DotC EListAtH ESliceH eqKernelD eqKernelP
  EqKernelPre EqKernelPost EqKernelC)

/-! ## Local helpers -/

/-- `[x, x + n)` and the block `b` apart. -/
def ApartB (x : Word) (n : Nat) (b : Hole) : Prop := x.toNat + n ≤ b.addr ∨ b.addr + b.size ≤ x.toNat

/-- `Option<E>`s laid end to end from `ptr` (`Spec.Transcript.OptionEAt`, Env-free). -/
def OptionsAtH (m : MachineState) (ptr : Word) (es : List (Option E)) : Prop :=
  ptr.toNat + Gen.Layouts.OptionE.byteSize * es.length < 2 ^ 64 ∧
    ∀ k (h : k < es.length), Spec.Transcript.OptionEAt m (ptr + BitVec.ofNat 64 (Gen.Layouts.OptionE.byteSize * k))
      es[k]

/-- **What a transcript callee writes of the transcript at `a`**: its 360 bytes (the transcript contracts' `Out`). -/
def TrOut (a w : Word) : Prop := a.toNat ≤ w.toNat ∧ w.toNat < a.toNat + Gen.Layouts.Transcript.byteSize

/-- `next_scalars`' peak (`collectP`). -/
abbrev nsP (n : Nat) : Nat := collectP n

/-- `next_scalars`' drift (`collectP`). -/
abbrev nsD (n : Nat) : Nat := collectP n

/-- `sumcheck`'s peak for degree `count` and `n` rounds (`sumcheckP`). -/
abbrev scP (count n : Nat) : Nat := sumcheckP count n

/-- `sumcheck`'s drift for `n` rounds: the point's buffer (`SumcheckC`'s drift). -/
abbrev scD (n : Nat) : Nat := allocP (Gen.Layouts.E.byteSize * n)

/-- `eq_kernel`'s peak (`eqKernelP`). -/
abbrev ekP (n : Nat) : Nat := eqKernelP n

/-- `eq_kernel`'s drift (`eqKernelD`). -/
abbrev ekD (n : Nat) : Nat := eqKernelD n

/-- **`multilinear_eval::<E>`'s peak** for a table of `t` entries and a point of `n` coordinates:
`multilinearEvalEP` (`vkP` charges it). -/
abbrev mleP (t n : Nat) : Nat := Rv64mc.Proof.Shared.Contracts.multilinearEvalEP t n

end Rv64mc.Proof.Keccak.CalleeContracts
