/-
  Rv64mcFaithful.ProofF.Bus.Pending

  **Statements of other tracks wave B2 needed before they merged (flagged for reconciliation).** Each was copied
  here word for word, in namespace `Rv64mc.ProofF.Bus.Pending`, from the commit named below; at each merge the copy
  is deleted and the owner's name re-exported, so that `open Rv64mc.ProofF.Bus.Pending` still names it.

  * Track F (wave F3): merged at faithful `bed49be498`; `PlacementAtH`, `UsizeSliceH`, `KeptH`, `SlotH`, `SlotOut`,
    `FreshBufs` (`Shared/Repr/Multilinear.lean`), `stackOffsetsP`, `StackOffsetsPre`, `StackOffsetsPost`,
    `StackOffsetsC`, `eqAboveP`, `EqAbovePre`, `EqAbovePost`, `EqAboveC`, `eqKernelD`, `eqKernelP`, `EqKernelPre`,
    `EqKernelPost`, `EqKernelC` (`Shared/Contracts/Multilinear.lean`) are re-exported, each identical to its copy.

  Tracks L's and T's statements, copied here until the merge of `formal/rv64mc-faithful` at `4ea2b381bf`, are now
  imported from their owners (`Shared/Repr/{Layout,Transcript}.lean`, `Shared/Contracts/{Layout,Mem,Transcript,
  Runtime,Merkle,Sumcheck}.lean`), each identical to its copy; `AddScaledC` and its helpers are re-exported below so
  that `open Rv64mc.ProofF.Bus.Pending` still names them.

  * Track T (wave T4): `NextScalarsC`, whose `Err` post states the error word (`StreamExhausted`) that
    `verify_bus_balance` tests (review R3-3), merged at faithful `514f87070c`; the copy `NextScalarsC'` is deleted and
    `Shared/Contracts/Transcript.lean`'s `NextScalarsC`, identical to it, is used in its place.
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Shared.Repr.Layout
import Rv64mcFaithful.ProofF.Shared.Repr.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Contracts.Merkle
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mc.Spec.Layout.Repr
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Model.Whir
import Rv64mc.Model.Layout
import Rv64mc.Heap.Frame
import Rv64mc.EndStatement
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Bus.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

export Rv64mc.ProofF.Shared.Contracts (HdrH growsP capTo bufCost monoCost addScaledP AddScaledPre AddScaledPost
  AddScaledC)

/-! ## Track F (wave F3): merged into faithful (`bed49be498`); the names stay reachable from here -/

export Rv64mc.ProofF.Shared (PlacementAtH UsizeSliceH KeptH SlotH SlotOut FreshBufs)
export Rv64mc.ProofF.Shared.Contracts (stackOffsetsP StackOffsetsPre StackOffsetsPost StackOffsetsC eqAboveP
  EqAbovePre EqAbovePost EqAboveC eqKernelD eqKernelP EqKernelPre EqKernelPost EqKernelC)

end Rv64mc.ProofF.Bus.Pending
