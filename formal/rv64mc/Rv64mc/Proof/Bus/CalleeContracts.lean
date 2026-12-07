/-
  Rv64mc.Proof.Bus.CalleeContracts

  **Re-exports for the bus proofs.** `open Rv64mc.Proof.Bus.CalleeContracts` names, from their owners:

  * `HdrH`, `growsP`, `capTo`, `bufCost`, `monoCost`, `addScaledP`, `AddScaledPre`, `AddScaledPost`, `AddScaledC`
    (`Shared/Contracts/Layout.lean`);
  * `PlacementAtH`, `UsizeSliceH`, `KeptH`, `SlotH`, `SlotOut`, `FreshBufs` (`Shared/Repr/Multilinear.lean`);
  * `stackOffsetsP`, `StackOffsetsPre`, `StackOffsetsPost`, `StackOffsetsC`, `eqAboveP`, `EqAbovePre`,
    `EqAbovePost`, `EqAboveC`, `eqKernelD`, `eqKernelP`, `EqKernelPre`, `EqKernelPost`, `EqKernelC`
    (`Shared/Contracts/Multilinear.lean`).

  The imports bring the other shared statements the bus proofs use (`Shared/Repr/{Layout,Transcript}.lean`,
  `Shared/Contracts/{Layout,Mem,Transcript,Runtime,Merkle,Sumcheck}.lean`).
-/

import Rv64mc.Proof.Shared.Repr.Vec
import Rv64mc.Proof.Shared.Repr.Layout
import Rv64mc.Proof.Shared.Repr.Transcript
import Rv64mc.Proof.Shared.Contracts.Mem
import Rv64mc.Proof.Shared.Contracts.Multilinear
import Rv64mc.Proof.Shared.Contracts.Layout
import Rv64mc.Proof.Shared.Contracts.Transcript
import Rv64mc.Proof.Shared.Contracts.Runtime
import Rv64mc.Proof.Shared.Contracts.Merkle
import Rv64mc.Proof.Shared.Contracts.Sumcheck
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Model.Whir
import Rv64mc.Model.Layout
import Rv64mc.Heap.Frame
import Rv64mc.EndStatement
import Rv64mc.CoreH.Contract

namespace Rv64mc.Proof.Bus.CalleeContracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Proof.Shared
open Rv64mc.Proof.Shared.Contracts (ESliceH)

export Rv64mc.Proof.Shared.Contracts (HdrH growsP capTo bufCost monoCost addScaledP AddScaledPre AddScaledPost
  AddScaledC)

/-! ## The multilinear representations and contracts -/

export Rv64mc.Proof.Shared (PlacementAtH UsizeSliceH KeptH SlotH SlotOut FreshBufs)
export Rv64mc.Proof.Shared.Contracts (stackOffsetsP StackOffsetsPre StackOffsetsPost StackOffsetsC eqAboveP
  EqAbovePre EqAbovePost EqAboveC eqKernelD eqKernelP EqKernelPre EqKernelPost EqKernelC)

end Rv64mc.Proof.Bus.CalleeContracts
