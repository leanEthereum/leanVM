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

  * Track T (wave T4), `NextScalarsC` at `853e04f953` (branch `formal/rv64mc-faithful-wt4`), as `NextScalarsC'`: its
    `Err` post states the error word (`StreamExhausted`), which `verify_bus_balance` tests (review R3-3).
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

/-! ## Track T (wave T4): `NextScalarsC` at `853e04f953`

T's strengthened `next_scalars` contract (its `Err` post states the error word), under a new name until faithful has
it (branch `formal/rv64mc-faithful-wt4`). -/

section T

/-- **`Transcript::next_scalars(&mut self, count) -> Result<Vec<E>, VerifierError>`** (`sret` slot in `a0`,
transcript in `a1`, `count` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), where
`Model.TM.nextScalars count` gives `(vs, t')`, `Ok` with a `Vec<E>` of `vs` whose buffer (none when `count = 0`) is
new and in use, its capacity `collectCap count` (a caller growing it charges from there), and the transcript `t'`;
where it is `none` without `absorb`'s panic, an `Err` (the niche in the first word, `StreamExhausted` in the second,
the only error the code writes) and the live set as it was; it stops only without `Room` for `collectP count` or at
the panic (`nextScalarsFail`). Peak and drift `collectP count`. It writes its stack, the slot, the transcript and the
heap outside the blocks in use. -/
def NextScalarsC' (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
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

end T


end Rv64mc.ProofF.Bus.Pending
