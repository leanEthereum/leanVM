/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.Parts

  **`read_ood`'s parts as statements** (as `StackedOpening/Parts.lean`: each part a `def …Goal : Prop`, proved later
  as a theorem of that type). Each goal runs from one cut predicate of `Cuts.lean` to the next, in continuation form:
  from the cut's state at its pc, given a continuation from each cut it may reach, from `ReadOodC`'s return and from
  its stop, the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `R0Goal` | R0 (0) | R1 at sample 0 (72), R2 (85, `vars = 0`), the return (grind's `Err`), the stops |
  | `R1Goal` | R1 (72) | R1 at sample `k + 1` (72), R2 (85) |
  | `R2Goal` | R2 (85) | the return (`Ok`; `next_scalar`'s `Err`, the buffer freed), the stops |

  R0's stops are `grind_check`'s panic, `capacity_overflow` and the allocation failure's `halt`; R2's are `absorb`'s
  panic (146) and the bounds check (153).

  `read_ood` has one loop, the samples' (labels 67 to 84, entered at 72), so R1 is its only internal cut; R2 joins
  the loop's exit and the `vars = 0` path, so that the value's `next_scalar` is one part. The epilogue (21 to 31) is
  shared by every return and has no cut: R0's and R2's runs go on through it to `ReadOodC`'s return.

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `R0Goal`, `R1Goal`, `R2Goal`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Cuts
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.GenF.Tmpl.Verifier.ReadOod

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator (both data
references of the inlined allocation and free), every callee's contract at the one need `n`, and room for the frame
(`0x60` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The allocation's `ALLOCATOR` (labels 43, 44) is the image's allocator static. -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  /-- The free's `ALLOCATOR` (labels 129, 130) is the same static. -/
  hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hD : DeallocSpecTC env p L.deallocate.idx n
  hDx : DuplexC env p L.duplex.idx n
  hGr : GrindCheckC env p L.grindCheck.idx n
  hCO : AbortsH env p L.capacityOverflow.idx 0
  hPF : AbortsH env p L.panicFmt.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x60 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `ReadOodC` gives, its exact stop: `a0 = 2`, without `Room` at `readOodP vars` or at
the panic (`readOodFail`). Its disjunct is `BoolVerdict`-only work (WFcommon rule 18): a part discharges it at each
stop site by a named lemma, never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (readOodP X.vars) ∨ readOodFail X.vars X.t) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `ReadOodC` gives: `ReadOodPost` under `HeapPost` at the drift `readOodP vars`, the
frame `HeapW` with `roOut`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m _ m' => HeapPost X.env.alloc X.live [] X.τ (readOodP (regs .x12).toNat)
        (fun live' => ReadOodPost X.env X.t X.bs X.live regs m m' live') m')
      (HeapW X.env X.live [] roOut) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `ReadOodC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    TranscSlotPre X.env X.live X.bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize X.t m) ∧
    HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **R0** (labels 0 to 66, 21 to 31, 147, 148): the grind, the capacity check, the samples' buffer allocated, to
the loop's head; on the grind's `Err` through the epilogue to the return. -/
def R0Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    (∀ t' r M, R1At X 0 [] t' r M → AtV p i Q ret top rest 144 r M) →
    (∀ t' r M, R2At X [] t' r M → AtV p i Q ret top rest 170 r M) →
    ∀ r M, R0At X r M → AtV p i Q ret top rest 0 r M

/-- **R1** (labels 72 to 84, 67 to 71): one sample, from the ground or after a `duplex`, stored; to the next sample
or the samples done. -/
def R1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k zs, Hyp env p i L n need X Q ret top →
    (∀ z t' r M, R1At X (k + 1) (zs ++ [z]) t' r M → AtV p i Q ret top rest 144 r M) →
    (∀ z t' r M, R2At X (zs ++ [z]) t' r M → AtV p i Q ret top rest 170 r M) →
    ∀ t' r M, R1At X k zs t' r M → AtV p i Q ret top rest 144 r M

/-- **R2** (labels 85 to 146, 21 to 31): the value's inlined `next_scalar` (the stream's next scalar absorbed into
the empty queue, so the full-queue branches at 101 to 104 and 149 to 153 close by contradiction at 100), the `Ok`
stored; on the stream's end the `Err` stored and the buffer freed; through the epilogue to the return. -/
def R2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest zs, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ t' r M, R2At X zs t' r M → AtV p i Q ret top rest 170 r M

end Rv64mc.ProofF.Whir.ReadOod
