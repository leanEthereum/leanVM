/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Parts

  **`RingWeight::evaluate`'s parts as statements** (VSO's discipline, `Whir/StackedOpening/Parts.lean`: each part a
  `def …Goal : Prop`, proved later as a theorem of that type). Each goal runs from one cut predicate of `Cuts.lean` to
  the next, in continuation form: from the cut's state at its pc, given a continuation from each cut it may reach, the
  run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `P0Goal` | C0 (0) | I0 at `(0, 0)` (120), X (1007), EL at `0` (1023), R (1030); the stops at 1054, 1056 |
  | `P1Goal` | I0 (120) | I1 (251) |
  | `P2Goal` | I1 (251) | I2 (382) |
  | `P3Goal` | I2 (382) | I3 (498) |
  | `P4Goal` | I3 (498) | I4 (645) |
  | `P5Goal` | I4 (645) | I5 (794) |
  | `P6Goal` | I5 (794) | I6 (895) |
  | `P7Goal` | I6 (895) | I0 at `(k, i + 1)` or `(k + 1, 0)` (120, through 999 to 1006 and 113 to 119), X (1007) |
  | `PXGoal` | X (1007) | R (1030) |
  | `PLGoal` | EL (1023) | EL at `k + 1` (1023), R (1030) |
  | `PRGoal` | R (1030) | the return |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `P0Goal` to `P7Goal`, `PXGoal`, `PLGoal`, `PRGoal`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Cuts
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.RingSwitch.RingWeight.Evaluate

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7): `memcpy` and `deallocate` at the one need `n`, `allocate_first_fit` and
`assert_failed` at need `0` (`AffSpecT` by its definition, `AbortsH` as the image's abort theorems give it), `halt`;
and room for the frame (`0x180` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined allocation's and free's `used` updates). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hM : MemcpyGH env p L.memcpy.idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hAF : AbortsH env p L.assertFailedUsizeUsize.idx 0
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x180 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `RingEvalC` gives, its exact stop: `a0 = 2`, without `Room` at `ringEvalP` (the
allocation's halt, 1056) or where the Model fails (the lengths' `assert_eq!`, 1054). -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (ringEvalP X.w) ∨ X.w.evaluate X.x = none) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `RingEvalC` gives: the value's limbs in `a0`, `a1`, with the blocks in use the
entry's, under `HeapPost` at no drift, the frame `HeapW` with no `Out`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun _ _ r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧
          ∃ v, X.w.evaluate X.x = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) m')
      (HeapW X.env X.live [] (fun _ _ _ => False)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `RingEvalC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    RingEvalPre X.env X.w X.x X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **P0** (labels 0 to 119, 1018 to 1022, 1047 to 1056): the header's reads, the lengths' check, `buf` allocated
and the point copied, the masks, coefficient 0's head; the empty point's set-up; the stops. -/
def P0Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, I0At X 0 0 r M → AtV p i Q ret top rest 240 r M) →
    (∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M) →
    (∀ r M, ELAt X 0 r M → AtV p i Q ret top rest 2046 r M) →
    (∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) →
    ∀ r M, C0At X r M → AtV p i Q ret top rest 0 r M

/-- **P1** (120 to 250): the iteration's operands, `s = 1 + value + challenge`, the first product's low classes. -/
def P1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I1At X k j r M → AtV p i Q ret top rest 502 r M) →
    ∀ r M, I0At X k j r M → AtV p i Q ret top rest 240 r M

/-- **P2** (251 to 381): the first product's low half, its reversed operands' low product, the second's `z0`. -/
def P2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I2At X k j r M → AtV p i Q ret top rest 764 r M) →
    ∀ r M, I1At X k j r M → AtV p i Q ret top rest 502 r M

/-- **P3** (382 to 497): the first product's high half reversed back, the second product's classes. -/
def P3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I3At X k j r M → AtV p i Q ret top rest 996 r M) →
    ∀ r M, I2At X k j r M → AtV p i Q ret top rest 764 r M

/-- **P4** (498 to 644): the second product's low half and reversed low product, the third product's classes. -/
def P4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I4At X k j r M → AtV p i Q ret top rest 1290 r M) →
    ∀ r M, I3At X k j r M → AtV p i Q ret top rest 996 r M

/-- **P5** (645 to 793): the third product's class sums and its reversed operands'. -/
def P5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I5At X k j r M → AtV p i Q ret top rest 1588 r M) →
    ∀ r M, I4At X k j r M → AtV p i Q ret top rest 1290 r M

/-- **P6** (794 to 894): the three products' halves combined (Karatsuba) and reduced: the new product. -/
def P6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I6At X k j r M → AtV p i Q ret top rest 1790 r M) →
    ∀ r M, I5At X k j r M → AtV p i Q ret top rest 1588 r M

/-- **P7** (895 to 998, 999 to 1006, 113 to 119): the value squared and stored, to the next coordinate; after the
last, the total updated, to the next coefficient's head or, after the last, to X. -/
def P7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I0At X k (j + 1) r M → AtV p i Q ret top rest 240 r M) →
    (∀ r M, I0At X (k + 1) 0 r M → AtV p i Q ret top rest 240 r M) →
    (∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M) →
    ∀ r M, I6At X k j r M → AtV p i Q ret top rest 1790 r M

/-- **PX** (1007 to 1017): `buf` freed, the allocator's `used` lowered. -/
def PXGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) →
    ∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M

/-- **PL** (1023 to 1029): the empty point's pass, each coefficient added to the total. -/
def PLGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest k, Hyp env p i L n need X Q ret top →
    (∀ r M, ELAt X (k + 1) r M → AtV p i Q ret top rest 2046 r M) →
    (∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) →
    ∀ r M, ELAt X k r M → AtV p i Q ret top rest 2046 r M

/-- **PR** (1030 to 1046): the value moved to `a0`, `a1`, the saves restored, the return. -/
def PRGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M

end Rv64mc.ProofF.Whir.RingWeight
