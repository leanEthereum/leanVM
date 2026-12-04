/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Parts

  **Closure 1's parts as statements** (VSO's discipline, `StackedOpening/Parts.lean`: each part a `def …Goal : Prop`,
  proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate of `Cuts.lean` to
  the next, in continuation form: from the cut's state at its pc, given a continuation from each cut it may reach,
  the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `B1Goal` | C0 (0) | CL at claim 0 (59), CT (149, no claim); the allocation's failure stops (`halt`, 195) |
  | `B2Goal` | CL (59) | CL at claim `k + 1`, CT (149) after the last; a callee's stop |
  | `B3Goal` | CT (149) | the return: `dot`, the buffer's free, the epilogue |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `B1Goal`, `B2Goal`, `B3Goal`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Cuts
import Rv64mcFaithful.ProofF.Whir.RingWeight.Contract
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.VerifyStackedOpening.Closure1

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0xc0` bytes) and the deepest callee.
`slice_index_fail` (label 193) has none: `PlacedFits` decides its branch (label 80) away. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hEq : EqEvalC env p L.eqEval.idx n
  hRW : RingEvalC env p L.evaluate.idx n
  hAb : EqAboveC env p L.eqAbove.idx n
  hCl : ClmulC env p L.clmul.idx n
  hDot : DotC env p L.dot.idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0xc0 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `Closure1C` gives, its exact stop: `a0 = 2`, without `Room` at `closure1P` or where
`basisRust` is `none`. A part discharges its disjunct at each stop site by a named lemma (a callee's stop condition to
`¬ Room` at `closure1P` or `basisRust = none`), never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (closure1P X.pt.length X.cs) ∨
      basisRust X.cs X.scales X.pt = none) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `Closure1C` gives: its post with the blocks in use the entry's, under `HeapPost` at
no drift, the frame `HeapW` with no `Out`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun _regs _m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ ∃ v, basisRust X.cs X.scales X.pt = some v ∧
          r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) m')
      (HeapW X.env X.live [] (fun _ _ _ => False)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `Closure1C` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    Closure1Pre X.env X.cs X.scales X.pt X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **B1** (labels 0 to 46, 148, 194, 195): the prologue, the weights' buffer of `16 n` bytes (`allocate_first_fit`,
`used += size`; its failure to `halt`), the loop's slots; to claim 0, or with no claim past the loop. -/
def B1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ wp bW r M, CLAt X 0 wp [] bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ wp ws bW r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ r M, C0At X r M → AtV p i Q ret top rest 0 r M

/-- **B2** (labels 47 to 147): claim `k`'s weight (`Eq`: `eq_eval`; `Ring`: `RingWeight::evaluate`; `PlacedRing`:
`eq_above`, the slice's bound, `RingWeight::evaluate` on `&x[..variables]`, their product inlined) stored, the
cursors advanced; to claim `k + 1`, or after the last to CT. -/
def B2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest wp bW k ws, Hyp env p i L n need X Q ret top →
    (∀ ws' r M, CLAt X (k + 1) wp ws' bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ ws' r M, CTAt X wp ws' bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M

/-- **B3** (labels 149 to 186): `dot(&scales, &weights)`, the buffer's free where `n > 0` (`deallocate`,
`used -= size`), the epilogue, to the return. -/
def B3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ wp ws bW r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M

end Rv64mc.ProofF.Whir.Closure1
