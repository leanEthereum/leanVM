/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Parts

  **`novel_eval`'s parts as statements** (VSO's discipline, `StackedOpening/Parts.lean`: each part a `def …Goal :
  Prop`, proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate of
  `Cuts.lean` to the next, in continuation form: from the cut's state at its pc, given a continuation from each cut it
  may reach, the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `P1Goal` | N0 (0) | N1 at pass 0 (91), N5 after no pass (431, `what` empty); `halt` (518) |
  | `P2Goal` | N1 (91) | N2 at product 0 (176), N5 (431, the basis at least `count` long); `halt` (518) |
  | `P3Goal` | N2 (176) | N3 (253) |
  | `P4Goal` | N3 (253) | N2 at product `t + 1` (176), N4 (388) |
  | `P5Goal` | N4 (388) | N1 at pass `k + 1` (91), N5 after `k + 1` passes (431); the reserve's stop |
  | `P6Goal` | N5 (431) | N6 at term 0 (444), N7 (482, no coefficient); the `assert!` (511) |
  | `P7Goal` | N6 (444) | N6 at term `i + 1` (444), N7 (482) |
  | `P8Goal` | N7 (482) | the return |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `P1Goal` to `P8Goal`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Cuts
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.GenF.Tmpl.Verifier.Whir.NovelEval

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (DoReserveSpecT)
open Rv64mc.GenF.Verifier.Whir.NovelEval (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0x1c0` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  /-- The class mask `0x8888…` the prologue loads (label 48) is static data. -/
  hD8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  hA : AffSpecT env p L.allocateFirstFit.idx
  hM : MemcpyGH env p L.memcpy.idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hR : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx n
  hC : ClmulC env p L.clmul.idx n
  hPF : AbortsH env p L.panicFmt.idx n
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x1c0 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `NovelEvalC` gives, its exact stop: `a0 = 2`, without `Room` at `novelP` or where the
Model is `none` (`novel_basis`'s `assert!`). A part discharges its disjunct at each stop site by a named lemma (a
callee's stop condition to `¬ Room` at `novelP`, or the `assert!`'s test to the Model's `none`), never inside the
`Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (novelP X.count X.what) ∨
      Model.novelEvalRust X.cs X.wk = none) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `NovelEvalC` gives: its post with the blocks in use the entry's, under `HeapPost` at
no drift, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun _regs _m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ ∃ v, Model.novelEvalRust X.cs X.wk = some v ∧
          r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) m')
      (HeapW X.env X.live [] (fun _ _ _ => False)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `NovelEvalC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    NovelEvalPre X.env X.cs X.what X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **P1** (labels 0 to 86, 518, 519): the prologue, `vec![K(1)]` (its failure to `halt`), the masks; to pass 0, or
with `what` empty to the basis done. -/
def P1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ bB r M, N1At X 0 bB r M → AtV p i Q ret top rest 182 r M) →
    (∀ bB r M, N5At X 0 bB r M → AtV p i Q ret top rest 862 r M) →
    ∀ r M, N0At X r M → AtV p i Q ret top rest 0 r M

/-- **P2** (87 to 175): the pass' test (`len >= count` to the basis done; `len == 0`, 87 to 90, refuted), the
products' buffer (its failure to `halt`), `what[k]`'s classes and its reversal's; to product 0. -/
def P2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB, Hyp env p i L n need X Q ret top →
    (∀ bD r M, N2At X k 0 bB bD r M → AtV p i Q ret top rest 352 r M) →
    (∀ r M, N5At X k bB r M → AtV p i Q ret top rest 862 r M) →
    ∀ r M, N1At X k bB r M → AtV p i Q ret top rest 182 r M

/-- **P3** (176 to 252): the cursors spilled, `basis[t]` loaded, its classes, `z_0`, `z_1` and `z_2`'s terms, its
reversal. -/
def P3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k t bB bD, Hyp env p i L n need X Q ret top →
    (∀ r M, N3At X k t bB bD r M → AtV p i Q ret top rest 506 r M) →
    ∀ r M, N2At X k t bB bD r M → AtV p i Q ret top rest 352 r M

/-- **P4** (253 to 387): the reversed products, `z_3`, the high word and the reduction (`basis[t] * what[k]`), the
store; to product `t + 1`, or after the last to the products done. -/
def P4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k t bB bD, Hyp env p i L n need X Q ret top →
    (∀ r M, N2At X k (t + 1) bB bD r M → AtV p i Q ret top rest 352 r M) →
    (∀ r M, N4At X k bB bD r M → AtV p i Q ret top rest 776 r M) →
    ∀ r M, N3At X k t bB bD r M → AtV p i Q ret top rest 506 r M

/-- **P5** (388 to 430): `extend`: the reserve where `cap - len < len` (`do_reserve_and_handle`, its stop), the copy
(`memcpy`), the products' buffer freed, the length doubled; to pass `k + 1`, or at `what`'s end to the basis done. -/
def P5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB bD, Hyp env p i L n need X Q ret top →
    (∀ bB' r M, N1At X (k + 1) bB' r M → AtV p i Q ret top rest 182 r M) →
    (∀ bB' r M, N5At X (k + 1) bB' r M → AtV p i Q ret top rest 862 r M) →
    ∀ r M, N4At X k bB bD r M → AtV p i Q ret top rest 776 r M

/-- **P6** (431 to 443, 511 to 517): the `assert!` (to `panic_fmt` where the basis is shorter than `count`); to term
0, or with no coefficient to the sum done. -/
def P6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB, Hyp env p i L n need X Q ret top →
    (∀ r M, N6At X k 0 bB r M → AtV p i Q ret top rest 888 r M) →
    (∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M) →
    ∀ r M, N5At X k bB r M → AtV p i Q ret top rest 862 r M

/-- **P7** (444 to 481): term `i`, `p * b` by two `clmul` and their reductions, added; to term `i + 1`, or after the
last to the sum done. -/
def P7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k i' bB, Hyp env p i L n need X Q ret top →
    (∀ r M, N6At X k (i' + 1) bB r M → AtV p i Q ret top rest 888 r M) →
    (∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M) →
    ∀ r M, N6At X k i' bB r M → AtV p i Q ret top rest 888 r M

/-- **P8** (482 to 510): the basis freed (`cap == 0`, 483, refuted), the sum returned, the epilogue. -/
def P8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k bB, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ r M, N7At X k bB r M → AtV p i Q ret top rest 964 r M

end Rv64mc.ProofF.Whir.NovelEval
