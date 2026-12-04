/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Parts

  **`GluedWeight::evaluate`'s parts as statements** (VSO's discipline, `StackedOpening/Parts.lean`: each part a
  `def …Goal : Prop`, proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate
  of `Cuts.lean` to the next, in continuation form: from the cut's state at its pc, given a continuation from each
  cut it may reach, the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `B1Goal` | G0 (0) | GX (1479: `Ood`, the `Err`), G2 at root 0 (59), G3 (83, no roots) |
  | `B2Goal` | G2 (59) | G2 at root `i + 1`, G3 (83) |
  | `B3Goal` | G3 (83) | G4 at query 0 (158), GE (1450, no query) |
  | `B4Goal` | G4 (158) | G5 at coordinate 0 (190), G7 (1437), G8 (148), through 1432 where the zip is empty |
  | `I1Goal` .. `I9Goal` | G5 (190), I1 .. I8 | I1 (318) .. I9 (1340) |
  | `I10Goal` | I9 (1340) | G5 at coordinate `j + 1`, G7 (1437), G8 (148) |
  | `B5Goal` | G7 (1437) | G8 (148) |
  | `B6Goal` | G8 (148) | G4 at query `k + 1` (158), GE (1450) |
  | `B7Goal` | GE (1450) | GX (1479) |
  | `B8Goal` | GX (1479) | the return |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `B1Goal` to `B8Goal`, `I1Goal` to `I10Goal`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Cuts
import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Whir.GluedWeight.Evaluate

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Whir.GluedWeight.Evaluate (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0x1c0` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  /-- The class mask `0x8888…` the prologue loads (label 105) is static data. -/
  hD8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  hRoots : SubspaceRootsC env p L.subspaceRoots.idx n
  hA : AffSpecT env p L.allocateFirstFit.idx
  hInv : KInvC env p L.inv.idx n
  hEq : EqEvalC env p L.eqEval.idx n
  hAt : SubspaceAtC env p L.«at».idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x1c0 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `GluedEvalC` gives, its exact stop: `a0 = 2`, without `Room` at `gluedP` or at
`eq_eval`'s assertion (`gluedFail`). A part discharges its disjunct at each stop site by a named lemma (a callee's
stop condition to `¬ Room` at `gluedP` or `gluedFail`), never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (gluedP X.g X.x) ∨ gluedFail X.g X.x) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `GluedEvalC` gives: its post with the blocks in use the entry's, under `HeapPost` at
no drift, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs _m _r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ (match X.g.evaluate X.x with
          | some v => ResultEAtH m' (regs .x10) (some v)
          | none => ResultEAtH m' (regs .x10) none ∧
              ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ gluedFail X.g X.x)) m')
      (HeapW X.env X.live [] (SlotOut GenF.Layouts.ResultE.byteSize)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `GluedEvalC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    GluedEvalPre X.env X.g X.x X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **B1** (labels 0 to 58, 68 to 82, 1494): the variant; `Ood`'s `eq_eval` and the dimension check's `Err` to GX;
`subspace_roots`, the inverses' buffer (its failure to `halt`), to the inverses' loop or, with no roots, past it. -/
def B1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) →
    (∀ ml qs qw roots bR bI r M, G2At X ml qs qw roots 0 bR bI r M → AtV p i Q ret top rest 118 r M) →
    (∀ ml qs qw roots bR bI r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M) →
    ∀ r M, G0At X r M → AtV p i Q ret top rest 0 r M

/-- **B2** (59 to 67): one inverse (`K::inv`). -/
def B2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw roots i' bR bI, Hyp env p i L n need X Q ret top →
    (∀ r M, G2At X ml qs qw roots (i' + 1) bR bI r M → AtV p i Q ret top rest 118 r M) →
    (∀ r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M) →
    ∀ r M, G2At X ml qs qw roots i' bR bI r M → AtV p i Q ret top rest 118 r M

/-- **B3** (83 to 147, 1448, 1449): the subspace at `0x110`, `q`, the masks; to query 0, or with no query to GE. -/
def B3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw roots bR bI, Hyp env p i L n need X Q ret top →
    (∀ s r M, G4At X ml qs qw s 0 bR bI r M → AtV p i Q ret top rest 316 r M) →
    (∀ s r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M) →
    ∀ r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M

/-- **B4** (158 to 189, 1432 to 1436): query `k`'s weight and `Subspace::at`; to its first coordinate, or with an
empty zip to `what`'s free or the next query. -/
def B4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k bR bI, Hyp env p i L n need X Q ret top →
    (∀ bW r M, G5At X ml qs qw s k 0 bR bI bW r M → AtV p i Q ret top rest 380 r M) →
    (∀ bW r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M) →
    (∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) →
    ∀ r M, G4At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 316 r M

/-- **I1** (190 to 317): the cursors spilled, `x[j]` and `what[j]` loaded, `clmul_low(c0, k)`'s products. -/
def I1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I1At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 636 r M) →
    ∀ r M, G5At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 380 r M

/-- **I2** (318 to 437): `clmul(c0, k)`'s high word. -/
def I2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I2At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 876 r M) →
    ∀ r M, I1At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 636 r M

/-- **I3** (438 to 574): `base_mul(c0, k)`; `clmul_low(c1, k)`. -/
def I3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I3At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1150 r M) →
    ∀ r M, I2At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 876 r M

/-- **I4** (575 to 720): `base_mul(c1, k)`, `f`; `clmul_low(p0, f0)`. -/
def I4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I4At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1442 r M) →
    ∀ r M, I3At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1150 r M

/-- **I5** (721 to 839): `clmul_low(p0, f0)`'s pieces, its reversed product. -/
def I5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I5At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1680 r M) →
    ∀ r M, I4At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1442 r M

/-- **I6** (840 to 976): `P0`'s words spilled; `clmul_low(p1, f1)`. -/
def I6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I6At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1954 r M) →
    ∀ r M, I5At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1680 r M

/-- **I7** (977 to 1087): `clmul_low(p1, f1)`'s reversed product. -/
def I7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I7At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2176 r M) →
    ∀ r M, I6At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1954 r M

/-- **I8** (1088 to 1220): `P1`'s low word; the middle product's classes. -/
def I8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I8At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2442 r M) →
    ∀ r M, I7At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2176 r M

/-- **I9** (1221 to 1339): the middle product's reversed product, the masks reloaded. -/
def I9Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I9At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2680 r M) →
    ∀ r M, I8At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2442 r M

/-- **I10** (1340 to 1431): the three high words, Karatsuba's reductions (the product after `j + 1` coordinates),
the cursors advanced; to the next coordinate, or at the zip's end to `what`'s free or the next query. -/
def I10Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, G5At X ml qs qw s k (j + 1) bR bI bW r M → AtV p i Q ret top rest 380 r M) →
    (∀ r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M) →
    (∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) →
    ∀ r M, I9At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2680 r M

/-- **B5** (1437 to 1447): `what`'s free (`deallocate`, `used -= size`). -/
def B5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) →
    ∀ r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M

/-- **B6** (148 to 157): the query's term added; to query `k + 1`, or after the last to GE. -/
def B6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k bR bI, Hyp env p i L n need X Q ret top →
    (∀ r M, G4At X ml qs qw s (k + 1) bR bI r M → AtV p i Q ret top rest 316 r M) →
    (∀ r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M) →
    ∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M

/-- **B7** (1450 to 1478): `Ok(total)` stored, the roots and the inverses freed. -/
def B7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s bR bI, Hyp env p i L n need X Q ret top →
    (∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) →
    ∀ r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M

/-- **B8** (1479 to 1493): the epilogue, to the return. -/
def B8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M

end Rv64mc.ProofF.Whir.GluedEval
